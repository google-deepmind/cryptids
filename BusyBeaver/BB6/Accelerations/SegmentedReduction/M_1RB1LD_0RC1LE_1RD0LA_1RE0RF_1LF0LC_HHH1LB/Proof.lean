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
# Busy Beaver Machine `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` — `has_segmented_reduction` (`HasSegmentedReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_HHH1LB

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 1, Stmt.write 1 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

local notation "zB" => ListBlank (Fin 2)
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

open Counter

local macro "finish" : tactic => `(tactic| exists 0 <;> fail)
local macro "gstep" : tactic =>
  `(tactic| (try refine stepPlus_stepStar ?_) <;>
    refine step_stepStar_stepPlus (by (try simp only [Turing.ListBlank.head_cons, default_head]); rfl) ?_ <;>
    simp only [Turing.Tape.move, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons, Tape.write,
      zero_cons_default, default_head, default_tail])
local macro "step1" : tactic => `(tactic| try (any_goals (first | finish | gstep)))
local macro "execute" : tactic =>
  `(tactic| (step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1; step1))

/-- Four head modes of `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`. -/
inductive SegMode where
  | mDR
  | mCR0
  | mFL
  | mCL
deriving DecidableEq, Repr

/-- Right half-tape run-length representation: either blank or `0^z ++ 1^(c+3)` followed by
    interior `(zi, ci)` pairs encoding `0^(zi+1) ++ 1^(ci+3)`. -/
inductive RRight where
  | empty
  | runs (z : ℕ) (c : ℕ) (rest : List (ℕ × ℕ))
deriving DecidableEq, Repr

/-- Left half-tape parameterized one-run `1^(a+1)`. -/
@[simp]
def oWord : ℕ → List (Fin 2)
  | 0 => [1]
  | a + 1 => 1 :: oWord a

/-- Left half-tape word `0 :: 1^(a+1)`. -/
@[simp]
def lWord (a : ℕ) : List (Fin 2) := 0 :: oWord a

@[simp]
def encLWords : List ℕ → zB
  | [] => default
  | a :: Lt => lWord a +> encLWords Lt

@[simp]
def encLeft : ℕ → List ℕ → zB
  | 0, Lt => encLWords Lt
  | b + 1, Lt => (1 : Fin 2) >> encLeft b Lt

/-- Right half-tape one-run `1^(c+3)`. -/
@[simp]
def o3Word : ℕ → List (Fin 2)
  | 0 => [1, 1, 1]
  | c + 1 => 1 :: o3Word c

/-- Prepend `z` zeros to a word `w`. -/
@[simp]
def zRunWord : ℕ → List (Fin 2) → List (Fin 2)
  | 0, w => w
  | z + 1, w => 0 :: zRunWord z w

@[simp]
def rFirstWord (z c : ℕ) : List (Fin 2) := zRunWord z (o3Word c)

@[simp]
def rPairWord (p : ℕ × ℕ) : List (Fin 2) := 0 :: zRunWord p.1 (o3Word p.2)

@[simp]
def encRRest : List (ℕ × ℕ) → zB
  | [] => default
  | p :: rest => rPairWord p +> encRRest rest

@[simp]
def encRight : RRight → zB
  | .empty => default
  | .runs z c rest => rFirstWord z c +> encRRest rest

@[simp]
def rWords : RRight → List (List (Fin 2))
  | .empty => []
  | .runs z c rest => rFirstWord z c :: rest.map rPairWord

abbrev SegState := SegMode × ℕ × List ℕ × RRight

@[simp]
def modeOf (s : SegState) : SegMode := s.1

@[simp]
def bSucc (x : Fin 7) : Fin 7 := ⟨min (x.1 + 1) 6, by omega⟩

@[simp]
def bCap : ℕ → Fin 7
  | 0 => 0
  | b + 1 => bSucc (bCap b)

@[simp]
def zSucc (x : Fin 8) : Fin 8 :=
  if h : x.1 < 5 then ⟨x.1 + 1, by omega⟩
  else if x.1 = 5 then 6
  else if x.1 = 6 then 7
  else 6

@[simp]
def zCap : ℕ → Fin 8
  | 0 => 0
  | z + 1 => zSucc (zCap z)

@[simp]
def cSucc (x : Fin 4) : Fin 4 := ⟨min (x.1 + 1) 3, by omega⟩

@[simp]
def cCap : ℕ → Fin 4
  | 0 => 0
  | c + 1 => cSucc (cCap c)

@[simp]
def pushLt (pos : Bool) (lk : Fin 8) : Fin 8 :=
  if pos then
    if lk.1 == 0 || lk.1 == 2 then 2
    else if lk.1 == 1 || lk.1 == 3 then 3
    else 7
  else
    if lk.1 == 0 then 1
    else if lk.1 == 1 then 4
    else if lk.1 == 2 then 5
    else if lk.1 == 3 then 6
    else 7

@[simp]
def classifyLt : List ℕ → Fin 8
  | [] => 0
  | a :: Lt => pushLt (decide (0 < a)) (classifyLt Lt)

@[simp]
def ValidRestPair (p : ℕ × ℕ) : Prop := (zCap p.1).1 ≤ (cCap p.2).1 ∨ 2 ≤ (cCap p.2).1

@[simp]
def ValidRest : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: rest => ValidRestPair p ∧ ValidRest rest

def validFront (m : SegMode) (bc : Fin 7) (lk : Fin 8) (ho : Bool) (zc : Fin 8) (cc : Fin 4) : Bool :=
  match m, ho with
  | .mDR, false => zc.1 == 0 && cc.1 == 0 && (bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3))
  | .mDR, true =>
    match zc.1, cc.1 with
    | 0, 0 => bc.1 == 1 && (2 <= lk.1 && lk.1 <= 3)
    | 0, 1 => bc.1 == 1 && (2 <= lk.1 && lk.1 <= 3)
    | 0, 2 => bc.1 == 1 && (2 <= lk.1 && lk.1 <= 3)
    | 0, 3 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3)
    | 1, 1 => bc.1 == 1 && (2 <= lk.1 && lk.1 <= 3)
    | 1, 2 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3)
    | 1, 3 => (bc.1 == 1 && lk.1 <= 6) || (bc.1 == 2 && lk.1 == 0) || (3 <= bc.1 && lk.1 <= 3)
    | 2, 2 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3)
    | 2, 3 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3)
    | 3, 0 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 6)
    | 3, 1 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 6)
    | 3, 2 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 6)
    | 3, 3 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 6)
    | 4, 1 => bc.1 == 1 && lk.1 == 1
    | 4, 2 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3)
    | 4, 3 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3)
    | 5, 2 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 6)
    | 5, 3 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 6)
    | 6, 2 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3)
    | 6, 3 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 3)
    | 7, 2 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 6)
    | 7, 3 => bc.1 == 1 && (1 <= lk.1 && lk.1 <= 6)
    | _, _ => false
  | .mCR0, false => zc.1 == 0 && cc.1 == 0 && (((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3))
  | .mCR0, true =>
    match zc.1, cc.1 with
    | 0, 1 => bc.1 == 1 && lk.1 == 0
    | 0, 2 => (bc.1 == 1 && lk.1 == 0) || (2 <= bc.1 && lk.1 <= 3)
    | 0, 3 => bc.1 == 1 && lk.1 == 0
    | 1, 0 => ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 1, 1 => ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 1, 2 => ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 1, 3 => ((1 <= bc.1 && bc.1 <= 2) && lk.1 == 0) || (3 <= bc.1 && lk.1 <= 3)
    | 2, 1 => ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 2, 2 => (bc.1 == 1 && lk.1 == 0) || (2 <= bc.1 && lk.1 <= 3)
    | 2, 3 => 1 <= bc.1 && lk.1 <= 3
    | 3, 2 => (bc.1 == 1 && lk.1 == 0) || ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 3, 3 => (bc.1 == 1 && lk.1 == 0) || ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 4, 0 => 1 <= bc.1 && lk.1 <= 3
    | 4, 1 => 1 <= bc.1 && lk.1 <= 3
    | 4, 2 => 1 <= bc.1 && lk.1 <= 3
    | 4, 3 => 1 <= bc.1 && lk.1 <= 3
    | 5, 1 => bc.1 == 1 && lk.1 == 0
    | 5, 2 => (bc.1 == 1 && lk.1 == 0) || ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 5, 3 => (bc.1 == 1 && lk.1 == 0) || ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 6, 2 => 1 <= bc.1 && lk.1 <= 3
    | 6, 3 => 1 <= bc.1 && lk.1 <= 3
    | 7, 2 => (bc.1 == 1 && lk.1 == 0) || ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | 7, 3 => (bc.1 == 1 && lk.1 == 0) || ((3 <= bc.1 && bc.1 <= 4) && (2 <= lk.1 && lk.1 <= 3)) || (bc.1 == 5 && (lk.1 == 0 || lk.1 == 2 || lk.1 == 3)) || (bc.1 == 6 && lk.1 <= 3)
    | _, _ => false
  | .mFL, false => false
  | .mFL, true =>
    match zc.1, cc.1 with
    | 0, 1 => 1 <= bc.1 && lk.1 <= 3
    | 0, 3 => (bc.1 == 1 && lk.1 == 0) || (2 <= bc.1 && lk.1 <= 3)
    | _, _ => false
  | .mCL, false => false
  | .mCL, true =>
    match zc.1, cc.1 with
    | 1, 0 => bc.1 == 2 && (2 <= lk.1 && lk.1 <= 3)
    | 1, 1 => bc.1 == 2 && (1 <= lk.1 && lk.1 <= 3)
    | 1, 2 => (bc.1 == 2 && lk.1 <= 6) || (bc.1 == 3 && lk.1 == 0) || (4 <= bc.1 && lk.1 <= 3)
    | 1, 3 => ((0 <= bc.1 && bc.1 <= 1) && lk.1 <= 3) || (bc.1 == 2 && lk.1 <= 6) || (3 <= bc.1 && lk.1 <= 3)
    | 3, 0 => 3 <= bc.1 && lk.1 <= 3
    | 3, 1 => (bc.1 == 2 && lk.1 == 0) || (3 <= bc.1 && lk.1 <= 3)
    | 3, 2 => (bc.1 == 1 && lk.1 == 0) || (2 <= bc.1 && lk.1 <= 3)
    | 3, 3 => (bc.1 == 1 && lk.1 == 0) || (2 <= bc.1 && lk.1 <= 3)
    | 5, 1 => bc.1 == 1 && lk.1 == 0
    | 5, 2 => ((1 <= bc.1 && bc.1 <= 2) && lk.1 == 0) || (3 <= bc.1 && lk.1 <= 3)
    | 5, 3 => ((1 <= bc.1 && bc.1 <= 2) && lk.1 == 0) || (3 <= bc.1 && lk.1 <= 3)
    | 7, 2 => bc.1 == 1 && lk.1 == 0
    | 7, 3 => bc.1 == 1 && lk.1 == 0
    | _, _ => false

def ValidSeg : SegState → Prop
  | (m, b, Lt, .empty) => validFront m (bCap b) (classifyLt Lt) false 0 0 = true
  | (m, b, Lt, .runs z c rest) =>
      ValidRest rest ∧ validFront m (bCap b) (classifyLt Lt) true (zCap z) (cCap c) = true

@[simp]
def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.reg [1] s.2.1, .finWord (s.2.2.1.map lWord)]

@[simp]
def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.finWord (rWords s.2.2.2)]

theorem append_assoc_blank (a b : List (Fin 2)) (s : zB) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

theorem evalSegRegion_lWords (Lt : List ℕ) :
    evalSegRegion (.finWord (Lt.map lWord)) +> (default : zB) = encLWords Lt := by
  induction Lt with
  | nil => simp [evalSegRegion, encLWords, listblank_append_nil]
  | cons a rest ih =>
    simp only [List.map_cons, evalSegRegion, encLWords, ← ih]
    exact append_assoc_blank (lWord a) (evalSegRegion (.finWord (rest.map lWord))) default

theorem evalSegRegion_ones (b : ℕ) (Lt : List ℕ) :
    evalSegRegion (.reg [1] b) +> encLWords Lt = encLeft b Lt := by
  simp only [evalSegRegion]
  induction b with
  | zero => simp [pow_zero_list, listblank_append_nil, encLeft]
  | succ b ih =>
    rw [pow_succ_list, List.cons_append, List.nil_append, listblank_append_cons, ih]
    rfl

theorem evalSegRegion_rRest (rest : List (ℕ × ℕ)) :
    evalSegRegion (.finWord (rest.map rPairWord)) +> (default : zB) = encRRest rest := by
  induction rest with
  | nil => simp [evalSegRegion, encRRest, listblank_append_nil]
  | cons p rs ih =>
    simp only [List.map_cons, evalSegRegion, encRRest, ← ih]
    exact append_assoc_blank (rPairWord p) (evalSegRegion (.finWord (rs.map rPairWord))) default

theorem evalSegRegion_rWords (R : RRight) :
    evalSegRegion (.finWord (rWords R)) +> (default : zB) = encRight R := by
  cases R with
  | empty => simp [rWords, evalSegRegion, encRight, listblank_append_nil]
  | runs z c rest =>
    simp only [rWords, evalSegRegion, encRight, ← evalSegRegion_rRest rest]
    exact append_assoc_blank (rFirstWord z c) (evalSegRegion (.finWord (rest.map rPairWord))) default

@[simp]
theorem evalSegmentedHalf_segsL (m : SegMode) (b : ℕ) (Lt : List ℕ) (R : RRight) :
    evalSegmentedHalf (segsL (m, b, Lt, R)) = encLeft b Lt := by
  simp only [segsL, evalSegmentedHalf, evalSegRegion_lWords, evalSegRegion_ones]

@[simp]
theorem evalSegmentedHalf_segsR (m : SegMode) (b : ℕ) (Lt : List ℕ) (R : RRight) :
    evalSegmentedHalf (segsR (m, b, Lt, R)) = encRight R :=
  evalSegRegion_rWords R

theorem oWord_nth_zero (a : ℕ) (t : zB) : (oWord a +> t).nth 0 = 1 := by
  cases a <;> simp only [oWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_001_oWord (a : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 0, 1] t) :
    WordRunStack.NoFactor [0, 0, 1] (oWord a +> t) := by
  induction a with
  | zero =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) t ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ a ih =>
    simp only [oWord, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem noFactor_001_encLWords : ∀ Lt : List ℕ, WordRunStack.NoFactor [0, 0, 1] (encLWords Lt)
  | [] => WordRunStack.noFactor_default [0, 0, 1] 2 (by decide) (by decide)
  | a :: Lt => by
    simp only [encLWords, lWord, ListBlank.append]
    have ho := noFactor_001_oWord a (encLWords Lt) (noFactor_001_encLWords Lt)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (0 : Fin 2) _ ho 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, oWord_nth_zero]; decide)

theorem noFactor_001_encLeft :
    ∀ (b : ℕ) (Lt : List ℕ), WordRunStack.NoFactor [0, 0, 1] (encLeft b Lt)
  | 0, Lt => noFactor_001_encLWords Lt
  | b + 1, Lt => by
    simp only [encLeft]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 0, 1] (1 : Fin 2) _
      (noFactor_001_encLeft b Lt) 0 (by decide) (by rw [WordRunStack.nth_cons_zero]; decide)

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsL [0, 0, 1]
    (fun ⟨_, b, Lt, _⟩ _ => by rw [evalSegmentedHalf_segsL]; exact noFactor_001_encLeft b Lt)

theorem o3Word_nth_zero (c : ℕ) (t : zB) : (o3Word c +> t).nth 0 = 1 := by
  cases c <;> simp only [o3Word, ListBlank.append, WordRunStack.nth_cons_zero]

theorem o3Word_nth_one (c : ℕ) (t : zB) : (o3Word c +> t).nth 1 = 1 := by
  cases c <;> simp only [o3Word, ListBlank.append,
    WordRunStack.nth_cons_succ, WordRunStack.nth_cons_zero, o3Word_nth_zero]

theorem noFactor_010_o3Word (c : ℕ) (t : zB) (ht : WordRunStack.NoFactor [0, 1, 0] t) :
    WordRunStack.NoFactor [0, 1, 0] (o3Word c +> t) := by
  induction c with
  | zero =>
    simp only [o3Word, ListBlank.append]
    have h1 := WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) t ht 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
    have h2 := WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) _ h1 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) _ h2 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)
  | succ c ih =>
    simp only [o3Word, ListBlank.append]
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (1 : Fin 2) _ ih 0 (by decide)
      (by rw [WordRunStack.nth_cons_zero]; decide)

theorem zRunWord_o3_nth_zero (z c : ℕ) (t : zB) :
    (zRunWord (z + 1) (o3Word c) +> t).nth 0 = 0 := by
  simp only [zRunWord, ListBlank.append, WordRunStack.nth_cons_zero]

theorem noFactor_010_zRunWord_o3 :
    ∀ (z c : ℕ) (t : zB), WordRunStack.NoFactor [0, 1, 0] t →
      WordRunStack.NoFactor [0, 1, 0] (zRunWord z (o3Word c) +> t)
  | 0, c, t, ht => noFactor_010_o3Word c t ht
  | 1, c, t, ht => by
    simp only [zRunWord, ListBlank.append]
    have ho := noFactor_010_o3Word c t ht
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (0 : Fin 2) (o3Word c +> t) ho 2
      (by decide)
      (by rw [WordRunStack.nth_cons_succ, o3Word_nth_one]; decide)
  | z + 2, c, t, ht => by
    have ih := noFactor_010_zRunWord_o3 (z + 1) c t ht
    have h0 := zRunWord_o3_nth_zero z c t
    change WordRunStack.NoFactor [0, 1, 0] ((0 : Fin 2) >> (zRunWord (z + 1) (o3Word c) +> t))
    exact WordRunStack.noFactor_cons_of_nth_ne [0, 1, 0] (0 : Fin 2) _ ih 1 (by decide)
      (by rw [WordRunStack.nth_cons_succ, h0]; decide)

theorem noFactor_010_encRRest :
    ∀ rest : List (ℕ × ℕ), WordRunStack.NoFactor [0, 1, 0] (encRRest rest)
  | [] => WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  | (zi, ci) :: rest => by
    change WordRunStack.NoFactor [0, 1, 0] (zRunWord (zi + 1) (o3Word ci) +> encRRest rest)
    exact noFactor_010_zRunWord_o3 (zi + 1) ci (encRRest rest) (noFactor_010_encRRest rest)

theorem noFactor_010_encRight (R : RRight) : WordRunStack.NoFactor [0, 1, 0] (encRight R) := by
  cases R with
  | empty => exact WordRunStack.noFactor_default [0, 1, 0] 1 (by decide) (by decide)
  | runs z c rest =>
    exact noFactor_010_zRunWord_o3 z c (encRRest rest) (noFactor_010_encRRest rest)

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR :=
  WordRunStack.isNowhereDenseHalf_of_noFactor ValidSeg segsR [0, 1, 0]
    (fun ⟨_, _, _, R⟩ _ => by rw [evalSegmentedHalf_segsR]; exact noFactor_010_encRight R)

theorem segs_len_le_three (s : SegState) (_ : ValidSeg s) :
    (segsL s).length ≤ 3 ∧ (segsR s).length ≤ 3 := by
  simp [segsL, segsR]

@[simp]
def evalSegCfg : SegMode → ℕ → List ℕ → RRight → Cfg (Fin 2) (Fin 6)
  | .mDR, b, Lt, R =>
    (applyView (.id []) (encLeft b Lt)) {{3}}> (applyView (.id []) (encRight R))
  | .mCR0, b, Lt, R =>
    (applyView (.id [0]) (encLeft b Lt)) {{2}}> (applyView (.id []) (encRight R))
  | .mFL, b, Lt, R =>
    (applyView (.id []) (encLeft b Lt)) <{{5}} (applyView (.id []) (encRight R))
  | .mCL, b, Lt, R =>
    (applyView (.id []) (encLeft b Lt)) <{{2}} (applyView (.id []) (encRight R))

@[simp]
def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 s.2.1 s.2.2.1 s.2.2.2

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
  | mDR =>
    refine ⟨3, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, b, Lt, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mCR0 =>
    refine ⟨2, .id [0], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, b, Lt, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inr rfl)
  | mFL =>
    refine ⟨5, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, b, Lt, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)
  | mCL =>
    refine ⟨2, .id [], .id [], by decide, by decide, ?_⟩
    rintro ⟨_, b, Lt, R⟩ _ rfl
    rw [evalSegmentedHalf_segsL, evalSegmentedHalf_segsR]
    exact Or.inr (Or.inl rfl)

@[simp]
def unburyR : List (ℕ × ℕ) → RRight
  | [] => .empty
  | (zi, ci) :: rest => .runs (zi + 1) ci rest

theorem encRRest_eq_unburyR (rest : List (ℕ × ℕ)) :
    encRRest rest = encRight (unburyR rest) := by
  cases rest with
  | nil => rfl
  | cons p rs =>
    rcases p with ⟨zi, ci⟩
    simp [encRRest, unburyR, encRight, rPairWord, rFirstWord, zRunWord, ListBlank.append]

@[simp]
def cfgHaltFL (c : ℕ) (rest : List (ℕ × ℕ)) : Cfg (Fin 2) (Fin 6) :=
  (default : zB) <{{5}} encRight (.runs 0 c rest)

theorem step_cfgHaltFL_isNone (c : ℕ) (rest : List (ℕ × ℕ)) :
    (step target_tm (cfgHaltFL c rest)).isNone := by
  simp [cfgHaltFL, step, target_tm, default_head]

@[simp]
def s₀ : SegState := (.mDR, 1, [0], .empty)

theorem validSeg_s₀ : ValidSeg s₀ := by
  simp only [s₀, ValidSeg]
  decide

theorem init_reaches_segmented_system :
    (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : zB) {{0}}> (default : zB)) := rfl
  rw [h_init]
  simp only [s₀, evalCfg, evalSegCfg, applyView, encLeft, encLWords, lWord, oWord, encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem encLeft_succ_eq_oWord (b : ℕ) (Lt : List ℕ) :
    encLeft (b + 1) Lt = oWord b +> encLWords Lt := by
  induction b with
  | zero => simp [encLeft, oWord, ListBlank.append]
  | succ b ih =>
    change (1 : Fin 2) >> encLeft (b + 1) Lt = (1 : Fin 2) >> (oWord b +> encLWords Lt)
    rw [ih]

theorem drain_ones_step (b : ℕ) (Lt : List ℕ) (t : zB) :
    (((0 : Fin 2) >> encLeft b Lt) {{2}}> ((1 : Fin 2) >> t)) [target_tm]⊢⁺
      (((0 : Fin 2) >> encLeft (b + 1) Lt) {{2}}> t) := by
  simp only [encLeft, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, zero_cons_default, default_head, default_tail]
  execute

theorem drain_o3Word (b : ℕ) (Lt : List ℕ) (c : ℕ) (t : zB) :
    (((0 : Fin 2) >> encLeft b Lt) {{2}}> (o3Word c +> t)) [target_tm]⊢⁺
      (((0 : Fin 2) >> encLeft (b + c + 3) Lt) {{2}}> t) := by
  induction c generalizing b with
  | zero =>
    simp only [o3Word, ListBlank.append, Nat.add_zero]
    have h1 := drain_ones_step b Lt ((1 : Fin 2) >> (1 : Fin 2) >> t)
    have h2 := drain_ones_step (b + 1) Lt ((1 : Fin 2) >> t)
    have h3 := drain_ones_step (b + 2) Lt t
    exact stepPlus_trans h1 (stepPlus_trans h2 h3)
  | succ c ih =>
    simp only [o3Word, ListBlank.append]
    have h1 := drain_ones_step b Lt (o3Word c +> t)
    have h2 := ih (b + 1)
    have heq : b + 1 + c + 3 = b + (c + 1) + 3 := by omega
    rw [heq] at h2
    exact stepPlus_trans h1 h2

-- Mode mCR0 transitions
theorem step_mCR0_empty (b : ℕ) (Lt : List ℕ) :
    (evalSegCfg .mCR0 (b + 1) Lt .empty) [target_tm]⊢⁺ evalSegCfg .mDR 1 (b :: Lt) .empty := by
  rw [evalSegCfg, evalSegCfg, encLeft_succ_eq_oWord]
  simp only [applyView, encLeft, encLWords, lWord, encRight,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mCR0_zsucc (b z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCR0 (b + 1) Lt (.runs (z + 1) c rest)) [target_tm]⊢⁺
      evalSegCfg .mDR 1 (b :: Lt) (.runs z c rest) := by
  rw [evalSegCfg, evalSegCfg, encLeft_succ_eq_oWord]
  simp only [applyView, encLeft, encLWords, lWord,
    encRight, rFirstWord, zRunWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mCR0_z0 (b c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCR0 b Lt (.runs 0 c rest)) [target_tm]⊢⁺
      evalSegCfg .mCR0 (b + c + 3) Lt (unburyR rest) := by
  rw [evalSegCfg, evalSegCfg, ← encRRest_eq_unburyR]
  simp only [applyView, encRight, rFirstWord, zRunWord, ListBlank.append]
  exact drain_o3Word b Lt c (encRRest rest)

-- Mode mDR transitions
theorem step_mDR_1_empty_nil_halt :
    (evalSegCfg .mDR 1 [] .empty) [target_tm]⊢⁺ cfgHaltFL 1 [] := by
  simp only [evalSegCfg, cfgHaltFL, applyView, encLeft, encLWords, encRight, rFirstWord, zRunWord,
    o3Word, encRRest, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_1_empty_cons (a : ℕ) (Lt : List ℕ) :
    (evalSegCfg .mDR 1 (a :: Lt) .empty) [target_tm]⊢⁺
      evalSegCfg .mFL (a + 1) Lt (.runs 0 1 []) := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encLWords, lWord,
    encRight, rFirstWord, zRunWord, o3Word, encRRest, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    zero_cons_default, default_head, default_tail]
  execute

theorem step_mDR_z0 (b c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mDR b Lt (.runs 0 c rest)) [target_tm]⊢⁺
      evalSegCfg .mCR0 (b + c + 2) Lt (unburyR rest) := by
  cases c with
  | zero =>
    have h1 : (evalSegCfg .mDR b Lt (.runs 0 0 rest)) [target_tm]⊢⁺
        (((0 : Fin 2) >> encLeft b Lt) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> encRRest rest)) := by
      simp only [evalSegCfg, applyView, encRight, rFirstWord, zRunWord, o3Word,
        ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
      execute
    have h2 := drain_ones_step b Lt ((1 : Fin 2) >> encRRest rest)
    have h3 := drain_ones_step (b + 1) Lt (encRRest rest)
    have hfin := stepPlus_trans h1 (stepPlus_trans h2 h3)
    simpa only [evalSegCfg, applyView, ListBlank.append, Nat.add_zero, encRRest_eq_unburyR] using hfin
  | succ c' =>
    have h1 : (evalSegCfg .mDR b Lt (.runs 0 (c' + 1) rest)) [target_tm]⊢⁺
        (((0 : Fin 2) >> encLeft b Lt) {{2}}> (o3Word c' +> encRRest rest)) := by
      cases c' <;>
      · simp only [evalSegCfg, applyView, encRight, rFirstWord, zRunWord, o3Word,
          ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
        execute
    have h2 := drain_o3Word b Lt c' (encRRest rest)
    have heq : b + c' + 3 = b + (c' + 1) + 2 := by omega
    rw [heq] at h2
    have hfin := stepPlus_trans h1 h2
    simpa only [evalSegCfg, applyView, ListBlank.append, encRRest_eq_unburyR] using hfin

theorem step_mDR_z1 (b c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mDR (b + 1) Lt (.runs 1 (c + 1) rest)) [target_tm]⊢⁺
      evalSegCfg .mCL (b + 2) Lt (.runs 1 c rest) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rFirstWord, zRunWord, o3Word,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_z2 (b c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mDR (b + 1) Lt (.runs 2 c rest)) [target_tm]⊢⁺
      evalSegCfg .mFL (b + 2) Lt (.runs 0 (c + 1) rest) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rFirstWord, zRunWord, o3Word,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mDR_1_z3_nil_halt (zi c : ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mDR 1 [] (.runs (zi + 3) c rest)) [target_tm]⊢⁺
      cfgHaltFL 1 ((zi, c) :: rest) := by
  simp only [evalSegCfg, cfgHaltFL, applyView, encLeft, encLWords, encRight, rFirstWord, zRunWord,
    o3Word, encRRest, rPairWord, ListBlank.append, Turing.ListBlank.head_cons,
    Turing.ListBlank.tail_cons, default_head, default_tail]
  execute

theorem step_mDR_1_z3_cons (a zi c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mDR 1 (a :: Lt) (.runs (zi + 3) c rest)) [target_tm]⊢⁺
      evalSegCfg .mFL (a + 1) Lt (.runs 0 1 ((zi, c) :: rest)) := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encLWords, lWord,
    encRight, rFirstWord, zRunWord, o3Word, encRRest, rPairWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mFL transitions
theorem step_mFL_1_nil (c : ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mFL 1 [] (.runs 0 c rest)) [target_tm]⊢⁺
      evalSegCfg .mCR0 1 [] (.runs 0 c rest) := by
  simp only [evalSegCfg, applyView, encLeft, encLWords, encRight, rFirstWord, zRunWord, o3Word,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mFL_1_cons (a c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mFL 1 (a :: Lt) (.runs 0 c rest)) [target_tm]⊢⁺
      evalSegCfg .mCR0 (a + 1) Lt (.runs 0 (c + 1) rest) := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encLWords, lWord,
    encRight, rFirstWord, zRunWord, o3Word, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mFL_2_nil_halt (c : ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mFL 2 [] (.runs 0 c rest)) [target_tm]⊢⁺ cfgHaltFL (c + 3) rest := by
  simp only [evalSegCfg, cfgHaltFL, applyView, encLeft, encLWords, encRight, rFirstWord, zRunWord,
    o3Word, ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mFL_2_cons (a c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mFL 2 (a :: Lt) (.runs 0 c rest)) [target_tm]⊢⁺
      evalSegCfg .mFL (a + 1) Lt (.runs 0 (c + 3) rest) := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encLWords, lWord,
    encRight, rFirstWord, zRunWord, o3Word, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

@[simp]
def sweepOnesFL : List ℕ → ℕ → List ℕ × ℕ
  | [], c => ([], c)
  | 1 :: Lt, c => sweepOnesFL Lt (c + 3)
  | a :: Lt, c => (a :: Lt, c)

theorem step_mFL_2_ones_sweep (Lt : List ℕ) (c : ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mFL 2 Lt (.runs 0 c rest)) [target_tm]⊢*
      evalSegCfg .mFL 2 (sweepOnesFL Lt c).1 (.runs 0 (sweepOnesFL Lt c).2 rest) := by
  induction Lt generalizing c with
  | nil => exact stepStar_refl target_tm _
  | cons a Lt ih =>
    rcases a with _ | _ | a'
    · exact stepStar_refl target_tm _
    · exact stepStar_trans (stepPlus_stepStar (step_mFL_2_cons 1 c Lt rest)) (ih (c + 3))
    · exact stepStar_refl target_tm _

theorem step_mFL_succ3 (b0 c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mFL (b0 + 3) Lt (.runs 0 c rest)) [target_tm]⊢⁺
      evalSegCfg .mCL b0 Lt (.runs 1 (c + 2) rest) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rFirstWord, zRunWord, o3Word,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Mode mCL transitions
theorem step_mCL_0_nil (z c : ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCL 0 [] (.runs (z + 1) c rest)) [target_tm]⊢⁺
      evalSegCfg .mDR 1 [] (.runs (z + 1) c rest) := by
  simp only [evalSegCfg, applyView, encLeft, encLWords, encRight, rFirstWord, zRunWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mCL_0_cons (a z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCL 0 (a :: Lt) (.runs (z + 1) c rest)) [target_tm]⊢⁺
      evalSegCfg .mDR (a + 2) Lt (.runs (z + 1) c rest) := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encLWords, lWord,
    encRight, rFirstWord, zRunWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mCL_1_nil (z c : ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCL 1 [] (.runs (z + 1) c rest)) [target_tm]⊢⁺
      evalSegCfg .mCR0 1 [] (.runs (z + 1) c rest) := by
  simp only [evalSegCfg, applyView, encLeft, encLWords, encRight, rFirstWord, zRunWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mCL_1_cons (a z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCL 1 (a :: Lt) (.runs (z + 1) c rest)) [target_tm]⊢⁺
      evalSegCfg .mCR0 (a + 2) Lt (.runs (z + 1) c rest) := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encLWords, lWord,
    encRight, rFirstWord, zRunWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mCL_2_nil (z c : ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCL 2 [] (.runs (z + 1) c rest)) [target_tm]⊢⁺
      evalSegCfg .mCL 1 [] (.runs (z + 3) c rest) := by
  simp only [evalSegCfg, applyView, encLeft, encLWords, encRight, rFirstWord, zRunWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons,
    default_head, default_tail]
  execute

theorem step_mCL_2_cons (a z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCL 2 (a :: Lt) (.runs (z + 1) c rest)) [target_tm]⊢⁺
      evalSegCfg .mCL (a + 2) Lt (.runs (z + 3) c rest) := by
  simp only [evalSegCfg, applyView, ← encLeft_succ_eq_oWord, encLeft, encLWords, lWord,
    encRight, rFirstWord, zRunWord, ListBlank.append,
    Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

theorem step_mCL_succ3 (b0 z c : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ)) :
    (evalSegCfg .mCL (b0 + 3) Lt (.runs (z + 1) c rest)) [target_tm]⊢⁺
      evalSegCfg .mCR0 (b0 + 1) Lt (.runs (z + 2) c rest) := by
  simp only [evalSegCfg, applyView, encLeft, encRight, rFirstWord, zRunWord,
    ListBlank.append, Turing.ListBlank.head_cons, Turing.ListBlank.tail_cons]
  execute

-- Abstraction homomorphism & finite transition lemmas
theorem bCap_eq_min (b : ℕ) : (bCap b).1 = min b 6 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [bCap, bSucc, ih]; omega

theorem cCap_eq_min (c : ℕ) : (cCap c).1 = min c 3 := by
  induction c with
  | zero => rfl
  | succ c ih => simp [cCap, cSucc, ih]; omega

theorem cCap_add3 (c : ℕ) : cCap (c + 3) = 3 := by
  ext; rw [cCap_eq_min]; change min (c + 3) 3 = 3; omega

@[simp]
def bAdd2 (bc : Fin 7) (cc : Fin 4) : Fin 7 := ⟨min (bc.1 + cc.1 + 2) 6, by omega⟩

@[simp]
def bAdd3 (bc : Fin 7) (cc : Fin 4) : Fin 7 := ⟨min (bc.1 + cc.1 + 3) 6, by omega⟩

theorem bCap_add_c_2 (b c : ℕ) (hb : 1 ≤ b) : bCap (b + c + 2) = bAdd2 (bCap b) (cCap c) := by
  ext; simp only [bAdd2, bCap_eq_min, cCap_eq_min]; omega

theorem bCap_add_c_3 (b c : ℕ) : bCap (b + c + 3) = bAdd3 (bCap b) (cCap c) := by
  ext; simp only [bAdd3, bCap_eq_min, cCap_eq_min]; omega

theorem decide_pos_eq_bSucc (b : ℕ) : decide (0 < b) = decide (1 ≤ (bCap b).1) := by
  rw [bCap_eq_min]
  by_cases h : 0 < b <;> simp [h] <;> omega

theorem vf_mCR0_b_ne_0 (lk : Fin 8) (ho : Bool) (zc : Fin 8) (cc : Fin 4) :
    validFront .mCR0 0 lk ho zc cc = false := by
  revert cc zc ho lk; decide

theorem vf_mDR_b_ne_0 (lk : Fin 8) (ho : Bool) (zc : Fin 8) (cc : Fin 4) :
    validFront .mDR 0 lk ho zc cc = false := by
  revert cc zc ho lk; decide

theorem vf_mFL_b_ne_0 (lk : Fin 8) (ho : Bool) (zc : Fin 8) (cc : Fin 4) :
    validFront .mFL 0 lk ho zc cc = false := by
  revert cc zc ho lk; decide

theorem vf_mFL_empty_false (bc : Fin 7) (lk : Fin 8) :
    validFront .mFL bc lk false 0 0 = false := by
  revert lk bc; decide

theorem vf_mCL_empty_false (bc : Fin 7) (lk : Fin 8) :
    validFront .mCL bc lk false 0 0 = false := by
  revert lk bc; decide

theorem vf_mFL_z_ne_0 (bc : Fin 7) (lk : Fin 8) (nzc : Fin 8) (cc : Fin 4) :
    validFront .mFL bc lk true (zSucc nzc) cc = false := by
  revert cc nzc lk bc; decide

theorem vf_mCL_z0_false (bc : Fin 7) (lk : Fin 8) (cc : Fin 4) :
    validFront .mCL bc lk true 0 cc = false := by
  revert cc lk bc; decide

theorem vf_mCR0_empty_step (bc : Fin 7) (lk : Fin 8)
    (h : validFront .mCR0 (bSucc bc) lk false 0 0 = true) :
    validFront .mDR 1 (pushLt (decide (1 ≤ bc.1)) lk) false 0 0 = true := by
  revert h lk bc; decide

theorem vf_mCR0_zsucc_step (bc : Fin 7) (lk : Fin 8) (nzc : Fin 8) (cc : Fin 4)
    (h : validFront .mCR0 (bSucc bc) lk true (zSucc nzc) cc = true) :
    validFront .mDR 1 (pushLt (decide (1 ≤ bc.1)) lk) true nzc cc = true := by
  revert h cc nzc lk bc; decide

theorem vf_mCR0_z0_base (bc : Fin 7) (lk : Fin 8) (cc : Fin 4)
    (h : validFront .mCR0 bc lk true 0 cc = true) :
    validFront .mCR0 (bAdd3 bc cc) lk false 0 0 = true := by
  revert h cc lk bc; decide

theorem vf_mDR_z0_base (bc : Fin 7) (lk : Fin 8) (cc : Fin 4)
    (h : validFront .mDR bc lk true 0 cc = true) :
    validFront .mCR0 (bAdd2 bc cc) lk false 0 0 = true := by
  revert h cc lk bc; decide

theorem vf_unbury_runs (nbc : Fin 7) (lk : Fin 8) (zic : Fin 8) (cic : Fin 4)
    (hb : validFront .mCR0 nbc lk false 0 0 = true)
    (hp : zic.1 ≤ cic.1 ∨ 2 ≤ cic.1) :
    validFront .mCR0 nbc lk true (zSucc zic) cic = true := by
  revert hp hb cic zic lk nbc; decide

theorem validSeg_unbury_mCR0 (b : ℕ) (Lt : List ℕ) (rest : List (ℕ × ℕ))
    (hb : validFront .mCR0 (bCap b) (classifyLt Lt) false 0 0 = true)
    (hr : ValidRest rest) :
    ValidSeg (.mCR0, b, Lt, unburyR rest) := by
  cases rest with
  | nil => exact hb
  | cons p rs =>
    rcases p with ⟨zi, ci⟩
    rcases hr with ⟨hp, hrs⟩
    exact ⟨hrs, vf_unbury_runs (bCap b) (classifyLt Lt) (zCap zi) (cCap ci) hb hp⟩

theorem vf_mDR_empty_b1 (bc : Fin 7) (lk : Fin 8)
    (h : validFront .mDR (bSucc bc) lk false 0 0 = true) : bc = 0 := by
  revert h lk bc; decide

theorem vf_mDR_empty_cons (ac : Fin 7) (rlk : Fin 8)
    (h : validFront .mDR 1 (pushLt (decide (1 ≤ ac.1)) rlk) false 0 0 = true) :
    validFront .mFL (bSucc ac) rlk true 0 1 = true := by
  revert h rlk ac; decide

theorem vf_mDR_z1_c_ne_0 (bc : Fin 7) (lk : Fin 8) :
    validFront .mDR bc lk true 1 0 = false := by
  revert lk bc; decide

theorem vf_mDR_z1_step (bc : Fin 7) (lk : Fin 8) (ncc : Fin 4)
    (h : validFront .mDR (bSucc bc) lk true 1 (cSucc ncc) = true) :
    validFront .mCL (bSucc (bSucc bc)) lk true 1 ncc = true := by
  revert h ncc lk bc; decide

theorem vf_mDR_z2_step (bc : Fin 7) (lk : Fin 8) (cc : Fin 4)
    (h : validFront .mDR (bSucc bc) lk true 2 cc = true) :
    validFront .mFL (bSucc (bSucc bc)) lk true 0 (cSucc cc) = true := by
  revert h cc lk bc; decide

theorem vf_mDR_z3_info (bc : Fin 7) (lk : Fin 8) (zic : Fin 8) (cc : Fin 4)
    (h : validFront .mDR (bSucc bc) lk true (zSucc (zSucc (zSucc zic))) cc = true) :
    bc = 0 ∧ (zic.1 ≤ cc.1 ∨ 2 ≤ cc.1) ∧ (1 ≤ lk.1 ∧ lk.1 ≤ 6) := by
  revert h cc zic lk bc; decide

theorem vf_mDR_z3_cons (ac : Fin 7) (rlk : Fin 8)
    (hlk : 1 ≤ (pushLt (decide (1 ≤ ac.1)) rlk).1 ∧ (pushLt (decide (1 ≤ ac.1)) rlk).1 ≤ 6) :
    validFront .mFL (bSucc ac) rlk true 0 1 = true := by
  revert hlk rlk ac; decide

theorem vf_mFL_1_nil (cc : Fin 4)
    (h : validFront .mFL 1 0 true 0 cc = true) :
    validFront .mCR0 1 0 true 0 cc = true := by
  revert h cc; decide

theorem vf_mFL_1_cons (ac : Fin 7) (rlk : Fin 8) (cc : Fin 4)
    (h : validFront .mFL 1 (pushLt (decide (1 ≤ ac.1)) rlk) true 0 cc = true) :
    validFront .mCR0 (bSucc ac) rlk true 0 (cSucc cc) = true := by
  revert h cc rlk ac; decide

theorem vf_mFL_2_sweep_one (rlk : Fin 8) (cc : Fin 4)
    (h : validFront .mFL 2 (pushLt true rlk) true 0 cc = true) :
    validFront .mFL 2 rlk true 0 3 = true := by
  revert h cc rlk; decide

theorem vf_mFL_2_cons_step (ac : Fin 7) (rlk : Fin 8) (cc : Fin 4)
    (h : validFront .mFL 2 (pushLt (decide (1 ≤ ac.1)) rlk) true 0 cc = true) :
    validFront .mFL (bSucc ac) rlk true 0 3 = true := by
  revert h cc rlk ac; decide

theorem sweepOnesFL_spec (Lt : List ℕ) (c : ℕ)
    (hv : validFront .mFL 2 (classifyLt Lt) true 0 (cCap c) = true) :
    validFront .mFL 2 (classifyLt (sweepOnesFL Lt c).1) true 0 (cCap (sweepOnesFL Lt c).2) = true ∧
      ((sweepOnesFL Lt c).1 = [] ∨ ∃ a Lt', (sweepOnesFL Lt c).1 = a :: Lt') := by
  induction Lt generalizing c with
  | nil => exact ⟨hv, Or.inl rfl⟩
  | cons a Lt ih =>
    rcases a with _ | _ | a'
    · exact ⟨hv, Or.inr ⟨0, Lt, rfl⟩⟩
    · have hv' : validFront .mFL 2 (classifyLt Lt) true 0 (cCap (c + 3)) = true := by
        rw [cCap_add3]
        exact vf_mFL_2_sweep_one (classifyLt Lt) (cCap c) hv
      exact ih (c + 3) hv'
    · exact ⟨hv, Or.inr ⟨a' + 2, Lt, rfl⟩⟩

theorem vf_mFL_succ3_step (bc0 : Fin 7) (lk : Fin 8) (cc : Fin 4)
    (h : validFront .mFL (bSucc (bSucc (bSucc bc0))) lk true 0 cc = true) :
    validFront .mCL bc0 lk true 1 (cSucc (cSucc cc)) = true := by
  revert h cc lk bc0; decide

theorem vf_mCL_0_nil (nzc : Fin 8) (cc : Fin 4)
    (h : validFront .mCL 0 0 true (zSucc nzc) cc = true) :
    validFront .mDR 1 0 true (zSucc nzc) cc = true := by
  revert h cc nzc; decide

theorem vf_mCL_0_lk (lk : Fin 8) (nzc : Fin 8) (cc : Fin 4)
    (h : validFront .mCL 0 lk true (zSucc nzc) cc = true) :
    lk.1 ≤ 3 ∧ nzc = 0 ∧ cc = 3 := by
  revert h cc nzc lk; decide

theorem vf_mCL_0_cons (ac : Fin 7) (rlk : Fin 8)
    (hlk : (pushLt (decide (1 ≤ ac.1)) rlk).1 ≤ 3) :
    validFront .mDR (bSucc (bSucc ac)) rlk true 1 3 = true := by
  revert hlk rlk ac; decide

theorem vf_mCL_1_nil (nzc : Fin 8) (cc : Fin 4)
    (h : validFront .mCL 1 0 true (zSucc nzc) cc = true) :
    validFront .mCR0 1 0 true (zSucc nzc) cc = true := by
  revert h cc nzc; decide

theorem vf_mCL_1_cons (ac : Fin 7) (rlk : Fin 8) (nzc : Fin 8) (cc : Fin 4)
    (h : validFront .mCL 1 (pushLt (decide (1 ≤ ac.1)) rlk) true (zSucc nzc) cc = true) :
    validFront .mCR0 (bSucc (bSucc ac)) rlk true (zSucc nzc) cc = true := by
  revert h cc nzc rlk ac; decide

theorem vf_mCL_2_nil (nzc : Fin 8) (cc : Fin 4)
    (h : validFront .mCL 2 0 true (zSucc nzc) cc = true) :
    validFront .mCL 1 0 true (zSucc (zSucc (zSucc nzc))) cc = true := by
  revert h cc nzc; decide

theorem vf_mCL_2_cons (ac : Fin 7) (rlk : Fin 8) (nzc : Fin 8) (cc : Fin 4)
    (h : validFront .mCL 2 (pushLt (decide (1 ≤ ac.1)) rlk) true (zSucc nzc) cc = true) :
    validFront .mCL (bSucc (bSucc ac)) rlk true (zSucc (zSucc (zSucc nzc))) cc = true := by
  revert h cc nzc rlk ac; decide

theorem vf_mCL_succ3_step (bc0 : Fin 7) (lk : Fin 8) (nzc : Fin 8) (cc : Fin 4)
    (h : validFront .mCL (bSucc (bSucc (bSucc bc0))) lk true (zSucc nzc) cc = true) :
    validFront .mCR0 (bSucc bc0) lk true (zSucc (zSucc nzc)) cc = true := by
  revert h cc nzc lk bc0; decide

theorem segmented_step_sound (m : SegMode) (b : ℕ) (Lt : List ℕ) (R : RRight)
    (hv : ValidSeg (m, b, Lt, R)) :
    ∃ cfg', ((evalSegCfg m b Lt R) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  cases m with
  | mCR0 =>
    rcases b with _ | b'
    · cases R with
      | empty => rw [ValidSeg, bCap, vf_mCR0_b_ne_0] at hv; contradiction
      | runs z c rest => rw [ValidSeg, bCap, vf_mCR0_b_ne_0] at hv; exact False.elim (by simp at hv)
    · cases R with
      | empty =>
        refine ⟨evalCfg (.mDR, 1, b' :: Lt, .empty), step_mCR0_empty b' Lt,
          Or.inl ⟨(.mDR, 1, b' :: Lt, .empty), ?_, rfl⟩⟩
        simp only [ValidSeg, classifyLt, decide_pos_eq_bSucc]
        exact vf_mCR0_empty_step (bCap b') (classifyLt Lt) hv
      | runs z c rest =>
        rcases hv with ⟨hr, hvf⟩
        rcases z with _ | z'
        · refine ⟨evalCfg (.mCR0, (b' + 1) + c + 3, Lt, unburyR rest),
            step_mCR0_z0 (b' + 1) c Lt rest,
            Or.inl ⟨(.mCR0, (b' + 1) + c + 3, Lt, unburyR rest), ?_, rfl⟩⟩
          apply validSeg_unbury_mCR0 _ _ _ _ hr
          rw [bCap_add_c_3]
          exact vf_mCR0_z0_base (bCap (b' + 1)) (classifyLt Lt) (cCap c) hvf
        · refine ⟨evalCfg (.mDR, 1, b' :: Lt, .runs z' c rest),
            step_mCR0_zsucc b' z' c Lt rest,
            Or.inl ⟨(.mDR, 1, b' :: Lt, .runs z' c rest), ⟨hr, ?_⟩, rfl⟩⟩
          simp only [classifyLt, decide_pos_eq_bSucc]
          exact vf_mCR0_zsucc_step (bCap b') (classifyLt Lt) (zCap z') (cCap c) hvf
  | mDR =>
    rcases b with _ | b'
    · cases R with
      | empty => rw [ValidSeg, bCap, vf_mDR_b_ne_0] at hv; contradiction
      | runs z c rest => rw [ValidSeg, bCap, vf_mDR_b_ne_0] at hv; exact False.elim (by simp at hv)
    · cases R with
      | empty =>
        have hbc0 : bCap b' = 0 := vf_mDR_empty_b1 (bCap b') (classifyLt Lt) hv
        have hb'0 : b' = 0 := by
          have := congrArg Fin.val hbc0
          rw [bCap_eq_min] at this; change min b' 6 = 0 at this; omega
        subst hb'0
        cases Lt with
        | nil =>
          exact ⟨cfgHaltFL 1 [], step_mDR_1_empty_nil_halt, Or.inr (step_cfgHaltFL_isNone 1 [])⟩
        | cons a Lt' =>
          refine ⟨evalCfg (.mFL, a + 1, Lt', .runs 0 1 []), step_mDR_1_empty_cons a Lt',
            Or.inl ⟨(.mFL, a + 1, Lt', .runs 0 1 []), ⟨trivial, ?_⟩, rfl⟩⟩
          simp only [ValidSeg, classifyLt, decide_pos_eq_bSucc] at hv
          exact vf_mDR_empty_cons (bCap a) (classifyLt Lt') hv
      | runs z c rest =>
        rcases hv with ⟨hr, hvf⟩
        rcases z with _ | _ | _ | zi
        · refine ⟨evalCfg (.mCR0, (b' + 1) + c + 2, Lt, unburyR rest),
            step_mDR_z0 (b' + 1) c Lt rest,
            Or.inl ⟨(.mCR0, (b' + 1) + c + 2, Lt, unburyR rest), ?_, rfl⟩⟩
          apply validSeg_unbury_mCR0 _ _ _ _ hr
          rw [bCap_add_c_2 _ _ (by omega)]
          exact vf_mDR_z0_base (bCap (b' + 1)) (classifyLt Lt) (cCap c) hvf
        · rcases c with _ | c'
          · rw [show zCap (0 + 1) = 1 from rfl, show cCap 0 = 0 from rfl, vf_mDR_z1_c_ne_0] at hvf
            contradiction
          · refine ⟨evalCfg (.mCL, b' + 2, Lt, .runs 1 c' rest),
              step_mDR_z1 b' c' Lt rest,
              Or.inl ⟨(.mCL, b' + 2, Lt, .runs 1 c' rest), ⟨hr, ?_⟩, rfl⟩⟩
            exact vf_mDR_z1_step (bCap b') (classifyLt Lt) (cCap c') hvf
        · refine ⟨evalCfg (.mFL, b' + 2, Lt, .runs 0 (c + 1) rest),
            step_mDR_z2 b' c Lt rest,
            Or.inl ⟨(.mFL, b' + 2, Lt, .runs 0 (c + 1) rest), ⟨hr, ?_⟩, rfl⟩⟩
          exact vf_mDR_z2_step (bCap b') (classifyLt Lt) (cCap c) hvf
        · rcases vf_mDR_z3_info (bCap b') (classifyLt Lt) (zCap zi) (cCap c) hvf with ⟨hbc0, hvp, hlk⟩
          have hb'0 : b' = 0 := by
            have := congrArg Fin.val hbc0
            rw [bCap_eq_min] at this; change min b' 6 = 0 at this; omega
          subst hb'0
          cases Lt with
          | nil =>
            exact ⟨cfgHaltFL 1 ((zi, c) :: rest), step_mDR_1_z3_nil_halt zi c rest,
              Or.inr (step_cfgHaltFL_isNone 1 ((zi, c) :: rest))⟩
          | cons a Lt' =>
            refine ⟨evalCfg (.mFL, a + 1, Lt', .runs 0 1 ((zi, c) :: rest)),
              step_mDR_1_z3_cons a zi c Lt' rest,
              Or.inl ⟨(.mFL, a + 1, Lt', .runs 0 1 ((zi, c) :: rest)), ⟨⟨hvp, hr⟩, ?_⟩, rfl⟩⟩
            simp only [classifyLt, decide_pos_eq_bSucc] at hlk
            exact vf_mDR_z3_cons (bCap a) (classifyLt Lt') hlk
  | mFL =>
    cases R with
    | empty => rw [ValidSeg, vf_mFL_empty_false] at hv; contradiction
    | runs z c rest =>
      rcases hv with ⟨hr, hvf⟩
      rcases z with _ | z'
      · rcases b with _ | _ | _ | b0
        · rw [bCap, vf_mFL_b_ne_0] at hvf; contradiction
        · cases Lt with
          | nil =>
            exact ⟨evalCfg (.mCR0, 1, [], .runs 0 c rest), step_mFL_1_nil c rest,
              Or.inl ⟨(.mCR0, 1, [], .runs 0 c rest), ⟨hr, vf_mFL_1_nil (cCap c) hvf⟩, rfl⟩⟩
          | cons a Lt' =>
            refine ⟨evalCfg (.mCR0, a + 1, Lt', .runs 0 (c + 1) rest),
              step_mFL_1_cons a c Lt' rest,
              Or.inl ⟨(.mCR0, a + 1, Lt', .runs 0 (c + 1) rest), ⟨hr, ?_⟩, rfl⟩⟩
            simp only [classifyLt, decide_pos_eq_bSucc] at hvf
            exact vf_mFL_1_cons (bCap a) (classifyLt Lt') (cCap c) hvf
        · have hsw := step_mFL_2_ones_sweep Lt c rest
          rcases sweepOnesFL_spec Lt c hvf with ⟨hvf', hform⟩
          rcases hform with hnil | ⟨a, Lt', hcons⟩
          · rw [hnil] at hsw
            exact ⟨cfgHaltFL ((sweepOnesFL Lt c).2 + 3) rest,
              stepStar_stepPlus_stepPlus hsw (step_mFL_2_nil_halt (sweepOnesFL Lt c).2 rest),
              Or.inr (step_cfgHaltFL_isNone ((sweepOnesFL Lt c).2 + 3) rest)⟩
          · rw [hcons] at hsw hvf'
            refine ⟨evalCfg (.mFL, a + 1, Lt', .runs 0 ((sweepOnesFL Lt c).2 + 3) rest),
              stepStar_stepPlus_stepPlus hsw (step_mFL_2_cons a (sweepOnesFL Lt c).2 Lt' rest),
              Or.inl ⟨(.mFL, a + 1, Lt', .runs 0 ((sweepOnesFL Lt c).2 + 3) rest), ⟨hr, ?_⟩, rfl⟩⟩
            simp only [classifyLt, decide_pos_eq_bSucc] at hvf'
            rw [cCap_add3]
            exact vf_mFL_2_cons_step (bCap a) (classifyLt Lt') (cCap (sweepOnesFL Lt c).2) hvf'
        · exact ⟨evalCfg (.mCL, b0, Lt, .runs 1 (c + 2) rest),
            step_mFL_succ3 b0 c Lt rest,
            Or.inl ⟨(.mCL, b0, Lt, .runs 1 (c + 2) rest), ⟨hr,
              vf_mFL_succ3_step (bCap b0) (classifyLt Lt) (cCap c) hvf⟩, rfl⟩⟩
      · rw [zCap, vf_mFL_z_ne_0] at hvf; contradiction
  | mCL =>
    cases R with
    | empty => rw [ValidSeg, vf_mCL_empty_false] at hv; contradiction
    | runs z c rest =>
      rcases hv with ⟨hr, hvf⟩
      rcases z with _ | z'
      · rw [zCap, vf_mCL_z0_false] at hvf; contradiction
      · rcases b with _ | _ | _ | b0
        · cases Lt with
          | nil =>
            exact ⟨evalCfg (.mDR, 1, [], .runs (z' + 1) c rest), step_mCL_0_nil z' c rest,
              Or.inl ⟨(.mDR, 1, [], .runs (z' + 1) c rest),
                ⟨hr, vf_mCL_0_nil (zCap z') (cCap c) hvf⟩, rfl⟩⟩
          | cons a Lt' =>
            rcases vf_mCL_0_lk (classifyLt (a :: Lt')) (zCap z') (cCap c) hvf with ⟨hlk, hzc, hcc⟩
            refine ⟨evalCfg (.mDR, a + 2, Lt', .runs (z' + 1) c rest),
              step_mCL_0_cons a z' c Lt' rest,
              Or.inl ⟨(.mDR, a + 2, Lt', .runs (z' + 1) c rest), ⟨hr, ?_⟩, rfl⟩⟩
            simp only [classifyLt, decide_pos_eq_bSucc] at hlk
            rw [zCap, hzc, hcc]
            exact vf_mCL_0_cons (bCap a) (classifyLt Lt') hlk
        · cases Lt with
          | nil =>
            exact ⟨evalCfg (.mCR0, 1, [], .runs (z' + 1) c rest), step_mCL_1_nil z' c rest,
              Or.inl ⟨(.mCR0, 1, [], .runs (z' + 1) c rest),
                ⟨hr, vf_mCL_1_nil (zCap z') (cCap c) hvf⟩, rfl⟩⟩
          | cons a Lt' =>
            refine ⟨evalCfg (.mCR0, a + 2, Lt', .runs (z' + 1) c rest),
              step_mCL_1_cons a z' c Lt' rest,
              Or.inl ⟨(.mCR0, a + 2, Lt', .runs (z' + 1) c rest), ⟨hr, ?_⟩, rfl⟩⟩
            simp only [classifyLt, decide_pos_eq_bSucc] at hvf
            exact vf_mCL_1_cons (bCap a) (classifyLt Lt') (zCap z') (cCap c) hvf
        · cases Lt with
          | nil =>
            exact ⟨evalCfg (.mCL, 1, [], .runs (z' + 3) c rest), step_mCL_2_nil z' c rest,
              Or.inl ⟨(.mCL, 1, [], .runs (z' + 3) c rest),
                ⟨hr, vf_mCL_2_nil (zCap z') (cCap c) hvf⟩, rfl⟩⟩
          | cons a Lt' =>
            refine ⟨evalCfg (.mCL, a + 2, Lt', .runs (z' + 3) c rest),
              step_mCL_2_cons a z' c Lt' rest,
              Or.inl ⟨(.mCL, a + 2, Lt', .runs (z' + 3) c rest), ⟨hr, ?_⟩, rfl⟩⟩
            simp only [classifyLt, decide_pos_eq_bSucc] at hvf
            exact vf_mCL_2_cons (bCap a) (classifyLt Lt') (zCap z') (cCap c) hvf
        · exact ⟨evalCfg (.mCR0, b0 + 1, Lt, .runs (z' + 2) c rest),
            step_mCL_succ3 b0 z' c Lt rest,
            Or.inl ⟨(.mCR0, b0 + 1, Lt, .runs (z' + 2) c rest),
              ⟨hr, vf_mCL_succ3_step (bCap b0) (classifyLt Lt) (zCap z') (cCap c) hvf⟩, rfl⟩⟩

theorem segmented_system_closed :
    ∀ s : SegState, ValidSeg s →
      ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
        ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rintro ⟨m, b, Lt, R⟩ hv
  exact segmented_step_sound m b Lt R hv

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
    ⟨[.mDR, .mCR0, .mFL, .mCL], by decide, by decide, fun m => by cases m <;> simp⟩
    segs_len_le_three
    valid_seg_modes
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    ⟨s₀, validSeg_s₀, init_reaches_segmented_system⟩
    segmented_system_closed

end BusyBeaver.M_1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_HHH1LB
