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
# Busy Beaver Machine `1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---` — `is_segmented_cryptid` (`IsSegmentedCryptid target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- Holdout #304 (797:#403 / 608:#304, 1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---)

open WordRunStack

/-- Eight segmented checkpoint modes (`q ∈ {A, B, D, E}`, `h ∈ {0, 1}`).
    Transient states `C` and `F0` resolve in 1-2 steps into `{A, B, D}`, while `F1` halts. -/
inductive SegMode where
  | mA0
  | mA1
  | mB0
  | mB1
  | mD0
  | mD1
  | mE0
  | mE1
  deriving DecidableEq

/-- Positive-count bit-run token kinds (`[0]` and `[1]`). -/
inductive TokKind where
  | z
  | o
  deriving DecidableEq

abbrev Tok := TokKind × ℕ

/-- Segmented system state `(mode, b, initL, R)` where `b` is the bottom unary `1^b`
    register on `L`, `initL` is the upper left run stack, and `R` is the right run stack. -/
abbrev SegState := SegMode × ℕ × List Tok × List Tok

def repWord (w : List (Fin 2)) : ℕ → List (Fin 2) → List (Fin 2)
  | 0, rest => rest
  | k + 1, rest => w ++ repWord w k rest

def tokWord : TokKind → List (Fin 2)
  | .z => [0]
  | .o => [1]

def expand : List Tok → List (Fin 2)
  | [] => []
  | (k, c) :: xs => repWord (tokWord k) (c + 1) (expand xs)

def tokRunPair (tc : Tok) : List (Fin 2) × ℕ :=
  (tokWord tc.1, tc.2 + 1)

def restoreL (b : ℕ) (initL : List Tok) : List Tok :=
  match b with
  | 0 => initL
  | b' + 1 => initL ++ [(.o, b')]

def splitBotOnes : List Tok → ℕ × List Tok
  | [] => (0, [])
  | [(.o, c)] => (c + 1, [])
  | [x] => (0, [x])
  | x :: y :: xs =>
      let res := splitBotOnes (y :: xs)
      (res.1, x :: res.2)

def mkSegState (m : SegMode) (L R : List Tok) : SegState :=
  let sp := splitBotOnes L
  (m, sp.1, sp.2, R)

def modeOf (s : SegState) : SegMode := s.1

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (s.2.2.1.map tokRunPair), .reg [1] s.2.1]

def segsR (s : SegState) : List (SegRegionKind (Fin 2)) :=
  [.wordRun (s.2.2.2.map tokRunPair)]

def encSegL (s : SegState) : ListBlank (Fin 2) :=
  ListBlank.append (expand (restoreL s.2.1 s.2.2.1)) default

def encSegR (s : SegState) : ListBlank (Fin 2) :=
  ListBlank.append (expand s.2.2.2) default

def modeQ : SegMode → Fin 6
  | .mA0 => 0
  | .mA1 => 0
  | .mB0 => 1
  | .mB1 => 1
  | .mD0 => 3
  | .mD1 => 3
  | .mE0 => 4
  | .mE1 => 4

def modeH : SegMode → Fin 2
  | .mA0 => 0
  | .mA1 => 1
  | .mB0 => 0
  | .mB1 => 1
  | .mD0 => 0
  | .mD1 => 1
  | .mE0 => 0
  | .mE1 => 1

def modeSpec : SegMode → SegModeSpec (Fin 2) (Fin 6)
  | .mA0 => { q := 0, dir := .mid, vL := .id [], vR := .id [] }
  | .mA1 => { q := 0, dir := .right, vL := .id [], vR := .id [1] }
  | .mB0 => { q := 1, dir := .mid, vL := .id [], vR := .id [] }
  | .mB1 => { q := 1, dir := .right, vL := .id [], vR := .id [1] }
  | .mD0 => { q := 3, dir := .mid, vL := .id [], vR := .id [] }
  | .mD1 => { q := 3, dir := .right, vL := .id [], vR := .id [1] }
  | .mE0 => { q := 4, dir := .mid, vL := .id [], vR := .id [] }
  | .mE1 => { q := 4, dir := .right, vL := .id [], vR := .id [1] }

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg modeSpec modeOf encSegL encSegR s

def mkCfg (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, ListBlank.append l default, ListBlank.append r default⟩⟩

def pop : List (Fin 2) → Fin 2 × List (Fin 2)
  | [] => (0, [])
  | b :: xs => (b, xs)

-- ============================================================================
-- 1. Bilateral Pure-Suffix DFAs (`Fin 16` on `L`, `Fin 32` on `R`) & `NoFactor`
-- ============================================================================

def okL (q : Fin 16) : Bool :=
  q.val != 4 && q.val != 5

def nextQ4 (b : Fin 2) (q : Fin 16) : Fin 16 :=
  ⟨b.val + 2 * (q.val % 8), by omega⟩

def stepL (b : Fin 2) (q : Fin 16) : Option (Fin 16) :=
  let q' := nextQ4 b q
  if okL q' then some q' else none

def runL : List (Fin 2) → Option (Fin 16)
  | [] => some 0
  | b :: xs => (runL xs).bind (stepL b)

def okR (q : Fin 32) : Bool :=
  q.val != 24 && q.val != 25

def nextQ5 (b : Fin 2) (q : Fin 32) : Fin 32 :=
  ⟨b.val + 2 * (q.val % 16), by omega⟩

def stepR (b : Fin 2) (q : Fin 32) : Option (Fin 32) :=
  let q' := nextQ5 b q
  if okR q' then some q' else none

def runR : List (Fin 2) → Option (Fin 32)
  | [] => some 0
  | b :: xs => (runR xs).bind (stepR b)

def validQH (q : Fin 6) (h : Fin 2) (qL : Fin 16) (qR : Fin 32) : Bool :=
  match q.val, h.val, qL.val with
  | 0, 0, 0 => qR.val == 0 || qR.val == 4 || qR.val == 8 || qR.val == 16 || qR.val == 20 || qR.val == 26
  | 0, 0, 3 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 0, 6 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 0, 7 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 0, 8 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 0, 0, 11 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 0, 12 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 0, 0, 14 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 0, 15 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 1, 0 => qR.val == 6 || qR.val == 14 || qR.val == 22 || qR.val == 30
  | 0, 1, 1 => qR.val == 0 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 14 || qR.val == 16 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 1, 2 => qR.val == 1 || qR.val == 3 || qR.val == 5 || qR.val == 7 || qR.val == 9 || qR.val == 11 || qR.val == 17 || qR.val == 19 || qR.val == 21 || qR.val == 23 || qR.val == 27
  | 0, 1, 3 => qR.val == 0 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 14 || qR.val == 16 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 1, 6 => qR.val == 1 || qR.val == 3 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 9 || qR.val == 11 || qR.val == 14 || qR.val == 15 || qR.val == 17 || qR.val == 19 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 27 || qR.val == 30 || qR.val == 31
  | 0, 1, 7 => qR.val == 0 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 14 || qR.val == 16 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 1, 8 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 0, 1, 9 => qR.val == 0 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 14 || qR.val == 16 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 1, 10 => qR.val == 1 || qR.val == 3 || qR.val == 5 || qR.val == 7 || qR.val == 9 || qR.val == 11 || qR.val == 17 || qR.val == 19 || qR.val == 21 || qR.val == 23 || qR.val == 27
  | 0, 1, 11 => qR.val == 0 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 14 || qR.val == 16 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 1, 12 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 0, 1, 13 => qR.val == 0 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 14 || qR.val == 16 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 0, 1, 14 => qR.val == 1 || qR.val == 3 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 9 || qR.val == 11 || qR.val == 14 || qR.val == 15 || qR.val == 17 || qR.val == 19 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 27 || qR.val == 30 || qR.val == 31
  | 0, 1, 15 => qR.val == 0 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 14 || qR.val == 16 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 1, 0, 1 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 5 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 1, 0, 3 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 12 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 28 || qR.val == 30
  | 1, 0, 7 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 12 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 28 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 1, 0, 9 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 5 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 1, 0, 11 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 12 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 28 || qR.val == 30
  | 1, 0, 13 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 1, 0, 15 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 12 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 28 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 1, 1, 1 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 12 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 28 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 1, 1, 7 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 12 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 28 || qR.val == 30
  | 1, 1, 9 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 12 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 28 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 1, 1, 13 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 12 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 28 || qR.val == 30
  | 1, 1, 15 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 12 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 28 || qR.val == 30
  | 2, 0, 3 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 5 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 2, 0, 6 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 2, 0, 7 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 2, 0, 11 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 5 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 2, 0, 14 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 2, 0, 15 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 2, 1, 3 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 2, 1, 6 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 2, 1, 11 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 2, 1, 14 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 2, 1, 15 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 3, 0, 3 => qR.val == 1 || qR.val == 3 || qR.val == 5 || qR.val == 7 || qR.val == 9 || qR.val == 11 || qR.val == 17 || qR.val == 19 || qR.val == 21 || qR.val == 23 || qR.val == 27
  | 3, 0, 6 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 27 || qR.val == 29
  | 3, 0, 7 => qR.val == 1 || qR.val == 3 || qR.val == 5 || qR.val == 7 || qR.val == 9 || qR.val == 11 || qR.val == 15 || qR.val == 17 || qR.val == 19 || qR.val == 21 || qR.val == 23 || qR.val == 27 || qR.val == 31
  | 3, 0, 11 => qR.val == 1 || qR.val == 3 || qR.val == 5 || qR.val == 7 || qR.val == 9 || qR.val == 11 || qR.val == 17 || qR.val == 19 || qR.val == 21 || qR.val == 23 || qR.val == 27
  | 3, 0, 12 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 5 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 3, 0, 14 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 3, 0, 15 => qR.val == 1 || qR.val == 3 || qR.val == 5 || qR.val == 7 || qR.val == 9 || qR.val == 11 || qR.val == 15 || qR.val == 17 || qR.val == 19 || qR.val == 21 || qR.val == 23 || qR.val == 27 || qR.val == 31
  | 3, 1, 1 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23
  | 3, 1, 3 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23 || qR.val == 31
  | 3, 1, 6 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 6 || qR.val == 8 || qR.val == 10 || qR.val == 14 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 22 || qR.val == 26 || qR.val == 30
  | 3, 1, 7 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23 || qR.val == 31
  | 3, 1, 9 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23
  | 3, 1, 11 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23 || qR.val == 31
  | 3, 1, 12 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 3, 1, 13 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23
  | 3, 1, 14 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 3, 1, 15 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23 || qR.val == 31
  | 4, 0, 0 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 26 || qR.val == 29
  | 4, 0, 1 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23
  | 4, 0, 3 => qR.val == 0 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 7 || qR.val == 8 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 23 || qR.val == 26 || qR.val == 29 || qR.val == 31
  | 4, 0, 6 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 4, 0, 7 => qR.val == 0 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 7 || qR.val == 8 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 23 || qR.val == 26 || qR.val == 29 || qR.val == 31
  | 4, 0, 8 => qR.val == 0 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 18 || qR.val == 20 || qR.val == 26 || qR.val == 29
  | 4, 0, 9 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23
  | 4, 0, 11 => qR.val == 0 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 7 || qR.val == 8 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 23 || qR.val == 26 || qR.val == 29 || qR.val == 31
  | 4, 0, 12 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 4, 0, 13 => qR.val == 3 || qR.val == 7 || qR.val == 11 || qR.val == 15 || qR.val == 19 || qR.val == 23
  | 4, 0, 14 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 31
  | 4, 0, 15 => qR.val == 0 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 7 || qR.val == 8 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 15 || qR.val == 16 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 23 || qR.val == 26 || qR.val == 29 || qR.val == 31
  | 4, 1, 0 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 1 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 3 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 6 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 7 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 8 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 9 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 11 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 12 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 13 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 14 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 4, 1, 15 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 4 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 13 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 20 || qR.val == 21 || qR.val == 26 || qR.val == 29
  | 5, 0, 3 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 5, 0, 11 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | 5, 0, 15 => qR.val == 0 || qR.val == 1 || qR.val == 2 || qR.val == 3 || qR.val == 4 || qR.val == 5 || qR.val == 6 || qR.val == 7 || qR.val == 8 || qR.val == 9 || qR.val == 10 || qR.val == 11 || qR.val == 13 || qR.val == 14 || qR.val == 15 || qR.val == 16 || qR.val == 17 || qR.val == 18 || qR.val == 19 || qR.val == 20 || qR.val == 21 || qR.val == 22 || qR.val == 23 || qR.val == 26 || qR.val == 27 || qR.val == 29 || qR.val == 30 || qR.val == 31
  | _, _, _ => false

def ValidQH (q : Fin 6) (h : Fin 2) (l r : List (Fin 2)) : Prop :=
  ∃ (qL : Fin 16) (qR : Fin 32),
    runL l = some qL ∧ runR r = some qR ∧ validQH q h qL qR = true

def ValidSeg (s : SegState) : Prop :=
  ValidQH (modeQ s.1) (modeH s.1) (expand (restoreL s.2.1 s.2.2.1)) (expand s.2.2.2)

private abbrev patL : List (Fin 2) := [0, 0, 1, 0]
private abbrev patR : List (Fin 2) := [0, 0, 0, 1, 1]

private def top4Match (q : Fin 16) (b0 b1 b2 b3 : Fin 2) : Bool :=
  (b0.val == q.val % 2) &&
  (b1.val == (q.val / 2) % 2) &&
  (b2.val == (q.val / 4) % 2) &&
  (b3.val == (q.val / 8) % 2)

private def top5Match (q : Fin 32) (b0 b1 b2 b3 b4 : Fin 2) : Bool :=
  (b0.val == q.val % 2) &&
  (b1.val == (q.val / 2) % 2) &&
  (b2.val == (q.val / 4) % 2) &&
  (b3.val == (q.val / 8) % 2) &&
  (b4.val == (q.val / 16) % 2)

private theorem top4_shift : ∀ (b : Fin 2) (q0 : Fin 16) (b0 b1 b2 b3 : Fin 2),
    top4Match q0 b0 b1 b2 b3 = true →
    top4Match (nextQ4 b q0) b b0 b1 b2 = true := by
  decide

private theorem top4_diff_patL : ∀ (q : Fin 16) (b0 b1 b2 b3 : Fin 2),
    okL q = true → top4Match q b0 b1 b2 b3 = true →
    b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 1 ∨ b3 ≠ 0 := by
  decide

private theorem top5_shift : ∀ (b : Fin 2) (q0 : Fin 32) (b0 b1 b2 b3 b4 : Fin 2),
    top5Match q0 b0 b1 b2 b3 b4 = true →
    top5Match (nextQ5 b q0) b b0 b1 b2 b3 = true := by
  decide

private theorem top5_diff_patR : ∀ (q : Fin 32) (b0 b1 b2 b3 b4 : Fin 2),
    okR q = true → top5Match q b0 b1 b2 b3 b4 = true →
    b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0 ∨ b3 ≠ 1 ∨ b4 ≠ 1 := by
  decide

private theorem noFactor_patL_default : NoFactor patL default :=
  noFactor_default patL 2 (by decide) (by decide)

private theorem noFactor_patR_default : NoFactor patR default :=
  noFactor_default patR 3 (by decide) (by decide)

private theorem runL_ok : ∀ (l : List (Fin 2)) {q : Fin 16}, runL l = some q → okL q = true
  | [], _, h => by
      simp only [runL, Option.some.injEq] at h
      subst h; rfl
  | b :: xs, q, h => by
      simp only [runL] at h
      rcases hxs : runL xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some, stepL] at h
        by_cases hok : okL (nextQ4 b q0) = true
        · rw [if_pos hok, Option.some.injEq] at h
          subst h; exact hok
        · rw [if_neg hok] at h
          nomatch h

private theorem runR_ok : ∀ (r : List (Fin 2)) {q : Fin 32}, runR r = some q → okR q = true
  | [], _, h => by
      simp only [runR, Option.some.injEq] at h
      subst h; rfl
  | b :: xs, q, h => by
      simp only [runR] at h
      rcases hxs : runR xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some, stepR] at h
        by_cases hok : okR (nextQ5 b q0) = true
        · rw [if_pos hok, Option.some.injEq] at h
          subst h; exact hok
        · rw [if_neg hok] at h
          nomatch h

private theorem runL_spec : ∀ (l : List (Fin 2)) {q : Fin 16},
    runL l = some q →
    let t := ListBlank.append l default
    NoFactor patL t ∧ top4Match q (t.nth 0) (t.nth 1) (t.nth 2) (t.nth 3) = true
  | [], q, h => by
      simp only [runL, Option.some.injEq] at h
      subst h
      refine ⟨noFactor_patL_default, ?_⟩
      dsimp only [ListBlank.append]
      rw [nth_default, nth_default, nth_default, nth_default]
      rfl
  | b :: xs, q, h => by
      simp only [runL] at h
      rcases hxs : runL xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some, stepL] at h
        by_cases hok : okL (nextQ4 b q0) = true
        · rw [if_pos hok, Option.some.injEq] at h
          subst h
          obtain ⟨hnf, htop0⟩ := runL_spec xs hxs
          let tx := ListBlank.append xs default
          let t' := b >> tx
          have htop' : top4Match (nextQ4 b q0) (t'.nth 0) (t'.nth 1) (t'.nth 2) (t'.nth 3) = true := by
            simp only [t', nth_cons_zero, nth_cons_one, nth_cons_two, nth_cons_three]
            exact top4_shift b q0 (tx.nth 0) (tx.nth 1) (tx.nth 2) (tx.nth 3) htop0
          have hdiff := top4_diff_patL (nextQ4 b q0) (t'.nth 0) (t'.nth 1) (t'.nth 2) (t'.nth 3) hok htop'
          have hnf' : NoFactor patL t' := by
            rcases hdiff with d0 | d1 | d2 | d3
            · exact noFactor_cons_of_nth_ne patL b tx hnf 0 (by decide) d0
            · exact noFactor_cons_of_nth_ne patL b tx hnf 1 (by decide) d1
            · exact noFactor_cons_of_nth_ne patL b tx hnf 2 (by decide) d2
            · exact noFactor_cons_of_nth_ne patL b tx hnf 3 (by decide) d3
          exact ⟨hnf', htop'⟩
        · rw [if_neg hok] at h
          nomatch h

private theorem runR_spec : ∀ (r : List (Fin 2)) {q : Fin 32},
    runR r = some q →
    let t := ListBlank.append r default
    NoFactor patR t ∧ top5Match q (t.nth 0) (t.nth 1) (t.nth 2) (t.nth 3) (t.nth 4) = true
  | [], q, h => by
      simp only [runR, Option.some.injEq] at h
      subst h
      refine ⟨noFactor_patR_default, ?_⟩
      dsimp only [ListBlank.append]
      rw [nth_default, nth_default, nth_default, nth_default, nth_default]
      rfl
  | b :: xs, q, h => by
      simp only [runR] at h
      rcases hxs : runR xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some, stepR] at h
        by_cases hok : okR (nextQ5 b q0) = true
        · rw [if_pos hok, Option.some.injEq] at h
          subst h
          obtain ⟨hnf, htop0⟩ := runR_spec xs hxs
          let tx := ListBlank.append xs default
          let t' := b >> tx
          have htop' : top5Match (nextQ5 b q0) (t'.nth 0) (t'.nth 1) (t'.nth 2) (t'.nth 3) (t'.nth 4) = true := by
            simp only [t', nth_cons_zero, nth_cons_one, nth_cons_two, nth_cons_three, nth_cons_four]
            exact top5_shift b q0 (tx.nth 0) (tx.nth 1) (tx.nth 2) (tx.nth 3) (tx.nth 4) htop0
          have hdiff := top5_diff_patR (nextQ5 b q0) (t'.nth 0) (t'.nth 1) (t'.nth 2) (t'.nth 3) (t'.nth 4) hok htop'
          have hnf' : NoFactor patR t' := by
            rcases hdiff with d0 | d1 | d2 | d3 | d4
            · exact noFactor_cons_of_nth_ne patR b tx hnf 0 (by decide) d0
            · exact noFactor_cons_of_nth_ne patR b tx hnf 1 (by decide) d1
            · exact noFactor_cons_of_nth_ne patR b tx hnf 2 (by decide) d2
            · exact noFactor_cons_of_nth_ne patR b tx hnf 3 (by decide) d3
            · exact noFactor_cons_of_nth_ne patR b tx hnf 4 (by decide) d4
          exact ⟨hnf', htop'⟩
        · rw [if_neg hok] at h
          nomatch h

-- ============================================================================
-- 2. Segment Bridges & Bilateral Nowhere-Density
-- ============================================================================

private theorem pow_append_eq_repWord (w : List (Fin 2)) :
    ∀ (m : ℕ) (rest : List (Fin 2)), (w ^ m) ++ rest = repWord w m rest
  | 0, _ => rfl
  | m + 1, rest => by
      rw [Counter.pow_succ_list, List.append_assoc, pow_append_eq_repWord w m rest]
      rfl

private theorem evalSegRegion_wordRun_eq :
    ∀ xs : List Tok, evalSegRegion (.wordRun (xs.map tokRunPair)) = expand xs
  | [] => by simp [evalSegRegion, expand]
  | (k, c) :: xs => by
      simp only [List.map_cons, tokRunPair, evalSegRegion, expand]
      rw [evalSegRegion_wordRun_eq xs, pow_append_eq_repWord]

private theorem repWord_one_eq_pow :
    ∀ b : ℕ, repWord [1] b [] = ([1] : List (Fin 2)) ^ b
  | 0 => rfl
  | b + 1 => by
      simp only [repWord, Counter.pow_succ_list, repWord_one_eq_pow b]

private theorem expand_append_o :
    ∀ (xs : List Tok) (c : ℕ), expand (xs ++ [(.o, c)]) = expand xs ++ ([1] : List (Fin 2)) ^ (c + 1)
  | [], c => by
      simp only [List.nil_append, expand, tokWord, List.nil_append]
      exact repWord_one_eq_pow (c + 1)
  | (k, m) :: xs, c => by
      have h_app : ∀ (w : List (Fin 2)) (n : ℕ) (u v : List (Fin 2)),
          repWord w n (u ++ v) = repWord w n u ++ v := by
        intro w n u v
        induction n with
        | zero => rfl
        | succ n ih => simp only [repWord, ih, List.append_assoc]
      simp only [List.cons_append, expand, expand_append_o xs c, h_app]

theorem evalSegmentedHalf_segsL (s : SegState) :
    evalSegmentedHalf (segsL s) = encSegL s := by
  rcases s with ⟨_, b, initL, _⟩
  simp only [segsL, evalSegmentedHalf, evalSegRegion, evalSegRegion_wordRun_eq, encSegL, restoreL]
  cases b with
  | zero =>
      change expand initL +> ([] +> default) = expand initL +> default
      rfl
  | succ b' =>
      rw [expand_append_o initL b', append_assoc_blank]

theorem evalSegmentedHalf_segsR (s : SegState) :
    evalSegmentedHalf (segsR s) = encSegR s := by
  rcases s with ⟨_, _, _, R⟩
  simp only [segsR, evalSegmentedHalf, evalSegRegion_wordRun_eq, encSegR]

theorem expand_restoreL_splitBotOnes :
    ∀ L : List Tok, expand (restoreL (splitBotOnes L).1 (splitBotOnes L).2) = expand L
  | [] => rfl
  | [(.z, _)] => rfl
  | [(.o, _)] => rfl
  | x :: y :: xs => by
      have ih := expand_restoreL_splitBotOnes (y :: xs)
      simp only [splitBotOnes]
      cases hb : (splitBotOnes (y :: xs)).1 with
      | zero =>
          rw [hb] at ih
          simp only [restoreL] at ih ⊢
          simp only [expand, ih]
      | succ b' =>
          rw [hb] at ih
          simp only [restoreL, List.cons_append] at ih ⊢
          simp only [expand, ih]

theorem segsL_nowhere_dense : IsNowhereDenseHalf ValidSeg segsL := by
  refine isNowhereDenseHalf_of_family evalSegmentedHalf_segsL
    (isNowhereDenseFamily_of_noFactor ValidSeg encSegL patL ?_)
  rintro ⟨_, b, initL, _⟩ ⟨qL, _, hL, _, _⟩
  exact (runL_spec (expand (restoreL b initL)) hL).1

theorem segsR_nowhere_dense : IsNowhereDenseHalf ValidSeg segsR := by
  refine isNowhereDenseHalf_of_family evalSegmentedHalf_segsR
    (isNowhereDenseFamily_of_noFactor ValidSeg encSegR patR ?_)
  rintro ⟨_, _, _, R⟩ ⟨_, qR, _, hR, _⟩
  exact (runR_spec (expand R) hR).1

-- ============================================================================
-- 3. Token Packing, Inductive `sweepD0Go` (`List Tok`), & Step Soundness
-- ============================================================================

def pushMerge (k : TokKind) (c : ℕ) : List Tok → List Tok
  | [] => [(k, c)]
  | (k0, c0) :: xs =>
      if k = k0 then (k0, c + 1 + c0) :: xs
      else (k, c) :: (k0, c0) :: xs

def toToks : List (Fin 2) → List Tok
  | [] => []
  | b :: xs => pushMerge (if b = 1 then .o else .z) 0 (toToks xs)

def sweepD0Go : List Tok → ℕ → List Tok → ℕ × List Tok × List Tok
  | [], acc, R => (acc, [], R)
  | (.z, c) :: Lt, acc, R =>
      sweepD0Go Lt (acc + (c + 1)) (pushMerge .o c R)
  | (.o, c) :: Lt, acc, R => (acc, (.o, c) :: Lt, R)

private theorem repWord_add (w : List (Fin 2)) : ∀ (a b : ℕ) (rest : List (Fin 2)),
    repWord w (a + b) rest = repWord w a (repWord w b rest)
  | 0, _, _ => by simp [repWord]
  | a + 1, b, rest => by
      simp only [Nat.succ_add, repWord, repWord_add w a b rest]

private theorem repWord_snoc (w : List (Fin 2)) (k : ℕ) (rest : List (Fin 2)) :
    repWord w k (w ++ rest) = repWord w (k + 1) rest := by
  simpa [repWord] using (repWord_add w k 1 rest).symm

@[simp]
private theorem expand_pushMerge (k : TokKind) (c : ℕ) (xs : List Tok) :
    expand (pushMerge k c xs) = repWord (tokWord k) (c + 1) (expand xs) := by
  rcases xs with _ | ⟨⟨k0, c0⟩, xs'⟩
  · rfl
  · simp only [pushMerge]
    split_ifs with h
    · subst h
      simp only [expand]
      rw [show c + 1 + c0 + 1 = (c + 1) + (c0 + 1) by omega, repWord_add]
    · rfl

@[simp]
private theorem expand_toToks : ∀ l : List (Fin 2), expand (toToks l) = l
  | [] => rfl
  | b :: xs => by
      have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl <;>
        simp [toToks, expand_pushMerge, tokWord, repWord, expand_toToks xs]

private theorem evalCfg_mkSegState (m : SegMode) (L R : List Tok) :
    evalCfg (mkSegState m L R) = mkCfg (modeQ m) (modeH m) (expand L) (expand R) := by
  cases m <;>
    simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, mkSegState,
      encSegL, encSegR, expand_restoreL_splitBotOnes, applyView, mkCfg, modeQ, modeH]

private theorem evalCfg_eq_mkCfg (m : SegMode) (b : ℕ) (initL R : List Tok) :
    evalCfg (m, b, initL, R) = mkCfg (modeQ m) (modeH m) (expand (restoreL b initL)) (expand R) := by
  cases m <;>
    simp [evalCfg, evalSegCfg, evalSegModeSpec, modeSpec, modeOf, encSegL, encSegR,
      applyView, mkCfg, modeQ, modeH]

private theorem append_eq_cons_pop (xs : List (Fin 2)) :
    ListBlank.append xs default =
      ListBlank.cons (pop xs).1 (ListBlank.append (pop xs).2 default) := by
  cases xs with
  | nil => exact ListBlank.cons_zero_default.symm
  | cons _ _ => rfl

private theorem step_mkCfg_right {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (pop r).1 (b :: l) (pop r).2) := by
  unfold mkCfg
  rw [append_eq_cons_pop r]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_left {q q' : Fin 6} {h b : Fin 2}
    (hM : target_tm q h = some (some q', Stmt.write b Dir.left)) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = some (mkCfg q' (pop l).1 (pop l).2 (b :: r)) := by
  unfold mkCfg
  rw [append_eq_cons_pop l]
  simp [step, hM, Tape.write, Tape.move]

private theorem step_mkCfg_none {q : Fin 6} {h : Fin 2}
    (hM : target_tm q h = none) (l r : List (Fin 2)) :
    step target_tm (mkCfg q h l r) = none := by
  simp [mkCfg, step, hM]

private theorem reachesIn_trans_eq {n m k : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h₁ : ReachesIn target_tm n c₁ c₂) (h₂ : ReachesIn target_tm m c₂ c₃)
    (hk : n + m = k) : ReachesIn target_tm k c₁ c₃ :=
  hk ▸ ReachesIn.trans h₁ h₂

private theorem reach_D0_zero_one (l r : List (Fin 2)) :
    ReachesIn target_tm 1 (mkCfg 3 0 (0 :: l) r) (mkCfg 3 0 l (1 :: r)) :=
  ReachesIn.step_left (step_mkCfg_left rfl (0 :: l) r) (ReachesIn.zero target_tm _)

private theorem reach_D0_zero_rep : ∀ (n : ℕ) (l r : List (Fin 2)),
    ReachesIn target_tm n
      (mkCfg 3 0 (repWord [0] n l) r)
      (mkCfg 3 0 l (repWord [1] n r))
  | 0, _, _ => ReachesIn.zero target_tm _
  | n + 1, l, r => by
      simp only [repWord, List.cons_append, List.nil_append]
      have h1 := reach_D0_zero_one (repWord [0] n l) r
      have hih := reach_D0_zero_rep n l (1 :: r)
      have hsn : repWord [1] n (1 :: r) = 1 :: repWord [1] n r := by
        simpa [repWord] using repWord_snoc [1] n r
      rw [hsn] at hih
      exact reachesIn_trans_eq h1 hih (by omega)

private theorem reach_sweepD0Go (L : List Tok) :
    ∀ (acc : ℕ) (R : List Tok) (c0 : Cfg (Fin 2) (Fin 6)),
      ReachesIn target_tm acc c0 (mkCfg 3 0 (expand L) (expand R)) →
      acc ≤ (sweepD0Go L acc R).1 ∧
        ReachesIn target_tm (sweepD0Go L acc R).1 c0
          (mkCfg 3 0 (expand (sweepD0Go L acc R).2.1) (expand (sweepD0Go L acc R).2.2)) := by
  induction L with
  | nil =>
      intro acc _ _ hacc
      exact ⟨Nat.le_refl acc, hacc⟩
  | cons tc Lt ih =>
      intro acc R c0 hacc
      rcases tc with ⟨k, c⟩
      cases k with
      | o => exact ⟨Nat.le_refl acc, hacc⟩
      | z =>
          simp only [sweepD0Go]
          have hs := reach_D0_zero_rep (c + 1) (expand Lt) (expand R)
          have h1 : ReachesIn target_tm (acc + (c + 1)) c0
              (mkCfg 3 0 (expand Lt) (expand (pushMerge .o c R))) := by
            simpa [expand, tokWord, expand_pushMerge] using reachesIn_trans_eq hacc hs rfl
          obtain ⟨hle, hr⟩ := ih (acc + (c + 1)) (pushMerge .o c R) c0 h1
          exact ⟨by omega, hr⟩

-- ============================================================================
-- 4. DFA Pop / Push Lemmas & 8-Mode Closure
-- ============================================================================

private theorem runL_pop (l : List (Fin 2)) {q : Fin 16} (h : runL l = some q) :
    ∃ q0 : Fin 16, runL (pop l).2 = some q0 ∧ okL q0 = true ∧ stepL (pop l).1 q0 = some q := by
  cases l with
  | nil =>
      simp only [runL, Option.some.injEq] at h
      subst h
      exact ⟨0, rfl, rfl, rfl⟩
  | cons b xs =>
      simp only [runL, pop] at h ⊢
      rcases hxs : runL xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some] at h
        exact ⟨q0, rfl, runL_ok xs hxs, h⟩

private theorem runR_pop (r : List (Fin 2)) {q : Fin 32} (h : runR r = some q) :
    ∃ q0 : Fin 32, runR (pop r).2 = some q0 ∧ okR q0 = true ∧ stepR (pop r).1 q0 = some q := by
  cases r with
  | nil =>
      simp only [runR, Option.some.injEq] at h
      subst h
      exact ⟨0, rfl, rfl, rfl⟩
  | cons b xs =>
      simp only [runR, pop] at h ⊢
      rcases hxs : runR xs with _ | q0
      · simp [hxs] at h
      · simp only [hxs, Option.bind_some] at h
        exact ⟨q0, rfl, runR_ok xs hxs, h⟩

private theorem dfa_step_0_0 : ∀ (qL : Fin 16) (qR0 : Fin 32) (nh : Fin 2),
    okL qL = true → okR qR0 = true →
    (match stepR nh qR0 with
     | some qR =>
       if validQH 0 0 qL qR then
         match stepL 1 qL with
         | some nqL => validQH 1 nh nqL qR0
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_0_1 : ∀ (qL0 : Fin 16) (qR : Fin 32) (nh : Fin 2),
    okL qL0 = true → okR qR = true →
    (match stepL nh qL0 with
     | some qL =>
       if validQH 0 1 qL qR then
         match stepR 1 qR with
         | some nqR => validQH 4 nh qL0 nqR
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_1_0 : ∀ (qL : Fin 16) (qR0 : Fin 32) (nh : Fin 2),
    okL qL = true → okR qR0 = true →
    (match stepR nh qR0 with
     | some qR =>
       if validQH 1 0 qL qR then
         match stepL 1 qL with
         | some nqL => validQH 2 nh nqL qR0
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_1_1_0 : ∀ (qL : Fin 16) (qR0 : Fin 32),
    okL qL = true → okR qR0 = true →
    (match stepR 0 qR0 with
     | some qR =>
       if validQH 1 1 qL qR then
         match stepL 1 qL with
         | some nqL => validQH 5 0 nqL qR0
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_2_0 : ∀ (qL : Fin 16) (qR0 : Fin 32) (nh : Fin 2),
    okL qL = true → okR qR0 = true →
    (match stepR nh qR0 with
     | some qR =>
       if validQH 2 0 qL qR then
         match stepL 0 qL with
         | some nqL => validQH 3 nh nqL qR0
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_2_1 : ∀ (qL0 : Fin 16) (qR : Fin 32) (nh : Fin 2),
    okL qL0 = true → okR qR = true →
    (match stepL nh qL0 with
     | some qL =>
       if validQH 2 1 qL qR then
         match stepR 0 qR with
         | some nqR => validQH 1 nh qL0 nqR
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_3_0 : ∀ (qL0 : Fin 16) (qR : Fin 32) (nh : Fin 2),
    okL qL0 = true → okR qR = true →
    (match stepL nh qL0 with
     | some qL =>
       if validQH 3 0 qL qR then
         match stepR 1 qR with
         | some nqR => validQH 3 nh qL0 nqR
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_3_1 : ∀ (qL : Fin 16) (qR0 : Fin 32) (nh : Fin 2),
    okL qL = true → okR qR0 = true →
    (match stepR nh qR0 with
     | some qR =>
       if validQH 3 1 qL qR then
         match stepL 0 qL with
         | some nqL => validQH 0 nh nqL qR0
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_4_0 : ∀ (qL0 : Fin 16) (qR : Fin 32) (nh : Fin 2),
    okL qL0 = true → okR qR = true →
    (match stepL nh qL0 with
     | some qL =>
       if validQH 4 0 qL qR then
         match stepR 0 qR with
         | some nqR => validQH 0 nh qL0 nqR
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_4_1 : ∀ (qL0 : Fin 16) (qR : Fin 32) (nh : Fin 2),
    okL qL0 = true → okR qR = true →
    (match stepL nh qL0 with
     | some qL =>
       if validQH 4 1 qL qR then
         match stepR 0 qR with
         | some nqR => validQH 4 nh qL0 nqR
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem dfa_step_5_0 : ∀ (qL : Fin 16) (qR0 : Fin 32) (nh : Fin 2),
    okL qL = true → okR qR0 = true →
    (match stepR nh qR0 with
     | some qR =>
       if validQH 5 0 qL qR then
         match stepL 0 qL with
         | some nqL => validQH 2 nh nqL qR0
         | none => false
       else true
     | none => true) = true := by
  decide

private theorem valid_step_right {q nq : Fin 6} {h w : Fin 2} {l r : List (Fin 2)}
    (hd : ∀ (qL : Fin 16) (qR0 : Fin 32) (nh : Fin 2),
      okL qL = true → okR qR0 = true →
      (match stepR nh qR0 with
       | some qR =>
         if validQH q h qL qR then
           match stepL w qL with
           | some nqL => validQH nq nh nqL qR0
           | none => false
         else true
       | none => true) = true)
    (hv : ValidQH q h l r) :
    ValidQH nq (pop r).1 (w :: l) (pop r).2 := by
  obtain ⟨qL, qR, hL, hR, hval⟩ := hv
  obtain ⟨qR0, hR0, hokR0, hstR⟩ := runR_pop r hR
  have hcheck := hd qL qR0 (pop r).1 (runL_ok l hL) hokR0
  simp only [hstR, hval, ↓reduceIte] at hcheck
  rcases hstL : stepL w qL with _ | nqL
  · rw [hstL] at hcheck; nomatch hcheck
  · rw [hstL] at hcheck
    exact ⟨nqL, qR0, by simp [runL, hL, hstL], hR0, hcheck⟩

private theorem valid_step_left {q nq : Fin 6} {h w : Fin 2} {l r : List (Fin 2)}
    (hd : ∀ (qL0 : Fin 16) (qR : Fin 32) (nh : Fin 2),
      okL qL0 = true → okR qR = true →
      (match stepL nh qL0 with
       | some qL =>
         if validQH q h qL qR then
           match stepR w qR with
           | some nqR => validQH nq nh qL0 nqR
           | none => false
         else true
       | none => true) = true)
    (hv : ValidQH q h l r) :
    ValidQH nq (pop l).1 (pop l).2 (w :: r) := by
  obtain ⟨qL, qR, hL, hR, hval⟩ := hv
  obtain ⟨qL0, hL0, hokL0, hstL⟩ := runL_pop l hL
  have hcheck := hd qL0 qR (pop l).1 hokL0 (runR_ok r hR)
  simp only [hstL, hval, ↓reduceIte] at hcheck
  rcases hstR : stepR w qR with _ | nqR
  · rw [hstR] at hcheck; nomatch hcheck
  · rw [hstR] at hcheck
    exact ⟨qL0, nqR, hL0, by simp [runR, hR, hstR], hcheck⟩

private theorem valid_D0_zero_rep : ∀ (n : ℕ) {l r : List (Fin 2)},
    ValidQH 3 0 (repWord [0] n l) r →
    ValidQH 3 0 l (repWord [1] n r)
  | 0, _, _, hv => hv
  | n + 1, l, r, hv => by
      simp only [repWord, List.cons_append, List.nil_append] at hv
      have hv1 := valid_step_left dfa_step_3_0 hv
      simp only [pop] at hv1
      have hih := valid_D0_zero_rep n hv1
      have hsn : repWord [1] n (1 :: r) = 1 :: repWord [1] n r := by
        simpa [repWord] using repWord_snoc [1] n r
      rwa [hsn] at hih

private theorem sweepD0Go_valid (L : List Tok) :
    ∀ (acc : ℕ) (R : List Tok),
      ValidQH 3 0 (expand L) (expand R) →
      ValidQH 3 0 (expand (sweepD0Go L acc R).2.1) (expand (sweepD0Go L acc R).2.2) := by
  induction L with
  | nil =>
      intro _ _ hv
      exact hv
  | cons tc Lt ih =>
      intro acc R hv
      rcases tc with ⟨k, c⟩
      cases k with
      | o => exact hv
      | z =>
          simp only [sweepD0Go]
          have hv' : ValidQH 3 0 (expand Lt) (expand (pushMerge .o c R)) := by
            rw [expand_pushMerge]
            exact valid_D0_zero_rep (c + 1) hv
          exact ih (acc + (c + 1)) (pushMerge .o c R) hv'

private theorem pack_valid {nm0 nm1 : SegMode} {q : Fin 6} {h : Fin 2} {l r : List (Fin 2)}
    (hq0 : modeQ nm0 = q) (hh0 : modeH nm0 = 0)
    (hq1 : modeQ nm1 = q) (hh1 : modeH nm1 = 1)
    (hv : ValidQH q h l r) :
    ∃ s', ValidSeg s' ∧ mkCfg q h l r = evalCfg s' := by
  let nm := if h = 0 then nm0 else nm1
  let s' := mkSegState nm (toToks l) (toToks r)
  have hqm : modeQ nm = q := by
    by_cases hh : h = 0
    · simp [nm, hh, hq0]
    · simp [nm, hh, hq1]
  have hhm : modeH nm = h := by
    by_cases hh : h = 0
    · simp [nm, hh, hh0]
    · have hh1' : h = 1 := by omega
      simp [nm, hh1', hh1]
  refine ⟨s', ?_, ?_⟩
  · simp only [ValidSeg, s', mkSegState, expand_restoreL_splitBotOnes, expand_toToks, hqm, hhm]
    exact hv
  · simp [s', evalCfg_mkSegState, expand_toToks, hqm, hhm]

private theorem close_C (nh : Fin 2) (l r : List (Fin 2)) (hv : ValidQH 2 nh l r) :
    ∃ cfg', (ReachesIn target_tm 1 (mkCfg 2 nh l r) cfg') ∧
      (∃ s', ValidSeg s' ∧ cfg' = evalCfg s') := by
  by_cases h0 : nh = 0
  · subst h0
    have hv' := valid_step_right dfa_step_2_0 hv
    obtain ⟨s', hs', heq⟩ := pack_valid (nm0 := .mD0) (nm1 := .mD1) rfl rfl rfl rfl hv'
    exact ⟨mkCfg 3 (pop r).1 (0 :: l) (pop r).2,
      ReachesIn.step_left (step_mkCfg_right rfl l r) (ReachesIn.zero target_tm _),
      ⟨s', hs', heq⟩⟩
  · have h1 : nh = 1 := by omega
    subst h1
    have hv' := valid_step_left dfa_step_2_1 hv
    obtain ⟨s', hs', heq⟩ := pack_valid (nm0 := .mB0) (nm1 := .mB1) rfl rfl rfl rfl hv'
    exact ⟨mkCfg 1 (pop l).1 (pop l).2 (0 :: r),
      ReachesIn.step_left (step_mkCfg_left rfl l r) (ReachesIn.zero target_tm _),
      ⟨s', hs', heq⟩⟩

def s₀ : SegState := (.mB0, 1, [], [])

theorem init_reaches_segmented_system : (init []) [target_tm]⊢⁺ evalCfg s₀ := by
  have h0 : (init [] : Cfg (Fin 2) (Fin 6)) = mkCfg 0 0 [] [] := rfl
  have h1 : evalCfg s₀ = mkCfg 1 0 [1] [] := rfl
  rw [h0, h1]
  exact ReachesIn.to_plus (n := 1) (by omega)
    (ReachesIn.step_left (step_mkCfg_right rfl [] []) (ReachesIn.zero target_tm _))

theorem segmented_step_sound (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) := by
  rcases s with ⟨m, b, initL, R0⟩
  rw [evalCfg_eq_mkCfg m b initL R0]
  dsimp only [ValidSeg] at hs
  set l := expand (restoreL b initL)
  set r := expand R0
  cases m with
  | mA0 =>
      dsimp only [modeQ, modeH] at hs ⊢
      have hv' := valid_step_right dfa_step_0_0 hs
      obtain ⟨s', hs', heq⟩ := pack_valid (nm0 := .mB0) (nm1 := .mB1) rfl rfl rfl rfl hv'
      exact ⟨_, ReachesIn.to_plus (n := 1) (by omega)
        (ReachesIn.step_left (step_mkCfg_right rfl l r) (ReachesIn.zero target_tm _)),
        Or.inl ⟨s', hs', heq⟩⟩
  | mA1 =>
      dsimp only [modeQ, modeH] at hs ⊢
      have hv' := valid_step_left dfa_step_0_1 hs
      obtain ⟨s', hs', heq⟩ := pack_valid (nm0 := .mE0) (nm1 := .mE1) rfl rfl rfl rfl hv'
      exact ⟨_, ReachesIn.to_plus (n := 1) (by omega)
        (ReachesIn.step_left (step_mkCfg_left rfl l r) (ReachesIn.zero target_tm _)),
        Or.inl ⟨s', hs', heq⟩⟩
  | mB0 =>
      dsimp only [modeQ, modeH] at hs ⊢
      have hv1 := valid_step_right dfa_step_1_0 hs
      have hs1 : ReachesIn target_tm 1 (mkCfg 1 0 l r) (mkCfg 2 (pop r).1 (1 :: l) (pop r).2) :=
        ReachesIn.step_left (step_mkCfg_right rfl l r) (ReachesIn.zero target_tm _)
      obtain ⟨cfg', hs2, hex⟩ := close_C (pop r).1 (1 :: l) (pop r).2 hv1
      exact ⟨cfg', ReachesIn.to_plus (n := 2) (by omega) (ReachesIn.trans hs1 hs2), Or.inl hex⟩
  | mB1 =>
      dsimp only [modeQ, modeH] at hs ⊢
      by_cases hr0 : (pop r).1 = 0
      · obtain ⟨qL, qR, hL, hR, hval⟩ := hs
        obtain ⟨qR0, hR0, hokR0, hstR⟩ := runR_pop r hR
        rw [hr0] at hstR
        have hcheck := dfa_step_1_1_0 qL qR0 (runL_ok l hL) hokR0
        simp only [hstR, hval, ↓reduceIte] at hcheck
        rcases hstL : stepL 1 qL with _ | nqL
        · rw [hstL] at hcheck; nomatch hcheck
        · rw [hstL] at hcheck
          have hvF : ValidQH 5 0 (1 :: l) (pop r).2 :=
            ⟨nqL, qR0, by simp [runL, hL, hstL], hR0, hcheck⟩
          have hs1 : ReachesIn target_tm 1 (mkCfg 1 1 l r) (mkCfg 5 0 (1 :: l) (pop r).2) := by
            have hstep := step_mkCfg_right (q := 1) (q' := 5) (h := 1) (b := 1) rfl l r
            rw [hr0] at hstep
            exact ReachesIn.step_left hstep (ReachesIn.zero target_tm _)
          have hvC := valid_step_right dfa_step_5_0 hvF
          have hs2 : ReachesIn target_tm 1 (mkCfg 5 0 (1 :: l) (pop r).2)
              (mkCfg 2 (pop (pop r).2).1 (0 :: 1 :: l) (pop (pop r).2).2) :=
            ReachesIn.step_left (step_mkCfg_right rfl (1 :: l) (pop r).2) (ReachesIn.zero target_tm _)
          obtain ⟨cfg', hs3, hex⟩ := close_C (pop (pop r).2).1 (0 :: 1 :: l) (pop (pop r).2).2 hvC
          exact ⟨cfg', ReachesIn.to_plus (n := 3) (by omega)
            (ReachesIn.trans (ReachesIn.trans hs1 hs2) hs3), Or.inl hex⟩
      · have hr1 : (pop r).1 = 1 := by omega
        refine ⟨mkCfg 5 1 (1 :: l) (pop r).2, ?_, Or.inr (by rw [step_mkCfg_none rfl]; rfl)⟩
        have hstep := step_mkCfg_right (q := 1) (q' := 5) (h := 1) (b := 1) rfl l r
        rw [hr1] at hstep
        exact ReachesIn.to_plus (n := 1) (by omega)
          (ReachesIn.step_left hstep (ReachesIn.zero target_tm _))
  | mD0 =>
      dsimp only [modeQ, modeH] at hs ⊢
      set L0 := restoreL b initL
      obtain ⟨_, hsw⟩ := reach_sweepD0Go L0 0 R0 (mkCfg 3 0 (expand L0) (expand R0))
        (ReachesIn.zero target_tm _)
      have hv_sw := sweepD0Go_valid L0 0 R0 hs
      set cL := (sweepD0Go L0 0 R0).1
      set L := (sweepD0Go L0 0 R0).2.1
      set R := (sweepD0Go L0 0 R0).2.2
      have hv' := valid_step_left dfa_step_3_0 hv_sw
      obtain ⟨s', hs', heq⟩ := pack_valid (nm0 := .mD0) (nm1 := .mD1) rfl rfl rfl rfl hv'
      have h1 : ReachesIn target_tm 1 (mkCfg 3 0 (expand L) (expand R))
          (mkCfg 3 (pop (expand L)).1 (pop (expand L)).2 (1 :: expand R)) :=
        ReachesIn.step_left (step_mkCfg_left rfl (expand L) (expand R))
          (ReachesIn.zero target_tm _)
      exact ⟨_, ReachesIn.to_plus (n := cL + 1) (by omega) (ReachesIn.trans hsw h1),
        Or.inl ⟨s', hs', heq⟩⟩
  | mD1 =>
      dsimp only [modeQ, modeH] at hs ⊢
      have hv' := valid_step_right dfa_step_3_1 hs
      obtain ⟨s', hs', heq⟩ := pack_valid (nm0 := .mA0) (nm1 := .mA1) rfl rfl rfl rfl hv'
      exact ⟨_, ReachesIn.to_plus (n := 1) (by omega)
        (ReachesIn.step_left (step_mkCfg_right rfl l r) (ReachesIn.zero target_tm _)),
        Or.inl ⟨s', hs', heq⟩⟩
  | mE0 =>
      dsimp only [modeQ, modeH] at hs ⊢
      have hv' := valid_step_left dfa_step_4_0 hs
      obtain ⟨s', hs', heq⟩ := pack_valid (nm0 := .mA0) (nm1 := .mA1) rfl rfl rfl rfl hv'
      exact ⟨_, ReachesIn.to_plus (n := 1) (by omega)
        (ReachesIn.step_left (step_mkCfg_left rfl l r) (ReachesIn.zero target_tm _)),
        Or.inl ⟨s', hs', heq⟩⟩
  | mE1 =>
      dsimp only [modeQ, modeH] at hs ⊢
      have hv' := valid_step_left dfa_step_4_1 hs
      obtain ⟨s', hs', heq⟩ := pack_valid (nm0 := .mE0) (nm1 := .mE1) rfl rfl rfl rfl hv'
      exact ⟨_, ReachesIn.to_plus (n := 1) (by omega)
        (ReachesIn.step_left (step_mkCfg_left rfl l r) (ReachesIn.zero target_tm _)),
        Or.inl ⟨s', hs', heq⟩⟩

theorem segmented_system_closed (s : SegState) (hs : ValidSeg s) :
    ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧
      ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone) :=
  segmented_step_sound s hs

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem is_segmented_cryptid_tm : IsSegmentedCryptid target_tm := by
  exact WordRunStack.isSegmentedCryptid_of_modeSpec ValidSeg modeOf segsL segsR encSegL encSegR evalCfg
    [.mA0, .mA1, .mB0, .mB1, .mD0, .mD1, .mE0, .mE1]
    (by decide) (by decide) (fun m => by cases m <;> simp)
    modeSpec (fun m => by cases m <;> decide) (fun m => by cases m <;> decide)
    (fun s _ => evalSegmentedHalf_segsL s)
    (fun s _ => evalSegmentedHalf_segsR s)
    (fun _ _ => rfl)
    (fun _ _ => ⟨Nat.le_succ 2, Nat.le_add_left 1 2⟩)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsL_nowhere_dense)
    (Or.inl segsR_nowhere_dense)
    s₀
    ⟨1, 0, rfl, rfl, rfl⟩
    init_reaches_segmented_system
    segmented_system_closed

end BusyBeaver.M_1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RCHHH
