/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat

/-!
# Shared `E1-143` Core (`SolutionPart0`, base `797:#735 / 608:#557`, mirror-transported to `797:#587 / 608:#443` in `SolutionPart6`)

Locked `HasOneSidedWordStackReduction` specification (`TokL4 + TokR3`, `ndDfaStates = 47 ≤ 47`):
- 5 nullary modes (`mAR`, `mBL`, `mCL`, `mDL`, `mER`), eliminating TM state `5 = F`, zero cushions.
- Dense right alphabet (base `#735` left, mirrored right in `#587`) `TokR = {L0, L1, L01, L011}` (`tR = L011`),
  nowhere-dense left alphabet (base `#735` right, mirrored left in `#587`) `TokL = {R0, R1, R001}` (`tL = R001`).
- 46-state bottom-up (`foldr`) DFA on `R` with 53-leaf left-prefix trie (`48` `qSeeds`),
  universal `NoFactor [1, 1, 0, 1, 1, 0, 1, 0]`, exact `WordStackCountTag` on all `validR` stacks,
  plus shared `ListBlank` / encoding / push / `HalfUpdate` / `UnifiedJBLU` / raw step lemmas.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH

-- ============================================================================
-- Section 1: Machine Definition & Pure Isolated `guardSpec735` / `stepStack735`
-- ============================================================================

def tm735 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 1 => none

inductive StackMode where
  | mAR
  | mBL
  | mCL
  | mDL
  | mER
  deriving DecidableEq, Repr

inductive TokR where
  | L0
  | L1
  | L01
  | L011
  deriving DecidableEq, Repr

inductive TokL where
  | R0
  | R1
  | R001
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokR where
  word | .L0 => [0] | .L1 => [1] | .L01 => [0, 1] | .L011 => [0, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokL where
  word | .R0 => [0] | .R1 => [1] | .R001 => [0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAR => true | .mBL => false | .mCL => false | .mDL => false | .mER => true

def modePfxL (_ : StackMode) : List (Fin 2) := []
def modePfxR (_ : StackMode) : List (Fin 2) := []

def modeToState : StackMode → Fin 6
  | .mAR => 1 | .mBL => 2 | .mCL => 3 | .mDL => 0 | .mER => 4

-- ----- Isolated `guardSpec735` subtree (ZERO ref to `stepStack735`, `tm735`, `ListBlank`) -----

def headOkL : StackMode → List (TokR × WordStackCountTag) → Bool := fun _ _ => true
def headOkR : StackMode → List (TokL × WordStackCountTag) → Bool := fun _ _ => true

def winOkL :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.L0, _), (.L0, _), _ => false
  | (.L0, _), (.L1, _), _ => false
  | (.L1, _), (.L1, _), _ => false
  | (.L01, _), (.L01, _), _ => false
  | (.L01, _), (.L1, _), _ => false
  | (.L011, _), (.L011, _), _ => false
  | _, _, _ => true

def winOkR :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.R0, _), (.R0, _), _ => false
  | (.R0, (dv₁, _)), (.R1, _), _ => decide (dv₁.val = 0)
  | (.R1, _), (.R1, _), _ => false
  | (.R001, _), (.R001, _), _ => false
  | _, _, _ => true

def tailOkL : (TokR × WordStackCountTag) → Bool
  | (.L0, _) => false | _ => true

def tailOkR : (TokL × WordStackCountTag) → Bool
  | (.R0, _) => false | _ => true

def stepR0 : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 6 | 5 => 2 | 6 => 8 | 7 => 10 | 8 => 11 | 9 => 12
  | 10 => 13 | 11 => 15 | 12 => 17 | 13 => 19 | 14 => 21 | 15 => 23 | 16 => 25 | 17 => 27 | 18 => 29 | 19 => 30
  | 20 => 6 | 21 => 31 | 22 => 22 | 23 => 32 | 24 => 22 | 25 => 33 | 26 => 34 | 27 => 35 | 28 => 2 | 29 => 36
  | 30 => 23 | 31 => 22 | 32 => 22 | 33 => 37 | 34 => 39 | 35 => 23 | 36 => 22 | 37 => 22 | 38 => 12 | 39 => 22
  | 40 => 22 | 41 => 22 | 42 => 43 | 43 => 44 | 44 => 19 | 45 => 2
  | _ => 22

def stepR1 : ℕ → ℕ
  | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 7 | 5 => 5 | 6 => 9 | 7 => 7 | 8 => 1 | 9 => 7
  | 10 => 14 | 11 => 16 | 12 => 18 | 13 => 20 | 14 => 22 | 15 => 24 | 16 => 26 | 17 => 28 | 18 => 22 | 19 => 16
  | 20 => 7 | 21 => 22 | 22 => 22 | 23 => 22 | 24 => 22 | 25 => 22 | 26 => 22 | 27 => 16 | 28 => 3 | 29 => 22
  | 30 => 24 | 31 => 16 | 32 => 22 | 33 => 38 | 34 => 22 | 35 => 24 | 36 => 40 | 37 => 41 | 38 => 42 | 39 => 18
  | 40 => 22 | 41 => 22 | 42 => 42 | 43 => 14 | 44 => 45 | 45 => 3
  | _ => 22

def stepR001 (q : ℕ) : ℕ := stepR0 (stepR0 (stepR1 q))

def iterR0 : ℕ → ℕ → ℕ
  | 0, q => q | k + 1, q => iterR0 k (stepR0 q)

def iterR1 : ℕ → ℕ → ℕ
  | 0, q => q | k + 1, q => iterR1 k (stepR1 q)

def iterR001 : ℕ → ℕ → ℕ
  | 0, q => q | k + 1, q => iterR001 k (stepR001 q)

def leafBits (bs : List Bool) : ℕ :=
  (match bs with
  | false :: b1 => (match b1 with
    | false :: b2 => (match b2 with
      | false :: _ => 0
      | true :: b3 => (match b3 with
        | false :: b4 => (match b4 with | false :: _ => 1 | true :: b5 => (match b5 with | false :: b6 => (match b6 with | false :: _ => 2 | true :: b7 => (match b7 with | false :: _ => 3 | true :: _ => 4 | [] => 3) | [] => 2) | true :: _ => 5 | [] => 2) | [] => 1)
        | true :: b4 => (match b4 with | false :: _ => 6 | true :: _ => 7 | [] => 6)
        | [] => 1)
      | [] => 0)
    | true :: b2 => (match b2 with
      | false :: b3 => (match b3 with
        | false :: _ => 8
        | true :: b4 => (match b4 with | false :: b5 => (match b5 with | false :: _ => 9 | true :: b6 => (match b6 with | false :: _ => 10 | true :: _ => 11 | [] => 10) | [] => 9) | true :: b5 => (match b5 with | false :: b6 => (match b6 with | false :: _ => 12 | true :: b7 => (match b7 with | false :: b8 => (match b8 with | false :: _ => 13 | true :: b9 => (match b9 with | false :: _ => 14 | true :: _ => 15 | [] => 14) | [] => 13) | true :: _ => 16 | [] => 13) | [] => 12) | true :: _ => 17 | [] => 12) | [] => 9)
        | [] => 8)
      | true :: b3 => (match b3 with
        | false :: b4 => (match b4 with | false :: _ => 18 | true :: b5 => (match b5 with | false :: b6 => (match b6 with | false :: _ => 19 | true :: b7 => (match b7 with | false :: _ => 20 | true :: _ => 21 | [] => 20) | [] => 19) | true :: _ => 22 | [] => 19) | [] => 18)
        | true :: _ => 23
        | [] => 18)
      | [] => 8)
    | [] => 0)
  | true :: b1 => (match b1 with
    | false :: b2 => (match b2 with
      | false :: _ => 24
      | true :: b3 => (match b3 with
        | false :: b4 => (match b4 with | false :: _ => 25 | true :: b5 => (match b5 with | false :: b6 => (match b6 with | false :: _ => 26 | true :: b7 => (match b7 with | false :: _ => 27 | true :: _ => 28 | [] => 27) | [] => 26) | true :: b6 => (match b6 with | false :: b7 => (match b7 with | false :: _ => 29 | true :: b8 => (match b8 with | false :: _ => 30 | true :: _ => 31 | [] => 30) | [] => 29) | true :: _ => 32 | [] => 29) | [] => 26) | [] => 25)
        | true :: b4 => (match b4 with | false :: b5 => (match b5 with | false :: _ => 33 | true :: b6 => (match b6 with | false :: b7 => (match b7 with | false :: _ => 34 | true :: b8 => (match b8 with | false :: _ => 35 | true :: _ => 36 | [] => 35) | [] => 34) | true :: _ => 37 | [] => 34) | [] => 33) | true :: _ => 38 | [] => 33)
        | [] => 25)
      | [] => 24)
    | true :: b2 => (match b2 with
      | false :: b3 => (match b3 with
        | false :: _ => 39
        | true :: b4 => (match b4 with | false :: b5 => (match b5 with | false :: _ => 40 | true :: b6 => (match b6 with | false :: b7 => (match b7 with | false :: _ => 41 | true :: b8 => (match b8 with | false :: _ => 42 | true :: _ => 43 | [] => 42) | [] => 41) | true :: _ => 44 | [] => 41) | [] => 40) | true :: b5 => (match b5 with | false :: _ => 45 | true :: _ => 46 | [] => 45) | [] => 40)
        | [] => 39)
      | true :: b3 => (match b3 with
        | false :: b4 => (match b4 with | false :: _ => 47 | true :: b5 => (match b5 with | false :: b6 => (match b6 with | false :: _ => 48 | true :: b7 => (match b7 with | false :: _ => 49 | true :: _ => 50 | [] => 49) | [] => 48) | true :: _ => 51 | [] => 48) | [] => 47)
        | true :: _ => 52
        | [] => 47)
      | [] => 39)
    | [] => 24)
  | [] => 0)

def tagFrameBitsL : TokR × WordStackCountTag → List Bool
  | (.L0, (dv, _)) => List.replicate (dv.val + 1) false
  | (.L1, (dv, _)) => List.replicate (dv.val + 1) true
  | (.L01, (dv, _)) =>
      match dv.val with
      | 0 => [false, true]
      | 1 => [false, true, false, true]
      | 2 => [false, true, false, true, false, true]
      | 3 => [false, true, false, true, false, true, false, true]
      | _ => [false, true, false, true, false, true, false, true, false, true]
  | (.L011, (dv, _)) =>
      match dv.val with
      | 0 => [false, true, true]
      | 1 => [false, true, true, false, true, true]
      | 2 => [false, true, true, false, true, true, false, true, true]
      | _ => [false, true, true, false, true, true, false, true, true, false, true, true]

def bitsOfTagL : List (TokR × WordStackCountTag) → List Bool
  | [] => [] | f :: rest => tagFrameBitsL f ++ bitsOfTagL rest

def leafOfTagL (td : List (TokR × WordStackCountTag)) (_hasMore : Bool) : ℕ :=
  leafBits (bitsOfTagL td)

def seedOfModeLeaf : StackMode → ℕ → ℕ
  | .mAR, lf => match lf with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 1 | 10 => 1
    | 11 => 1 | 12 => 2 | 13 => 2 | 14 => 1 | 15 => 2 | 16 => 3 | 17 => 2 | 18 => 0 | 19 => 0 | 20 => 0 | 21 => 0
    | 22 => 0 | 23 => 0 | 24 => 4 | 25 => 5 | 26 => 5 | 27 => 6 | 28 => 7 | 29 => 8 | 30 => 8 | 31 => 8 | 32 => 8
    | 33 => 9 | 34 => 9 | 35 => 9 | 36 => 9 | 37 => 9 | 38 => 10 | 39 => 11 | 40 => 11 | 41 => 11 | 42 => 11 | 43 => 11
    | 44 => 11 | 45 => 11 | 46 => 11 | 47 => 12 | 48 => 12 | 49 => 13 | 50 => 12 | 51 => 14 | 52 => 12
    | _ => 0
  | .mBL, lf => match lf with
    | 0 => 15 | 1 => 16 | 2 => 16 | 3 => 16 | 4 => 16 | 5 => 16 | 6 => 17 | 7 => 17 | 8 => 18 | 9 => 18 | 10 => 19
    | 11 => 20 | 12 => 21 | 13 => 21 | 14 => 21 | 15 => 21 | 16 => 21 | 17 => 21 | 18 => 20 | 19 => 20 | 20 => 20 | 21 => 20
    | 22 => 20 | 23 => 22 | 24 => 23 | 25 => 23 | 26 => 23 | 27 => 23 | 28 => 23 | 29 => 23 | 30 => 23 | 31 => 23 | 32 => 23
    | 33 => 23 | 34 => 23 | 35 => 23 | 36 => 23 | 37 => 23 | 38 => 23 | 39 => 24 | 40 => 24 | 41 => 25 | 42 => 25 | 43 => 25
    | 44 => 24 | 45 => 26 | 46 => 26 | 47 => 24 | 48 => 24 | 49 => 24 | 50 => 24 | 51 => 24 | 52 => 24
    | _ => 0
  | .mCL, lf => match lf with
    | 0 => 27 | 1 => 27 | 2 => 27 | 3 => 27 | 4 => 27 | 5 => 27 | 6 => 27 | 7 => 27 | 8 => 27 | 9 => 28 | 10 => 28
    | 11 => 28 | 12 => 29 | 13 => 29 | 14 => 30 | 15 => 29 | 16 => 31 | 17 => 29 | 18 => 32 | 19 => 32 | 20 => 32 | 21 => 32
    | 22 => 32 | 23 => 32 | 24 => 12 | 25 => 33 | 26 => 33 | 27 => 2 | 28 => 34 | 29 => 1 | 30 => 1 | 31 => 1 | 32 => 1
    | 33 => 34 | 34 => 34 | 35 => 34 | 36 => 34 | 37 => 34 | 38 => 35 | 39 => 36 | 40 => 36 | 41 => 36 | 42 => 36 | 43 => 36
    | 44 => 36 | 45 => 36 | 46 => 36 | 47 => 5 | 48 => 5 | 49 => 6 | 50 => 5 | 51 => 8 | 52 => 5
    | _ => 0
  | .mDL, lf => match lf with
    | 0 => 4 | 1 => 5 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 9 | 7 => 10 | 8 => 11 | 9 => 11 | 10 => 11
    | 11 => 11 | 12 => 11 | 13 => 11 | 14 => 11 | 15 => 11 | 16 => 11 | 17 => 11 | 18 => 12 | 19 => 12 | 20 => 13 | 21 => 12
    | 22 => 14 | 23 => 12 | 24 => 37 | 25 => 38 | 26 => 38 | 27 => 38 | 28 => 38 | 29 => 38 | 30 => 38 | 31 => 38 | 32 => 38
    | 33 => 39 | 34 => 39 | 35 => 40 | 36 => 39 | 37 => 41 | 38 => 39 | 39 => 42 | 40 => 42 | 41 => 42 | 42 => 42 | 43 => 42
    | 44 => 42 | 45 => 42 | 46 => 42 | 47 => 42 | 48 => 42 | 49 => 42 | 50 => 42 | 51 => 42 | 52 => 42
    | _ => 0
  | .mER, lf => match lf with
    | 0 => 23 | 1 => 23 | 2 => 23 | 3 => 23 | 4 => 23 | 5 => 23 | 6 => 23 | 7 => 23 | 8 => 24 | 9 => 24 | 10 => 25
    | 11 => 43 | 12 => 26 | 13 => 26 | 14 => 26 | 15 => 26 | 16 => 26 | 17 => 26 | 18 => 44 | 19 => 44 | 20 => 45 | 21 => 44
    | 22 => 46 | 23 => 47 | 24 => 0 | 25 => 0 | 26 => 0 | 27 => 0 | 28 => 0 | 29 => 0 | 30 => 0 | 31 => 0 | 32 => 0
    | 33 => 0 | 34 => 0 | 35 => 0 | 36 => 0 | 37 => 0 | 38 => 0 | 39 => 0 | 40 => 0 | 41 => 0 | 42 => 0 | 43 => 0
    | 44 => 0 | 45 => 0 | 46 => 0 | 47 => 0 | 48 => 0 | 49 => 0 | 50 => 0 | 51 => 0 | 52 => 0
    | _ => 0

def accMaskLo : ℕ → ℕ
  | 0 => 0 | 1 => 3150975 | 2 => 5197 | 3 => 3290495 | 4 => 6253 | 5 => 6253 | 6 => 2243949 | 7 => 2243949 | 8 => 530541 | 9 => 2243949
  | 10 => 2243949 | 11 => 42 | 12 => 4206 | 13 => 42 | 14 => 1048618 | 15 => 131340 | 16 => 662861 | 17 => 662861 | 18 => 131336 | 19 => 139529
  | 20 => 139528 | 21 => 139597 | 22 => 139528 | 23 => 164105 | 24 => 165165 | 25 => 1748991 | 26 => 165165 | 27 => 4 | 28 => 530509 | 29 => 76
  | 30 => 526413 | 31 => 527437 | 32 => 4164 | 33 => 4172 | 34 => 5196 | 35 => 5196 | 36 => 6221 | 37 => 42 | 38 => 164139 | 39 => 298
  | 40 => 33067 | 41 => 41259 | 42 => 131370 | 43 => 1748991 | 44 => 703855 | 45 => 1753087 | 46 => 1818623 | 47 => 703855
  | _ => 0

def accMaskHi : ℕ → ℕ
  | 0 => 0 | 1 => 5242916 | 2 => 1048580 | 3 => 7340068 | 4 => 1572945 | 5 => 1572932 | 6 => 3670085 | 7 => 3670084 | 8 => 1572933 | 9 => 3672132
  | 10 => 3673156 | 11 => 524322 | 12 => 1572932 | 13 => 524290 | 14 => 4718594 | 15 => 3154944 | 16 => 3154960 | 17 => 3171344 | 18 => 2097152 | 19 => 2098176
  | 20 => 2097152 | 21 => 2098432 | 22 => 2162688 | 23 => 2109952 | 24 => 3154944 | 25 => 7907120 | 26 => 3155584 | 27 => 0 | 28 => 16 | 29 => 0
  | 30 => 16 | 31 => 1048592 | 32 => 4 | 33 => 1048576 | 34 => 1048576 | 35 => 1050624 | 36 => 1048657 | 37 => 557088 | 38 => 561312 | 39 => 557088
  | 40 => 561312 | 41 => 2658464 | 42 => 558112 | 43 => 7906608 | 44 => 7972144 | 45 => 7972144 | 46 => 7972144 | 47 => 7988528
  | _ => 0

def pow2_23 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288
  | 20 => 1048576 | 21 => 2097152 | 22 => 4194304
  | _ => 8388608

def maskHasBit46 (seed q : ℕ) : Bool :=
  if q < 23 then ((accMaskLo seed) / (pow2_23 q)) % 2 == 1
  else if q < 46 then ((accMaskHi seed) / (pow2_23 (q - 23))) % 2 == 1
  else false

def toFin48 (n : ℕ) : Fin 48 := ⟨n % 48, Nat.mod_lt n (by decide)⟩

def dfaSeed (m : StackMode) (td : List (TokR × WordStackCountTag)) (hasMore : Bool) : Fin 48 :=
  toFin48 (seedOfModeLeaf m (leafOfTagL td hasMore))

def dfaStepNat (q : ℕ) (f : TokL × WordStackCountTag) : ℕ :=
  let dv := f.2.1.val
  let par := f.2.2
  match f.1 with
  | .R0 => if dv < 4 then iterR0 (dv + 1) q else if par then iterR0 5 q else iterR0 6 q
  | .R1 => if dv < 4 then iterR1 (dv + 1) q else if par then iterR1 5 q else iterR1 6 q
  | .R001 => if dv < 4 then iterR001 (dv + 1) q else if par then iterR001 5 q else iterR001 6 q

def dfaStep (q : Fin 48) (f : TokL × WordStackCountTag) : Fin 48 := toFin48 (dfaStepNat q.val f)
def dfaAcc (qSeed qTop : Fin 48) : Bool := maskHasBit46 qSeed.val qTop.val

def dfaSpecR : OneSidedWordStackDfa StackMode TokL TokR 47 where
  topDown := false
  seed := dfaSeed
  step := dfaStep
  acc := dfaAcc

def guardSpec735 : OneSidedWordStackGuard StackMode TokR TokL 47 where
  headOkL := headOkL
  headOkR := headOkR
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .rightSide dfaSpecR

-- ----- Isolated `stepStack735` subtree (ZERO ref to `guardSpec735`, `tm735`, `ListBlank`) -----

def push011L (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.L011, d) :: rest => (.L011, d + k + 1) :: rest
  | xs => (.L011, k) :: xs

def push1L (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | xs => (.L1, k) :: xs

def push01L (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.L01, d) :: rest => (.L01, d + k + 1) :: rest
  | (.L1, 0) :: rest =>
      match k with
      | 0 => push011L 0 rest
      | k' + 1 => (.L01, k') :: push011L 0 rest
  | (.L1, d + 1) :: rest =>
      match k with
      | 0 => (.L011, 0) :: (.L1, d) :: rest
      | k' + 1 => (.L01, k') :: (.L011, 0) :: (.L1, d) :: rest
  | xs => (.L01, k) :: xs

def push0L : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L1, 0) :: rest => push01L 0 rest
  | (.L1, 1) :: rest => push011L 0 rest
  | (.L1, d + 2) :: rest => (.L011, 0) :: (.L1, d) :: rest
  | (.L01, d) :: rest => (.L0, 0) :: (.L01, d) :: rest
  | (.L011, d) :: rest => (.L0, 0) :: (.L011, d) :: rest

def push10L (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.L1, 0) :: push0L xs

def push101101L (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.L1, 0) :: push011L 0 (push01L 0 xs)

def push011L_opt : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, xs => push011L k xs

def push001R (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.R001, d) :: rest => (.R001, d + k + 1) :: rest
  | xs => (.R001, k) :: xs

def push1R (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | xs => (.R1, k) :: xs

def push0R : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.R0, 0) :: (.R1, 0) :: rest => push001R 0 rest
  | (.R0, 0) :: (.R1, d1 + 1) :: rest => (.R001, 0) :: (.R1, d1) :: rest
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | (.R1, d) :: rest => (.R0, 0) :: (.R1, d) :: rest
  | (.R001, d) :: rest => (.R0, 0) :: (.R001, d) :: rest

def push01R (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.R0, 0) :: push1R 0 xs

def push011R (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.R0, 0) :: push1R 1 xs

def push0101R (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: push1R 0 xs

def push10R (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.R1, 0) :: push0R xs

def push110R (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.R1, 1) :: push0R xs

def push1001R (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.R1, 0) :: push001R 0 xs

def stepStack735 (s : GuardedStackState StackMode TokR TokL) :
    Option (GuardedStackState StackMode TokR TokL) :=
  match s.mode with
  | .mBL =>
      match s.L with
      | [] => some ⟨.mER, [(.L01, 0)], s.R⟩
      | (.L011, d) :: rest => some ⟨.mBL, rest, push001R d s.R⟩
      | (.L1, 0) :: rest => some ⟨.mER, push0L rest, s.R⟩
      | (.L1, d + 1) :: rest => some ⟨.mER, push0L ((.L1, d) :: rest), s.R⟩
      | (.L01, 0) :: rest => some ⟨.mCL, rest, push01R s.R⟩
      | (.L01, 1) :: rest => some ⟨.mDL, rest, push1001R s.R⟩
      | (.L01, 2) :: rest => some ⟨.mAR, push1L 1 rest, push1001R s.R⟩
      | (.L01, d + 3) :: rest => some ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, push1001R s.R⟩
      | (.L0, 0) :: (.L011, 0) :: rest2 => some ⟨.mER, push01L 0 (push1L 1 rest2), s.R⟩
      | (.L0, 0) :: (.L011, d2 + 1) :: rest2 =>
          some ⟨.mER, (.L011, 0) :: (.L1, 0) :: (.L011, d2) :: rest2, s.R⟩
      | (.L0, 0) :: (.L01, 0) :: rest2 => some ⟨.mER, push011L 0 rest2, s.R⟩
      | (.L0, 0) :: (.L01, d2 + 1) :: rest2 =>
          some ⟨.mER, (.L011, 0) :: (.L01, d2) :: rest2, s.R⟩
      | (.L0, 1) :: rest => some ⟨.mER, push01L 0 rest, s.R⟩
      | (.L0, d + 2) :: rest => some ⟨.mER, (.L01, 0) :: (.L0, d) :: rest, s.R⟩
      | _ => none
  | .mCL =>
      match s.L with
      | [] => some ⟨.mDL, [], push0R s.R⟩
      | (.L0, 0) :: rest => some ⟨.mDL, rest, push0R s.R⟩
      | (.L0, 1) :: rest => some ⟨.mAR, push1L 0 rest, push0R s.R⟩
      | (.L0, d + 2) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mAR, (.L1, 0) :: (.L0, d) :: rest, push0R s.R⟩
          | [] =>
              match d with
              | 0 =>
                  match rest with
                  | (.L01, 0) :: rest2 => some ⟨.mER, push011L 0 rest2, [(.R001, 0)]⟩
                  | (.L01, d2 + 1) :: rest2 =>
                      some ⟨.mER, (.L011, 0) :: (.L01, d2) :: rest2, [(.R001, 0)]⟩
                  | (.L011, 0) :: rest2 => some ⟨.mER, push01L 0 (push1L 1 rest2), [(.R001, 0)]⟩
                  | (.L011, d2 + 1) :: rest2 =>
                      some ⟨.mER, (.L011, 0) :: (.L1, 0) :: (.L011, d2) :: rest2, [(.R001, 0)]⟩
                  | _ => none
              | 1 => some ⟨.mER, push01L 0 rest, [(.R001, 0)]⟩
              | d' + 2 => some ⟨.mER, (.L01, 0) :: (.L0, d') :: rest, [(.R001, 0)]⟩
      | (.L01, 0) :: rest => some ⟨.mDL, rest, push10R s.R⟩
      | (.L01, 1) :: rest => some ⟨.mAR, push1L 1 rest, push10R s.R⟩
      | (.L01, d + 2) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, push10R s.R⟩
          | [] =>
              match d with
              | 0 => some ⟨.mER, push011L 0 rest, [(.R001, 0)]⟩
              | d' + 1 => some ⟨.mER, (.L011, 0) :: (.L01, d') :: rest, [(.R001, 0)]⟩
      | (.L1, 0) :: rest => some ⟨.mBL, rest, push0R s.R⟩
      | (.L1, 1) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mER, push0L rest, push0R s.R⟩
          | [] => some ⟨.mAR, push10L rest, []⟩
      | (.L1, d + 2) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mER, push0L ((.L1, d) :: rest), push0R s.R⟩
          | [] => some ⟨.mAR, push10L ((.L1, d) :: rest), []⟩
      | (.L011, 0) :: rest => some ⟨.mDL, push1L 1 rest, push0R s.R⟩
      | (.L011, 1) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mAR, push1L 2 rest, push110R s.R⟩
          | [] => some ⟨.mAR, push101101L rest, []⟩
      | (.L011, d + 2) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mAR, (.L1, 2) :: (.L011, d) :: rest, push110R s.R⟩
          | [] => some ⟨.mAR, (.L1, 0) :: (.L011, 0) :: (.L01, 0) :: (.L011, d) :: rest, []⟩
  | .mDL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 0)], s.R⟩
      | (.L1, d) :: rest => some ⟨.mDL, rest, push1R d s.R⟩
      | (.L0, 0) :: rest => some ⟨.mAR, push1L 0 rest, s.R⟩
      | (.L0, d + 1) :: rest => some ⟨.mAR, (.L1, 0) :: (.L0, d) :: rest, s.R⟩
      | (.L01, 0) :: rest => some ⟨.mAR, push1L 1 rest, s.R⟩
      | (.L01, d + 1) :: rest => some ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, s.R⟩
      | (.L011, 0) :: rest => some ⟨.mAR, push1L 2 rest, s.R⟩
      | (.L011, d + 1) :: rest => some ⟨.mAR, (.L1, 2) :: (.L011, d) :: rest, s.R⟩
  | .mAR =>
      match s.R with
      | [] => some ⟨.mCL, s.L, [(.R0, 0), (.R1, 0)]⟩
      | (.R1, 0) :: rest => some ⟨.mCL, s.L, push0R rest⟩
      | (.R1, d + 1) :: rest => some ⟨.mCL, s.L, (.R0, 0) :: (.R1, d) :: rest⟩
      | (.R001, 0) :: rest => some ⟨.mCL, s.L, push011R rest⟩
      | (.R001, d + 1) :: rest => some ⟨.mCL, s.L, (.R0, 0) :: (.R1, 1) :: (.R001, d) :: rest⟩
      | (.R0, 1) :: rest => some ⟨.mCL, s.L, push01R rest⟩
      | (.R0, d + 2) :: rest => some ⟨.mCL, s.L, (.R0, 0) :: (.R1, 0) :: (.R0, d) :: rest⟩
      | (.R0, 0) :: (.R001, 0) :: rest2 => some ⟨.mCL, s.L, push0101R rest2⟩
      | (.R0, 0) :: (.R001, d2 + 1) :: rest2 =>
          some ⟨.mCL, s.L, (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R001, d2) :: rest2⟩
      | (.R0, 0) :: (.R1, 0) :: rest2 => some ⟨.mER, push01L 0 s.L, rest2⟩
      | (.R0, 0) :: (.R1, 1) :: rest2 =>
          match rest2 with
          | [] => some ⟨.mAR, push01L 1 s.L, []⟩
          | (.R0, 0) :: rest3 => some ⟨.mAR, push01L 1 s.L, rest3⟩
          | (.R0, 1) :: rest3 => some ⟨.mAR, push01L 1 s.L, (.R0, 0) :: rest3⟩
          | (.R0, 2) :: rest3 => some ⟨.mCL, push01L 1 s.L, push01R rest3⟩
          | (.R0, d3 + 3) :: rest3 =>
              some ⟨.mCL, push01L 1 s.L, (.R0, 0) :: (.R1, 0) :: (.R0, d3) :: rest3⟩
          | (.R001, d3) :: rest3 =>
              some ⟨.mER, push011L_opt d3 (push01L 2 s.L), rest3⟩
          | _ => none
      | (.R0, 0) :: (.R1, _ + 2) :: _ => none
      | _ => none
  | .mER =>
      match s.R with
      | [] => some ⟨.mDL, push0L s.L, []⟩
      | (.R001, d) :: rest => some ⟨.mER, push011L d s.L, rest⟩
      | (.R0, 1) :: rest => some ⟨.mDL, push0L s.L, (.R0, 0) :: rest⟩
      | (.R0, d + 2) :: rest =>
          match s.L with
          | _ :: _ => some ⟨.mDL, push0L s.L, (.R0, d + 1) :: rest⟩
          | [] =>
              match d with
              | 0 => some ⟨.mBL, [], push001R 0 rest⟩
              | d' + 1 => some ⟨.mBL, [], (.R001, 0) :: (.R0, d') :: rest⟩
      | (.R0, 0) :: (.R001, d2) :: rest2 => some ⟨.mDL, push0L s.L, (.R001, d2) :: rest2⟩
      | (.R0, 0) :: (.R1, 0) :: rest2 =>
          match s.L, rest2 with
          | [], (.R0, d3) :: rest3 => some ⟨.mDL, [(.L0, 0), (.L01, 0)], (.R0, d3) :: rest3⟩
          | _, _ => some ⟨.mBL, push0L s.L, push0R rest2⟩
      | (.R0, 0) :: (.R1, 1) :: rest2 => some ⟨.mBL, push0L s.L, (.R0, 0) :: (.R1, 0) :: rest2⟩
      | (.R0, 0) :: (.R1, d2 + 2) :: rest2 =>
          match s.L with
          | _ :: _ => some ⟨.mBL, push0L s.L, (.R0, 0) :: (.R1, d2 + 1) :: rest2⟩
          | [] => some ⟨.mBL, [(.L0, 0), (.L01, 0)], (.R0, 0) :: (.R1, d2) :: rest2⟩
      | (.R1, 0) :: rest =>
          match rest with
          | [] => some ⟨.mAR, push01L 0 s.L, []⟩
          | (.R0, 0) :: rest2 => some ⟨.mAR, push01L 0 s.L, rest2⟩
          | (.R0, 1) :: rest2 => some ⟨.mAR, push01L 0 s.L, (.R0, 0) :: rest2⟩
          | (.R0, 2) :: rest2 => some ⟨.mCL, push01L 0 s.L, push01R rest2⟩
          | (.R0, d2 + 3) :: rest2 =>
              some ⟨.mCL, push01L 0 s.L, (.R0, 0) :: (.R1, 0) :: (.R0, d2) :: rest2⟩
          | (.R001, d2) :: rest2 =>
              some ⟨.mER, push011L_opt d2 (push01L 1 s.L), rest2⟩
          | _ => none
      | (.R1, _ + 1) :: _ => none
      | _ => none

-- ============================================================================
-- Section 2: `evalStackCfg735`, Canonical `validL`/`validR`, and `ListBlank` Helpers
-- ============================================================================

abbrev zB := ListBlank (Fin 2)

def evalStackCfg735 (s : GuardedStackState StackMode TokR TokL) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => l {{1}}> r
  | .mBL => l <{{2}} r
  | .mCL => l <{{3}} r
  | .mDL => l <{{0}} r
  | .mER => l {{4}}> r

def validL : List (TokR × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.L01, _)] => true
  | [(.L011, _)] => true
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L0, _) :: (.L1, _) :: _ => false
  | (.L0, _) :: r2 :: rest => validL (r2 :: rest)
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L1, _) :: r2 :: rest => validL (r2 :: rest)
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L01, _) :: (.L1, _) :: _ => false
  | (.L01, _) :: r2 :: rest => validL (r2 :: rest)
  | (.L011, _) :: (.L011, _) :: _ => false
  | (.L011, _) :: r2 :: rest => validL (r2 :: rest)

def validR : List (TokL × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, _)] => true
  | [(.R001, _)] => true
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R0, 0) :: (.R1, d2) :: rest => validR ((.R1, d2) :: rest)
  | (.R0, _ + 1) :: (.R1, _) :: _ => false
  | (.R0, _) :: (.R001, d2) :: rest => validR ((.R001, d2) :: rest)
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R1, _) :: r2 :: rest => validR (r2 :: rest)
  | (.R001, _) :: (.R001, _) :: _ => false
  | (.R001, _) :: r2 :: rest => validR (r2 :: rest)

lemma append_assoc_lb (u v : List (Fin 2)) (z : zB) :
    (u ++ v) +> z = u +> (v +> z) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ListBlank.append, ih]

lemma list_pow_zero (w : List (Fin 2)) : w ^ (0 : ℕ) = [] := rfl
lemma list_pow_one (w : List (Fin 2)) : w ^ (1 : ℕ) = w := List.append_nil w
lemma list_pow_zero_lb (w : List (Fin 2)) (z : zB) : (w ^ 0) +> z = z := rfl
lemma list_pow_one_lb (w : List (Fin 2)) (z : zB) : (w ^ 1) +> z = w +> z := by
  rw [list_pow_one]
lemma list_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl
lemma pow_add_lb (w : List (Fin 2)) (m n : ℕ) (z : zB) :
    (w ^ (m + n)) +> z = (w ^ m) +> ((w ^ n) +> z) := by
  induction m with
  | zero => simp [list_pow_zero_lb]
  | succ k ih =>
      rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left,
          append_assoc_lb, append_assoc_lb, ih]
lemma zero_cons_default_lb : (0 : Fin 2) >> (default : zB) = (default : zB) :=
  zero_cons_default
lemma cons_inj_lb {a b : Fin 2} {s t : zB} (h : a >> s = b >> t) : a = b ∧ s = t :=
  ⟨by simpa [ListBlank.head_cons] using congrArg ListBlank.head h,
   by simpa [ListBlank.tail_cons] using congrArg ListBlank.tail h⟩

lemma validL_head_count (t : TokR) (d₁ d₂ : ℕ) (rest : List (TokR × ℕ)) :
    validL ((t, d₁) :: rest) = validL ((t, d₂) :: rest) := by
  cases rest with
  | nil => cases t <;> rfl
  | cons f r => rcases f with ⟨t2, d3⟩; cases t <;> cases t2 <;> rfl

lemma validR_head_count_R1 (d₁ d₂ : ℕ) (rest : List (TokL × ℕ)) :
    validR ((.R1, d₁) :: rest) = validR ((.R1, d₂) :: rest) := by
  cases rest with
  | nil => rfl
  | cons f r => rcases f with ⟨t2, d3⟩; cases t2 <;> rfl

lemma validR_head_count_R001 (d₁ d₂ : ℕ) (rest : List (TokL × ℕ)) :
    validR ((.R001, d₁) :: rest) = validR ((.R001, d₂) :: rest) := by
  cases rest with
  | nil => rfl
  | cons f r => rcases f with ⟨t2, d3⟩; cases t2 <;> rfl
lemma pow_zero_cons_lb (b : Fin 2) (z : zB) : ([b] ^ 0) +> z = z := rfl
lemma pow_one_cons_lb (b : Fin 2) (z : zB) : ([b] ^ 1) +> z = b >> z := by
  simp [list_pow_one_lb, ListBlank.append]
lemma pow_succ_cons_lb (b : Fin 2) (n : ℕ) (z : zB) :
    ([b] ^ (n + 1)) +> z = b >> (([b] ^ n) +> z) := by
  rw [list_pow_succ_left, append_assoc_lb]; rfl

lemma encL_nil : encGuardedHalf specL [] = (default : zB) := rfl
lemma encR_nil : encGuardedHalf specR [] = (default : zB) := rfl
lemma encL_L0 (d : ℕ) (Ls : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: Ls) = (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specL Ls) := by
  simp [encGuardedHalf, specL]
lemma encL_L1 (d : ℕ) (Ls : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: Ls) = (([(1 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specL Ls) := by
  simp [encGuardedHalf, specL]
lemma encL_L01 (d : ℕ) (Ls : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: Ls) = (([(0 : Fin 2), 1] ^ (d + 1)) +> encGuardedHalf specL Ls) := by
  simp [encGuardedHalf, specL]
lemma encL_L011 (d : ℕ) (Ls : List (TokR × ℕ)) :
    encGuardedHalf specL ((.L011, d) :: Ls) = (([(0 : Fin 2), 1, 1] ^ (d + 1)) +> encGuardedHalf specL Ls) := by
  simp [encGuardedHalf, specL]
lemma encR_R0 (d : ℕ) (Rs : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: Rs) = (([(0 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR Rs) := by
  simp [encGuardedHalf, specR]
lemma encR_R1 (d : ℕ) (Rs : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: Rs) = (([(1 : Fin 2)] ^ (d + 1)) +> encGuardedHalf specR Rs) := by
  simp [encGuardedHalf, specR]
lemma encR_R001 (d : ℕ) (Rs : List (TokL × ℕ)) :
    encGuardedHalf specR ((.R001, d) :: Rs) = (([(0 : Fin 2), 0, 1] ^ (d + 1)) +> encGuardedHalf specR Rs) := by
  simp [encGuardedHalf, specR]

lemma sblL_nil : guardedStackBitLen specL [] = 0 := rfl
lemma sblR_nil : guardedStackBitLen specR [] = 0 := rfl
lemma sblL_cons (f : TokR × ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specL (f :: xs) = guardedFrameBitLen specL f + guardedStackBitLen specL xs := rfl
lemma sblR_cons (f : TokL × ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (f :: xs) = guardedFrameBitLen specR f + guardedStackBitLen specR xs := rfl
lemma recLenL_L0 (d : ℕ) : guardedFrameBitLen specL (.L0, d) = d + 1 := by simp [guardedFrameBitLen, specL]
lemma recLenL_L1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by simp [guardedFrameBitLen, specL]
lemma recLenL_L01 (d : ℕ) : guardedFrameBitLen specL (.L01, d) = 2 * (d + 1) := by simp [guardedFrameBitLen, specL]
lemma recLenL_L011 (d : ℕ) : guardedFrameBitLen specL (.L011, d) = 3 * (d + 1) := by simp [guardedFrameBitLen, specL]
lemma recLenR_R0 (d : ℕ) : guardedFrameBitLen specR (.R0, d) = d + 1 := by simp [guardedFrameBitLen, specR]
lemma recLenR_R1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by simp [guardedFrameBitLen, specR]
lemma recLenR_R001 (d : ℕ) : guardedFrameBitLen specR (.R001, d) = 3 * (d + 1) := by simp [guardedFrameBitLen, specR]

lemma effCushionL_zero (m : StackMode) (L : List (TokR × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = 0 := by cases L <;> rfl
lemma effCushionR_zero (m : StackMode) (R : List (TokL × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := by cases R <;> rfl

-- ============================================================================
-- Section 3: Encoding, Validity & `HalfUpdate` Lemmas for Push Combinators
-- ============================================================================

lemma sbl_append {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok) :
    ∀ (a b : List (Tok × ℕ)),
      guardedStackBitLen spec (a ++ b) = guardedStackBitLen spec a + guardedStackBitLen spec b
  | [], _ => by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | _ :: a, b => by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, sbl_append spec a b, Nat.add_assoc]

lemma chu_refl {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

lemma chu_A {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    HalfUpdate spec (u ++ rest) (v ++ rest)
      (guardedStackBitLen spec u) (guardedStackBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

lemma chu_B {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (hs : 1 ≤ spec.stride t) :
    HalfUpdate spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest)
      (guardedStackBitLen spec u + (d - d') * spec.stride t * (spec.word t).length)
      (guardedStackBitLen spec v + (d' - d) * spec.stride t * (spec.word t).length)
      (decide (d' < d ∧ 2 ≤ d)) :=
  Or.inr ⟨u, v, t, d, d', rest, rfl, rfl, hs, rfl, rfl, rfl⟩

lemma chu_prepend {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (w : List (Tok × ℕ)) (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec xs (w ++ xs') rd (guardedStackBitLen spec w + wr) p := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, rfl, rfl, rfl⟩
  · exact Or.inl ⟨u, w ++ v, rest, rfl, by simp [List.append_assoc], rfl, by rw [sbl_append], rfl⟩
  · exact Or.inr ⟨u, w ++ v, t, d, d', rest, rfl, by simp [List.append_assoc], hs, rfl,
      by rw [sbl_append, Nat.add_assoc], rfl⟩

lemma chu_drop_prefix {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (w : List (Tok × ℕ)) (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec (w ++ xs) xs' (guardedStackBitLen spec w + rd) wr p := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, rfl, rfl, rfl⟩
  · exact Or.inl ⟨w ++ u, v, rest, by simp [List.append_assoc], rfl, by rw [sbl_append], rfl, rfl⟩
  · exact Or.inr ⟨w ++ u, v, t, d, d', rest, by simp [List.append_assoc], rfl, hs,
      by rw [sbl_append, Nat.add_assoc], rfl, rfl⟩

lemma encL_push011L (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specL (push011L k xs) =
      ([(0 : Fin 2), 1, 1] ^ (k + 1)) +> encGuardedHalf specL xs := by
  cases xs with
  | nil => simp [push011L, encL_L011]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L011 =>
          simp only [push011L, encL_L011]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_lb]
      | L0 => simp [push011L, encL_L011]
      | L1 => simp [push011L, encL_L011]
      | L01 => simp [push011L, encL_L011]

lemma validL_push011L (k : ℕ) (xs : List (TokR × ℕ)) (h : validL xs = true) :
    validL (push011L k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L011 => simp only [push011L]; rw [validL_head_count .L011 (d + k + 1) d rest]; exact h
      | L0 => simpa [push011L, validL] using h
      | L1 => simpa [push011L, validL] using h
      | L01 => simpa [push011L, validL] using h

lemma hu_push011L (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specL xs (push011L k xs) 0 (3 * (k + 1)) false := by
  cases xs with
  | nil =>
      simpa [push011L, sblL_cons, sblL_nil, recLenL_L011] using chu_A specL [] [(.L011, k)] []
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L011 =>
          have h := chu_B specL [] [] rest .L011 d (d + k + 1) (by decide)
          have h1 : d - (d + k + 1) = 0 := by omega
          have h2 : d + k + 1 - d = k + 1 := by omega
          have h3 : ¬(d + k + 1 < d ∧ 2 ≤ d) := by omega
          simpa [push011L, specL, guardedStackBitLen_nil, guardedStackBitLen_cons, h1, h2, h3, Nat.mul_comm] using h
      | L0 => simpa [push011L, sblL_cons, sblL_nil, recLenL_L011] using chu_A specL [] [(.L011, k)] ((.L0, d) :: rest)
      | L1 => simpa [push011L, sblL_cons, sblL_nil, recLenL_L011] using chu_A specL [] [(.L011, k)] ((.L1, d) :: rest)
      | L01 => simpa [push011L, sblL_cons, sblL_nil, recLenL_L011] using chu_A specL [] [(.L011, k)] ((.L01, d) :: rest)

lemma encL_push1L (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specL (push1L k xs) =
      ([(1 : Fin 2)] ^ (k + 1)) +> encGuardedHalf specL xs := by
  cases xs with
  | nil => simp [push1L, encL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          simp only [push1L, encL_L1]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_lb]
      | L0 => simp [push1L, encL_L1]
      | L01 => simp [push1L, encL_L1]
      | L011 => simp [push1L, encL_L1]

lemma validL_push1L (k : ℕ) (xs : List (TokR × ℕ)) (h : validL xs = true) :
    validL (push1L k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => simp only [push1L]; rw [validL_head_count .L1 (d + k + 1) d rest]; exact h
      | L0 => simpa [push1L, validL] using h
      | L01 => simpa [push1L, validL] using h
      | L011 => simpa [push1L, validL] using h

lemma hu_push1L (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specL xs (push1L k xs) 0 (k + 1) false := by
  cases xs with
  | nil => simpa [push1L, sblL_cons, sblL_nil, recLenL_L1] using chu_A specL [] [(.L1, k)] []
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          have h := chu_B specL [] [] rest .L1 d (d + k + 1) (by decide)
          have h1 : d - (d + k + 1) = 0 := by omega
          have h2 : d + k + 1 - d = k + 1 := by omega
          have h3 : ¬(d + k + 1 < d ∧ 2 ≤ d) := by omega
          simpa [push1L, specL, guardedStackBitLen_nil, guardedStackBitLen_cons, h1, h2, h3] using h
      | L0 => simpa [push1L, sblL_cons, sblL_nil, recLenL_L1] using chu_A specL [] [(.L1, k)] ((.L0, d) :: rest)
      | L01 => simpa [push1L, sblL_cons, sblL_nil, recLenL_L1] using chu_A specL [] [(.L1, k)] ((.L01, d) :: rest)
      | L011 => simpa [push1L, sblL_cons, sblL_nil, recLenL_L1] using chu_A specL [] [(.L1, k)] ((.L011, d) :: rest)

lemma encL_push01L (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specL (push01L k xs) =
      ([(0 : Fin 2), 1] ^ (k + 1)) +> encGuardedHalf specL xs := by
  cases xs with
  | nil => simp [push01L, encL_L01]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 =>
          simp only [push01L, encL_L01]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_lb]
      | L1 =>
          cases d with
          | zero =>
              cases k with
              | zero =>
                  simp only [push01L, encL_push011L, encL_L1]
                  rw [list_pow_one_lb, list_pow_one_lb, list_pow_one_lb]; rfl
              | succ k' =>
                  simp only [push01L, encL_L01, encL_push011L, encL_L1]
                  rw [show k' + 1 + 1 = (k' + 1) + 1 by omega]
                  conv_rhs => rw [pow_add_lb, list_pow_one_lb, list_pow_one_lb]
                  rw [list_pow_one_lb]; rfl
          | succ d' =>
              cases k with
              | zero =>
                  simp only [push01L, encL_L011, encL_L1]
                  rw [list_pow_one_lb, list_pow_one_lb]
                  conv_rhs => rw [show d' + 1 + 1 = 1 + (d' + 1) by omega, pow_add_lb, pow_one_cons_lb]
                  rfl
              | succ k' =>
                  simp only [push01L, encL_L01, encL_L011, encL_L1]
                  rw [list_pow_one_lb]
                  conv_rhs =>
                    rw [show k' + 1 + 1 = (k' + 1) + 1 by omega, pow_add_lb [(0 : Fin 2), 1] (k' + 1) 1, list_pow_one_lb,
                        show d' + 1 + 1 = 1 + (d' + 1) by omega, pow_add_lb [(1 : Fin 2)] 1 (d' + 1), pow_one_cons_lb]
                  rfl
      | L0 => simp [push01L, encL_L01]
      | L011 => simp [push01L, encL_L01]

lemma validL_push01L (k : ℕ) (xs : List (TokR × ℕ)) (h : validL xs = true) :
    validL (push01L k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 => simp only [push01L]; rw [validL_head_count .L01 (d + k + 1) d rest]; exact h
      | L0 => simpa [push01L, validL] using h
      | L011 => simpa [push01L, validL] using h
      | L1 =>
          have hrest : validL rest = true := by
            cases rest with
            | nil => rfl
            | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 <;> simp [validL] at h ⊢ <;> exact h
          cases d with
          | zero =>
              cases k with
              | zero => exact validL_push011L 0 rest hrest
              | succ k' =>
                  have h1 := validL_push011L 0 rest hrest
                  cases rest with
                  | nil => simp [push01L, push011L, validL]
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 <;> simp [push01L, push011L, validL] at h1 ⊢ <;> exact h1
          | succ d' =>
              cases k <;> (simp only [push01L, validL]; rw [validL_head_count .L1 d' (d' + 1) rest]; exact h)

lemma hu_push01L (k : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (push01L k xs) rd wr p ∧ rd ≤ 1 ∧ wr ≤ rd + 2 * (k + 1) := by
  cases xs with
  | nil =>
      refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
      simpa [push01L, sblL_cons, sblL_nil, recLenL_L01] using chu_A specL [] [(.L01, k)] []
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L01 =>
          refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
          have h := chu_B specL [] [] rest .L01 d (d + k + 1) (by decide)
          have h1 : d - (d + k + 1) = 0 := by omega
          have h2 : d + k + 1 - d = k + 1 := by omega
          have h3 : ¬(d + k + 1 < d ∧ 2 ≤ d) := by omega
          simpa [push01L, specL, guardedStackBitLen_nil, guardedStackBitLen_cons, h1, h2, h3, Nat.mul_comm] using h
      | L0 =>
          refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
          simpa [push01L, sblL_cons, sblL_nil, recLenL_L01] using chu_A specL [] [(.L01, k)] ((.L0, d) :: rest)
      | L011 =>
          refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
          simpa [push01L, sblL_cons, sblL_nil, recLenL_L01] using chu_A specL [] [(.L01, k)] ((.L011, d) :: rest)
      | L1 =>
          cases d with
          | zero =>
              cases k with
              | zero =>
                  have h := chu_drop_prefix specL [(.L1, 0)] (hu_push011L 0 rest)
                  exact ⟨1, 3, false, by simpa [push01L, sblL_cons, sblL_nil, recLenL_L1] using h, by omega, by omega⟩
              | succ k' =>
                  have h := chu_prepend specL [(.L01, k')] (chu_drop_prefix specL [(.L1, 0)] (hu_push011L 0 rest))
                  refine ⟨1, 2 * (k' + 1) + 3, false, ?_, by omega, by omega⟩
                  simpa [push01L, sblL_cons, sblL_nil, recLenL_L1, recLenL_L01] using h
          | succ d' =>
              cases k with
              | zero =>
                  have h := chu_B specL [] [(.L011, 0)] rest .L1 (d' + 1) d' (by decide)
                  have h1 : d' + 1 - d' = 1 := by omega
                  have h2 : d' - (d' + 1) = 0 := by omega
                  refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega⟩
                  simpa [push01L, specL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, h1, h2] using h
              | succ k' =>
                  have h := chu_B specL [] [(.L01, k'), (.L011, 0)] rest .L1 (d' + 1) d' (by decide)
                  have h1 : d' + 1 - d' = 1 := by omega
                  have h2 : d' - (d' + 1) = 0 := by omega
                  refine ⟨1, 2 * (k' + 1) + 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega⟩
                  simpa [push01L, specL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, h1, h2] using h

lemma encL_push0L (xs : List (TokR × ℕ)) :
    encGuardedHalf specL (push0L xs) = (0 : Fin 2) >> encGuardedHalf specL xs := by
  cases xs with
  | nil => simp [push0L, encL_nil, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [push0L, encL_L0]
          rw [show d + 1 + 1 = 1 + (d + 1) by omega, pow_add_lb, pow_one_cons_lb]
      | L1 =>
          match d with
          | 0 => simp [push0L, encL_push01L, encL_L1, list_pow_one_lb, ListBlank.append]
          | 1 =>
              simp only [push0L, encL_push011L, encL_L1]
              rw [list_pow_one_lb, pow_succ_cons_lb, pow_one_cons_lb]; rfl
          | d' + 2 =>
              simp only [push0L, encL_L011, encL_L1]
              rw [list_pow_one_lb]
              conv_rhs => rw [show d' + 2 + 1 = 2 + (d' + 1) by omega, pow_add_lb, pow_succ_cons_lb, pow_one_cons_lb]
              rfl
      | L01 => simp [push0L, encL_L0, pow_one_cons_lb]
      | L011 => simp [push0L, encL_L0, pow_one_cons_lb]

lemma validL_push0L (xs : List (TokR × ℕ)) (h : validL xs = true) :
    validL (push0L xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => simp only [push0L]; rw [validL_head_count .L0 (d + 1) d rest]; exact h
      | L01 => simpa [push0L, validL] using h
      | L011 => simpa [push0L, validL] using h
      | L1 =>
          have hrest : validL rest = true := by
            cases rest with
            | nil => rfl
            | cons f2 r2 => rcases f2 with ⟨t2, d2⟩; cases t2 <;> simp [validL] at h ⊢ <;> exact h
          match d with
          | 0 => exact validL_push01L 0 rest hrest
          | 1 => exact validL_push011L 0 rest hrest
          | d' + 2 => simp only [push0L, validL]; rw [validL_head_count .L1 d' (d' + 2) rest]; exact h

lemma hu_push0L (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (push0L xs) rd wr p ∧ rd ≤ 2 ∧ wr ≤ rd + 1 := by
  cases xs with
  | nil => exact ⟨0, 0, false, chu_refl specL [], by omega, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          have h := chu_B specL [] [] rest .L0 d (d + 1) (by decide)
          have h1 : d - (d + 1) = 0 := by omega
          have h2 : d + 1 - d = 1 := by omega
          have h3 : ¬(d + 1 < d ∧ 2 ≤ d) := by omega
          exact ⟨0, 1, false, by simpa [push0L, specL, guardedStackBitLen_nil, guardedStackBitLen_cons, h1, h2, h3] using h, by omega, by omega⟩
      | L01 =>
          exact ⟨0, 1, false, by simpa [push0L, sblL_cons, sblL_nil, recLenL_L0] using chu_A specL [] [(.L0, 0)] ((.L01, d) :: rest), by omega, by omega⟩
      | L011 =>
          exact ⟨0, 1, false, by simpa [push0L, sblL_cons, sblL_nil, recLenL_L0] using chu_A specL [] [(.L0, 0)] ((.L011, d) :: rest), by omega, by omega⟩
      | L1 =>
          match d with
          | 0 =>
              rcases hu_push01L 0 rest with ⟨rd, wr, p, h, hrd, hwr⟩
              have h' := chu_drop_prefix specL [(.L1, 0)] h
              exact ⟨1 + rd, wr, p, by simpa [push0L, sblL_cons, sblL_nil, recLenL_L1] using h', by omega, by omega⟩
          | 1 =>
              have h := chu_drop_prefix specL [(.L1, 1)] (hu_push011L 0 rest)
              exact ⟨2, 3, false, by simpa [push0L, sblL_cons, sblL_nil, recLenL_L1] using h, by omega, by omega⟩
          | d' + 2 =>
              have h := chu_B specL [] [(.L011, 0)] rest .L1 (d' + 2) d' (by decide)
              have h1 : d' + 2 - d' = 2 := by omega
              have h2 : d' - (d' + 2) = 0 := by omega
              exact ⟨2, 3, decide (d' < d' + 2 ∧ 2 ≤ d' + 2), by simpa [push0L, specL, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, h1, h2] using h, by omega, by omega⟩

lemma encL_push011L_opt (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specL (push011L_opt k xs) =
      ([(0 : Fin 2), 1, 1] ^ k) +> encGuardedHalf specL xs := by
  cases k with
  | zero => rfl
  | succ k' => exact encL_push011L k' xs

lemma validL_push011L_opt (k : ℕ) (xs : List (TokR × ℕ)) (h : validL xs = true) :
    validL (push011L_opt k xs) = true := by
  cases k with
  | zero => exact h
  | succ k' => exact validL_push011L k' xs h

lemma encR_push001R (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push001R k xs) =
      ([(0 : Fin 2), 0, 1] ^ (k + 1)) +> encGuardedHalf specR xs := by
  cases xs with
  | nil => simp [push001R, encR_R001]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 =>
          simp only [push001R, encR_R001]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_lb]
      | R0 => simp [push001R, encR_R001]
      | R1 => simp [push001R, encR_R001]

lemma validR_push001R (k : ℕ) (xs : List (TokL × ℕ)) (h : validR xs = true) :
    validR (push001R k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 => simp only [push001R]; rw [validR_head_count_R001 (d + k + 1) d rest]; exact h
      | R0 => simpa [push001R, validR] using h
      | R1 => simpa [push001R, validR] using h

lemma hu_push001R (k : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specR xs (push001R k xs) 0 (3 * (k + 1)) false := by
  cases xs with
  | nil => simpa [push001R, sblR_cons, sblR_nil, recLenR_R001] using chu_A specR [] [(.R001, k)] []
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R001 =>
          have h := chu_B specR [] [] rest .R001 d (d + k + 1) (by decide)
          have h1 : d - (d + k + 1) = 0 := by omega
          have h2 : d + k + 1 - d = k + 1 := by omega
          have h3 : ¬(d + k + 1 < d ∧ 2 ≤ d) := by omega
          simpa [push001R, specR, guardedStackBitLen_nil, guardedStackBitLen_cons, h1, h2, h3, Nat.mul_comm] using h
      | R0 => simpa [push001R, sblR_cons, sblR_nil, recLenR_R001] using chu_A specR [] [(.R001, k)] ((.R0, d) :: rest)
      | R1 => simpa [push001R, sblR_cons, sblR_nil, recLenR_R001] using chu_A specR [] [(.R001, k)] ((.R1, d) :: rest)

lemma encR_push1R (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push1R k xs) =
      ([(1 : Fin 2)] ^ (k + 1)) +> encGuardedHalf specR xs := by
  cases xs with
  | nil => simp [push1R, encR_R1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [push1R, encR_R1]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, pow_add_lb]
      | R0 => simp [push1R, encR_R1]
      | R001 => simp [push1R, encR_R1]

lemma validR_push1R (k : ℕ) (xs : List (TokL × ℕ)) (h : validR xs = true) :
    validR (push1R k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => simp only [push1R]; rw [validR_head_count_R1 (d + k + 1) d rest]; exact h
      | R0 => simpa [push1R, validR] using h
      | R001 => simpa [push1R, validR] using h

lemma hu_push1R (k : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specR xs (push1R k xs) 0 (k + 1) false := by
  cases xs with
  | nil => simpa [push1R, sblR_cons, sblR_nil, recLenR_R1] using chu_A specR [] [(.R1, k)] []
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          have h := chu_B specR [] [] rest .R1 d (d + k + 1) (by decide)
          have h1 : d - (d + k + 1) = 0 := by omega
          have h2 : d + k + 1 - d = k + 1 := by omega
          have h3 : ¬(d + k + 1 < d ∧ 2 ≤ d) := by omega
          simpa [push1R, specR, guardedStackBitLen_nil, guardedStackBitLen_cons, h1, h2, h3] using h
      | R0 => simpa [push1R, sblR_cons, sblR_nil, recLenR_R1] using chu_A specR [] [(.R1, k)] ((.R0, d) :: rest)
      | R001 => simpa [push1R, sblR_cons, sblR_nil, recLenR_R1] using chu_A specR [] [(.R1, k)] ((.R001, d) :: rest)

lemma encR_push0R (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push0R xs) = (0 : Fin 2) >> encGuardedHalf specR xs := by
  match xs with
  | [] => simp [push0R, encR_nil, zero_cons_default_lb]
  | (.R0, 0) :: (.R1, 0) :: rest =>
      simp [push0R, encR_push001R, encR_R0, encR_R1, list_pow_one_lb, ListBlank.append]
  | (.R0, 0) :: (.R1, d1 + 1) :: rest =>
      simp only [push0R, encR_R001, encR_R0, encR_R1]
      rw [list_pow_one_lb, pow_one_cons_lb]
      conv_rhs => rw [show d1 + 1 + 1 = 1 + (d1 + 1) by omega, pow_add_lb, pow_one_cons_lb]
      rfl
  | (.R0, 0) :: [] => simp [push0R, encR_R0, pow_succ_cons_lb]
  | (.R0, 0) :: (.R0, _) :: _ => simp [push0R, encR_R0, pow_succ_cons_lb]
  | (.R0, 0) :: (.R001, _) :: _ => simp [push0R, encR_R0, pow_succ_cons_lb]
  | (.R0, d + 1) :: rest =>
      simp only [push0R, encR_R0]
      rw [show d + 1 + 1 + 1 = 1 + (d + 1 + 1) by omega, pow_add_lb, pow_one_cons_lb]
  | (.R1, _) :: _ => simp [push0R, encR_R0, pow_one_cons_lb]
  | (.R001, _) :: _ => simp [push0R, encR_R0, pow_one_cons_lb]

lemma validR_push0R (xs : List (TokL × ℕ)) (h : validR xs = true) :
    validR (push0R xs) = true := by
  match xs with
  | [] => rfl
  | (.R0, 0) :: (.R1, 0) :: rest =>
      have hr : validR rest = true := by
        cases rest with
        | nil => rfl
        | cons f r => rcases f with ⟨t, d⟩; cases t <;> simp [validR] at h ⊢ <;> exact h
      exact validR_push001R 0 rest hr
  | (.R0, 0) :: (.R1, d1 + 1) :: rest =>
      simp only [push0R, validR] at h ⊢; rw [validR_head_count_R1 d1 (d1 + 1) rest]; exact h
  | (.R0, 0) :: [] => simp [validR] at h
  | (.R0, 0) :: (.R0, _) :: _ => simp [validR] at h
  | (.R0, 0) :: (.R001, _) :: _ => simpa [push0R, validR] using h
  | (.R0, d + 1) :: rest =>
      cases rest with
      | nil => simp [validR] at h
      | cons f r => rcases f with ⟨t, d2⟩; cases t with | R0 => simp [validR] at h | R1 => simp [validR] at h | R001 => simpa [push0R, validR] using h
  | (.R1, _) :: _ => simpa [push0R, validR] using h
  | (.R001, _) :: _ => simpa [push0R, validR] using h

lemma hu_push0R (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (push0R xs) rd wr p ∧ rd ≤ 2 ∧ wr ≤ rd + 1 := by
  match xs with
  | [] => exact ⟨0, 0, false, chu_refl specR [], by omega, by omega⟩
  | (.R0, 0) :: (.R1, 0) :: rest =>
      have h := chu_drop_prefix specR [(.R0, 0), (.R1, 0)] (hu_push001R 0 rest)
      exact ⟨2, 3, false, by simpa [push0R, sblR_cons, sblR_nil, recLenR_R0, recLenR_R1] using h, by omega, by omega⟩
  | (.R0, 0) :: (.R1, d1 + 1) :: rest =>
      have h := chu_B specR [(.R0, 0)] [(.R001, 0)] rest .R1 (d1 + 1) d1 (by decide)
      have h1 : d1 + 1 - d1 = 1 := by omega
      have h2 : d1 - (d1 + 1) = 0 := by omega
      exact ⟨2, 3, decide (d1 < d1 + 1 ∧ 2 ≤ d1 + 1), by simpa [push0R, specR, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, h1, h2] using h, by omega, by omega⟩
  | (.R0, 0) :: [] =>
      have h := chu_B specR [] [] [] .R0 0 1 (by decide)
      exact ⟨0, 1, false, by simpa [push0R, specR, guardedStackBitLen_nil, guardedStackBitLen_cons] using h, by omega, by omega⟩
  | (.R0, 0) :: (.R0, d2) :: rest =>
      have h := chu_B specR [] [] ((.R0, d2) :: rest) .R0 0 1 (by decide)
      exact ⟨0, 1, false, by simpa [push0R, specR, guardedStackBitLen_nil, guardedStackBitLen_cons] using h, by omega, by omega⟩
  | (.R0, 0) :: (.R001, d2) :: rest =>
      have h := chu_B specR [] [] ((.R001, d2) :: rest) .R0 0 1 (by decide)
      exact ⟨0, 1, false, by simpa [push0R, specR, guardedStackBitLen_nil, guardedStackBitLen_cons] using h, by omega, by omega⟩
  | (.R0, d + 1) :: rest =>
      have h := chu_B specR [] [] rest .R0 (d + 1) (d + 1 + 1) (by decide)
      have h1 : d + 1 - (d + 1 + 1) = 0 := by omega
      have h2 : d + 1 + 1 - (d + 1) = 1 := by omega
      have h3 : ¬(d + 1 + 1 < d + 1 ∧ 2 ≤ d + 1) := by omega
      exact ⟨0, 1, false, by simpa [push0R, specR, guardedStackBitLen_nil, guardedStackBitLen_cons, h1, h2, h3] using h, by omega, by omega⟩
  | (.R1, d) :: rest =>
      exact ⟨0, 1, false, by simpa [push0R, sblR_cons, sblR_nil, recLenR_R0] using chu_A specR [] [(.R0, 0)] ((.R1, d) :: rest), by omega, by omega⟩
  | (.R001, d) :: rest =>
      exact ⟨0, 1, false, by simpa [push0R, sblR_cons, sblR_nil, recLenR_R0] using chu_A specR [] [(.R0, 0)] ((.R001, d) :: rest), by omega, by omega⟩

-- ============================================================================
-- Section 4: Raw TM Step, Direction, and Multi-Step Helpers
-- ============================================================================

lemma ms_zero (c : Cfg (Fin 2) (Fin 6)) : multiStep tm735 c 0 = some c :=
  multiStep_zero tm735 c

lemma ms_succ {c c₁ c₂ : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (h1 : step tm735 c = some c₁) (h2 : multiStep tm735 c₁ k = some c₂) :
    multiStep tm735 c (k + 1) = some c₂ := by
  rw [multiStep_succ, h1, Option.bind_some]; exact h2

lemma ms_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {k₁ k₂ : ℕ}
    (h1 : multiStep tm735 c₁ k₁ = some c₂) (h2 : multiStep tm735 c₂ k₂ = some c₃) :
    multiStep tm735 c₁ (k₁ + k₂) = some c₃ :=
  multiStep_trans h1 h2

lemma final_dir_single {c : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (hdir : gsStepMoveDir tm735 c = some d) :
    GSFinalStepDir tm735 c 1 d :=
  ⟨c, ms_zero c, hdir⟩

lemma final_dir_prepend {c c₁ : Cfg (Fin 2) (Fin 6)} {k₁ k₂ : ℕ} {d : Dir}
    (h1 : multiStep tm735 c k₁ = some c₁) (hk : 1 ≤ k₂)
    (hdir : GSFinalStepDir tm735 c₁ k₂ d) :
    GSFinalStepDir tm735 c (k₁ + k₂) d := by
  rcases hdir with ⟨cp, hmp, hdp⟩
  refine ⟨cp, ?_, hdp⟩
  rw [show k₁ + k₂ - 1 = k₁ + (k₂ - 1) by omega]
  exact ms_trans h1 hmp

lemma step_A0_R (l r : zB) : step tm735 (l {{1}}> ((0 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{2}}> r) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_A1_R (l r : zB) : step tm735 (l {{1}}> ((1 : Fin 2) >> r)) = some (l <{{3}} ((0 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_A0_L (l r : zB) : step tm735 (((0 : Fin 2) >> l) <{{1}} r) = some (((1 : Fin 2) >> l) {{2}}> r) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_A1_L (l r : zB) : step tm735 (((1 : Fin 2) >> l) <{{1}} r) = some (l <{{3}} ((0 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_B0_R (l r : zB) : step tm735 (l {{2}}> ((0 : Fin 2) >> r)) = some (l <{{1}} ((1 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_B1_R (l r : zB) : step tm735 (l {{2}}> ((1 : Fin 2) >> r)) = some (((0 : Fin 2) >> l) {{4}}> r) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_B0_L (l r : zB) : step tm735 (((0 : Fin 2) >> l) <{{2}} r) = some (l <{{1}} ((1 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_B1_L (l r : zB) : step tm735 (((1 : Fin 2) >> l) <{{2}} r) = some (((0 : Fin 2) >> l) {{4}}> r) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_C0_R (l r : zB) : step tm735 (l {{3}}> ((0 : Fin 2) >> r)) = some (l <{{0}} ((0 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_C1_R (l r : zB) : step tm735 (l {{3}}> ((1 : Fin 2) >> r)) = some (l <{{2}} ((0 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_C0_L (l r : zB) : step tm735 (((0 : Fin 2) >> l) <{{3}} r) = some (l <{{0}} ((0 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_C1_L (l r : zB) : step tm735 (((1 : Fin 2) >> l) <{{3}} r) = some (l <{{2}} ((0 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_D0_L (l r : zB) : step tm735 (((0 : Fin 2) >> l) <{{0}} r) = some (((1 : Fin 2) >> l) {{1}}> r) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_D1_L (l r : zB) : step tm735 (((1 : Fin 2) >> l) <{{0}} r) = some (l <{{0}} ((1 : Fin 2) >> r)) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_E0_R (l r : zB) : step tm735 (l {{4}}> ((0 : Fin 2) >> r)) = some (((0 : Fin 2) >> l) {{3}}> r) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_E1_R (l r : zB) : step tm735 (l {{4}}> ((1 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{5}}> r) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_F0_R (l r : zB) : step tm735 (l {{5}}> ((0 : Fin 2) >> r)) = some (((0 : Fin 2) >> l) {{1}}> r) := by simp [step, tm735, Tape.write, Tape.move]
lemma step_F1_R_halt (l r : zB) : (step tm735 (l {{5}}> ((1 : Fin 2) >> r))).isNone := by simp [step, tm735]

lemma dir_A1_R (l r : zB) : gsStepMoveDir tm735 (l {{1}}> ((1 : Fin 2) >> r)) = some Dir.left := by simp [gsStepMoveDir, tm735]
lemma dir_A1_L (l r : zB) : gsStepMoveDir tm735 (((1 : Fin 2) >> l) <{{1}} r) = some Dir.left := by simp [gsStepMoveDir, tm735]
lemma dir_B1_R (l r : zB) : gsStepMoveDir tm735 (l {{2}}> ((1 : Fin 2) >> r)) = some Dir.right := by simp [gsStepMoveDir, tm735]
lemma dir_B1_L (l r : zB) : gsStepMoveDir tm735 (((1 : Fin 2) >> l) <{{2}} r) = some Dir.right := by simp [gsStepMoveDir, tm735]
lemma dir_C0_R (l r : zB) : gsStepMoveDir tm735 (l {{3}}> ((0 : Fin 2) >> r)) = some Dir.left := by simp [gsStepMoveDir, tm735]
lemma dir_C1_R (l r : zB) : gsStepMoveDir tm735 (l {{3}}> ((1 : Fin 2) >> r)) = some Dir.left := by simp [gsStepMoveDir, tm735]
lemma dir_C1_L (l r : zB) : gsStepMoveDir tm735 (((1 : Fin 2) >> l) <{{3}} r) = some Dir.left := by simp [gsStepMoveDir, tm735]
lemma dir_D0_L (l r : zB) : gsStepMoveDir tm735 (((0 : Fin 2) >> l) <{{0}} r) = some Dir.right := by simp [gsStepMoveDir, tm735]
lemma dir_F0_R (l r : zB) : gsStepMoveDir tm735 (l {{5}}> ((0 : Fin 2) >> r)) = some Dir.right := by simp [gsStepMoveDir, tm735]

/-- Shared step simulation contract (guard-independent) used by sweep shards. -/
def StepSimContract (s : GuardedStackState StackMode TokR TokL) : Prop :=
  ∀ s', stepStack735 s = some s' →
    validL s'.L = true ∧ validR s'.R = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL s.mode) s.L)
        (gsEffCushionLen specR (modePfxR s.mode) s.R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        s.L s'.L s.R s'.R n ∧
      (modeIsRight s.mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir tm735 (evalStackCfg735 s) n Dir.left) ∧
      (modeIsRight s.mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir tm735 (evalStackCfg735 s) n Dir.right) ∧
      ((evalStackCfg735 s) [tm735]⊢^{n} evalStackCfg735 s')


lemma encR_push10R (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push10R xs) = (1 : Fin 2) >> ((0 : Fin 2) >> encGuardedHalf specR xs) := by
  simp [push10R, encR_R1, encR_push0R, list_pow_one_lb]

lemma encR_push1001R (xs : List (TokL × ℕ)) :
    encGuardedHalf specR (push1001R xs) =
      (1 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encGuardedHalf specR xs))) := by
  simp [push1001R, encR_R1, encR_push001R, list_pow_one_lb]

lemma sblR_push001R (k : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (push001R k xs) = 3 * (k + 1) + guardedStackBitLen specR xs := by
  cases xs with
  | nil => simp [push001R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> (simp [push001R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R001]; try omega)

lemma sblR_push0R (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (push0R xs) = if xs = [] then 0 else 1 + guardedStackBitLen specR xs := by
  match xs with
  | [] => rfl
  | (.R0, 0) :: (.R1, 0) :: rest =>
      simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, sblR_push001R, recLenR_R0, recLenR_R1]; omega
  | (.R0, 0) :: (.R1, d1 + 1) :: rest =>
      simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0, recLenR_R1, recLenR_R001]; omega
  | (.R0, 0) :: [] => simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]
  | (.R0, 0) :: (.R0, _) :: _ => simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; omega
  | (.R0, 0) :: (.R001, _) :: _ => simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; omega
  | (.R0, d + 1) :: _ => simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]; omega
  | (.R1, _) :: _ => simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]
  | (.R001, _) :: _ => simp [push0R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R0]

lemma sblR_push10R (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (push10R xs) =
      if xs = [] then 1 else 2 + guardedStackBitLen specR xs := by
  simp only [push10R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1, sblR_push0R]
  split <;> omega

lemma sblR_push1001R (xs : List (TokL × ℕ)) :
    guardedStackBitLen specR (push1001R xs) = 4 + guardedStackBitLen specR xs := by
  simp [push1001R, guardedStackBitLen_nil, guardedStackBitLen_cons, recLenR_R1, sblR_push001R]; omega

lemma push0R_not_R1 (xs : List (TokL × ℕ)) : ∀ d rest, push0R xs ≠ (.R1, d) :: rest := by
  match xs with
  | [] => intro _ _ h; simp [push0R] at h
  | (.R0, 0) :: (.R1, 0) :: rest =>
      intro d r h
      cases rest with
      | nil => simp [push0R, push001R] at h
      | cons f r2 => rcases f with ⟨t, d2⟩; cases t <;> simp [push0R, push001R] at h
  | (.R0, 0) :: (.R1, _ + 1) :: _ => intro _ _ h; simp [push0R] at h
  | (.R0, 0) :: [] => intro _ _ h; simp [push0R] at h
  | (.R0, 0) :: (.R0, _) :: _ => intro _ _ h; simp [push0R] at h
  | (.R0, 0) :: (.R001, _) :: _ => intro _ _ h; simp [push0R] at h
  | (.R0, _ + 1) :: _ => intro _ _ h; simp [push0R] at h
  | (.R1, _) :: _ => intro _ _ h; simp [push0R] at h
  | (.R001, _) :: _ => intro _ _ h; simp [push0R] at h

lemma validR_push10R (xs : List (TokL × ℕ)) (h : validR xs = true) :
    validR (push10R xs) = true := by
  have hv := validR_push0R xs h
  have hne := push0R_not_R1 xs
  cases hp : push0R xs with
  | nil => simp [push10R, hp, validR]
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact absurd hp (hne d r)
      | R0 => simpa [push10R, hp, validR] using hv
      | R001 => simpa [push10R, hp, validR] using hv

lemma validR_push1001R (xs : List (TokL × ℕ)) (h : validR xs = true) :
    validR (push1001R xs) = true := by
  have hv := validR_push001R 0 xs h
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simpa [push1001R, push001R, validR] using hv

end BusyBeaver.M_1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LBHHH
