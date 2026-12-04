/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Defs`
and defines `target_tm` for `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 4, 0 => none
  | 4, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.right)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxRecDepth 20000

/-- Mirrored sibling machine this machine (`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`),
    linked to `target_tm` via `table_iso_tm323` (`L ↔ R`, `σ : A→B, B→C, C→A, D→D, E→E, F→F`). -/
def tm323 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.right)
  | 1, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.right)

-- ============================================================================
-- Section 1: Purely Symbolic Guarded List-Counter System (`sys`)
-- ============================================================================

/-- Two oriented head modes:
    - `mBL`: `q = 0 (A)`, `modeIsRight323 = true`, `modePfxL323 = [1, 1]`, `modePfxR323 = []`
    - `mAR`: `q = 2 (C)`, `modeIsRight323 = false`, `modePfxL323 = []`, `modePfxR323 = []`
    Eliminates 4 raw TM states: `B (1)`, `D (3)`, `E (4)`, and `F (5)`. -/
inductive ListCounterMode
  | mBL
  | mAR
  deriving DecidableEq, Repr

/-- Left stack record tags (ALL `stride = 1`, ZERO `stride = 0` tokens, pairwise non-commuting!):
    - `RV`:  `[0, 1, 0, 1, 1, 1, 1] ^ (d + 1)`
    - `R01`: `[0, 1] ^ (d + 1)`
    - `R1`:  `[1] ^ (d + 1)`
    - `R0`:  `[0] ^ (d + 1)` -/
inductive TokR
  | RV
  | R01
  | R1
  | R0
  deriving DecidableEq, Repr

/-- Right stack record tags (ALL `stride = 1`, ZERO `stride = 0` tokens, pairwise non-commuting!):
    - `LW`: `[0, 0, 1, 1, 1, 1, 1] ^ (d + 1)`
    - `L1`: `[1] ^ (d + 1)`
    - `L0`: `[0] ^ (d + 1)` -/
inductive TokL
  | LW
  | L1
  | L0
  deriving DecidableEq, Repr

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .RV => [0, 1, 0, 1, 1, 1, 1]
    | .R01 => [0, 1]
    | .R1 => [1]
    | .R0 => [0]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .LW => [0, 0, 1, 1, 1, 1, 1]
    | .L1 => [1]
    | .L0 => [0]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokR × ℕ) → Bool
  | [] => true
  | (t, d) :: rest =>
      match t with
      | .RV => (match rest with | (.RV, _) :: _ => false | _ => true) && validL rest
      | .R01 =>
          (match rest with
           | (.R01, _) :: _ => false
           | (.R1, m) :: _ => decide (d = 0 ∨ m < 2)
           | _ => true) && validL rest
      | .R1 => (match rest with | (.R1, _) :: _ => false | _ => true) && validL rest
      | .R0 =>
          !rest.isEmpty &&
          (match rest with
           | (.R0, _) :: _ => false
           | (.R1, _) :: _ => false
           | _ => true) && validL rest

def validR : List (TokL × ℕ) → Bool
  | [] => true
  | (t, d) :: rest =>
      match t with
      | .LW => (match rest with | (.LW, _) :: _ => false | _ => true) && validR rest
      | .L1 => (match rest with | (.L1, _) :: _ => false | _ => true) && validR rest
      | .L0 =>
          !rest.isEmpty &&
          (match rest with
           | (.L0, _) :: _ => false
           | (.L1, m) :: _ => decide (d = 0 ∨ m < 4)
           | _ => true) && validR rest

-- 32-key left-prefix abstraction (`0` = `E:`, `13` = `T:1111`, `18` = `T:0101`, `31` = `T:0000`)
def keyPush0 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 20
  | 3 => 8
  | 4 => 14
  | 5 => 16
  | 6 => 19
  | 7 => 11
  | 8 => 21
  | 9 => 18
  | 10 => 19
  | 11 => 22
  | 12 => 11
  | 13 => 11
  | 14 => 22
  | 15 => 18
  | 16 => 23
  | 17 => 18
  | 18 => 23
  | 19 => 22
  | 20 => 28
  | 21 => 29
  | 22 => 29
  | 23 => 29
  | 24 => 27
  | 25 => 27
  | 26 => 19
  | 27 => 23
  | 28 => 31
  | 29 => 31
  | 30 => 27
  | 31 => 31
  | _ => 0

def keyPush1 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 4
  | 4 => 12
  | 5 => 6
  | 6 => 7
  | 7 => 13
  | 8 => 9
  | 9 => 10
  | 10 => 7
  | 11 => 15
  | 12 => 13
  | 13 => 13
  | 14 => 15
  | 15 => 10
  | 16 => 17
  | 17 => 10
  | 18 => 17
  | 19 => 15
  | 20 => 24
  | 21 => 25
  | 22 => 25
  | 23 => 25
  | 24 => 26
  | 25 => 26
  | 26 => 7
  | 27 => 17
  | 28 => 30
  | 29 => 30
  | 30 => 26
  | 31 => 30
  | _ => 0

def keyPush0n (d x : ℕ) : ℕ :=
  match d with
  | 0 => keyPush0 x
  | 1 => keyPush0 (keyPush0 x)
  | 2 => keyPush0 (keyPush0 (keyPush0 x))
  | _ => if x == 0 then 0 else 31

def keyPush1n (d x : ℕ) : ℕ :=
  match d with
  | 0 => keyPush1 x
  | 1 => keyPush1 (keyPush1 x)
  | 2 => keyPush1 (keyPush1 (keyPush1 x))
  | 3 => keyPush1 (keyPush1 (keyPush1 (keyPush1 x)))
  | _ => 13

def keyPush01n (d x : ℕ) : ℕ :=
  match d with
  | 0 => keyPush0 (keyPush1 x)
  | 1 => keyPush0 (keyPush1 (keyPush0 (keyPush1 x)))
  | _ => 18

def lKey : List (TokR × ℕ) → ℕ
  | [] => 0
  | (.RV, _) :: _ => 18
  | (.R01, d) :: rest => keyPush01n d (lKey rest)
  | (.R1, d) :: rest => keyPush1n d (lKey rest)
  | (.R0, d) :: rest => keyPush0n d (lKey rest)

-- 41-state minimized coupled top-down DFA (`DEAD = 30`, forbids `[0, 0, 0, 0, 0, 1]`)
def dfaAcc : ℕ → Bool
  | 3 | 7 | 10 | 12 | 18 | 19 | 24 | 28 | 31 | 32 | 34 | 37 | 40 => true
  | _ => false

def dfaNxt0 : ℕ → ℕ
  | 0 => 13
  | 1 => 15
  | 2 => 17
  | 3 => 18
  | 4 => 15
  | 5 => 21
  | 6 => 21
  | 7 => 24
  | 8 => 17
  | 9 => 15
  | 10 => 18
  | 11 => 27
  | 12 => 28
  | 13 => 29
  | 14 => 30
  | 15 => 29
  | 16 => 30
  | 17 => 29
  | 18 => 28
  | 19 => 28
  | 20 => 15
  | 21 => 33
  | 22 => 30
  | 23 => 30
  | 24 => 34
  | 25 => 30
  | 26 => 30
  | 27 => 29
  | 28 => 34
  | 29 => 33
  | 30 => 30
  | 31 => 24
  | 32 => 18
  | 33 => 30
  | 34 => 37
  | 35 => 15
  | 36 => 15
  | 37 => 40
  | 38 => 15
  | 39 => 27
  | 40 => 40
  | _ => 30

def dfaNxt1 : ℕ → ℕ
  | 0 => 14
  | 1 => 16
  | 2 => 16
  | 3 => 19
  | 4 => 20
  | 5 => 22
  | 6 => 23
  | 7 => 25
  | 8 => 26
  | 9 => 26
  | 10 => 26
  | 11 => 26
  | 12 => 26
  | 13 => 22
  | 14 => 8
  | 15 => 23
  | 16 => 10
  | 17 => 31
  | 18 => 18
  | 19 => 32
  | 20 => 32
  | 21 => 30
  | 22 => 7
  | 23 => 9
  | 24 => 23
  | 25 => 11
  | 26 => 12
  | 27 => 35
  | 28 => 35
  | 29 => 6
  | 30 => 30
  | 31 => 36
  | 32 => 18
  | 33 => 6
  | 34 => 6
  | 35 => 38
  | 36 => 39
  | 37 => 6
  | 38 => 18
  | 39 => 18
  | 40 => 30
  | _ => 30

def dfaStepW : ℕ → ℕ
  | 0 => 12
  | 1 => 12
  | 2 => 12
  | 3 => 18
  | 4 => 12
  | 5 => 12
  | 6 => 12
  | 7 => 12
  | 8 => 12
  | 9 => 12
  | 10 => 18
  | 11 => 12
  | 12 => 12
  | 13 => 12
  | 14 => 30
  | 15 => 12
  | 16 => 30
  | 17 => 12
  | 18 => 12
  | 19 => 12
  | 20 => 12
  | 21 => 30
  | 22 => 30
  | 23 => 30
  | 24 => 12
  | 25 => 30
  | 26 => 30
  | 27 => 12
  | 28 => 12
  | 29 => 30
  | 30 => 30
  | 31 => 12
  | 32 => 18
  | 33 => 30
  | 34 => 30
  | 35 => 12
  | 36 => 12
  | 37 => 30
  | 38 => 12
  | 39 => 12
  | 40 => 30
  | _ => 30

def rootADir : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | 6 => 4
  | 7 => 4
  | 8 => 3
  | 9 => 1
  | 10 => 4
  | 11 => 3
  | 12 => 4
  | 13 => 4
  | 14 => 3
  | 15 => 1
  | 16 => 3
  | 17 => 1
  | 18 => 3
  | 19 => 3
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 4
  | 27 => 3
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | _ => 30

def rootCDir : ℕ → ℕ
  | 0 => 5
  | 1 => 0
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | 6 => 9
  | 7 => 10
  | 8 => 6
  | 9 => 1
  | 10 => 9
  | 11 => 6
  | 12 => 11
  | 13 => 12
  | 14 => 6
  | 15 => 1
  | 16 => 6
  | 17 => 1
  | 18 => 6
  | 19 => 6
  | 20 => 6
  | 21 => 6
  | 22 => 6
  | 23 => 6
  | 24 => 1
  | 25 => 1
  | 26 => 9
  | 27 => 6
  | 28 => 6
  | 29 => 6
  | 30 => 1
  | 31 => 6
  | _ => 30

def dfaStep0n (d q : ℕ) : ℕ :=
  match d with
  | 0 => dfaNxt0 q
  | 1 => dfaNxt0 (dfaNxt0 q)
  | 2 => dfaNxt0 (dfaNxt0 (dfaNxt0 q))
  | 3 => dfaNxt0 (dfaNxt0 (dfaNxt0 (dfaNxt0 q)))
  | _ => dfaNxt0 (dfaNxt0 (dfaNxt0 (dfaNxt0 (dfaNxt0 q))))

def dfaStep1n (d q : ℕ) : ℕ :=
  match d with
  | 0 => dfaNxt1 q
  | 1 => dfaNxt1 (dfaNxt1 q)
  | 2 => dfaNxt1 (dfaNxt1 (dfaNxt1 q))
  | 3 => dfaNxt1 (dfaNxt1 (dfaNxt1 (dfaNxt1 q)))
  | _ =>
      let q5 := dfaNxt1 (dfaNxt1 (dfaNxt1 (dfaNxt1 (dfaNxt1 q))))
      if (d + 1) % 2 == 1 then q5 else dfaNxt1 q5

def rootDFA (m : ListCounterMode) (L : List (TokR × ℕ)) : ℕ :=
  match m with
  | .mBL => rootADir (lKey L)
  | .mAR => rootCDir (lKey L)

def runRDFA (q : ℕ) : List (TokL × ℕ) → ℕ
  | [] => q
  | (t, d) :: rest =>
      let q' := match t with
        | .LW => if d == 0 then dfaStepW q else dfaStepW (dfaStepW q)
        | .L1 => dfaStep1n d q
        | .L0 => dfaStep0n d q
      runRDFA q' rest

def validState323 (s : GLCState ListCounterMode TokR TokL) : Bool :=
  validL s.L && validR s.R && dfaAcc (runRDFA (rootDFA s.mode s.L) s.R)

-- Pure O(1) push/pop helpers (ALL stride=1 canonicalization)
def pushLV (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.RV, d) :: rest => (.RV, d + k + 1) :: rest
  | L => (.RV, k) :: L

def pushL1n (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | L => (.R1, k) :: L

def pushL01 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R01, k)]
  | (t, d) :: rest =>
      match t with
      | .R01 =>
          match d, rest with
          | 0, (.R1, m + 2) :: tail =>
              let lv := pushLV 0 (match m with | 0 => tail | m' + 1 => (.R1, m') :: tail)
              match k with | 0 => lv | k' + 1 => (.R01, k') :: lv
          | _, _ => (.R01, d + k + 1) :: rest
      | .R1 =>
          match d, k with
          | m + 2, 1 => pushLV 0 (match m with | 0 => rest | m' + 1 => (.R1, m') :: rest)
          | m + 2, k' + 2 => (.R01, k') :: pushLV 0 (match m with | 0 => rest | m' + 1 => (.R1, m') :: rest)
          | _, _ => (.R01, k) :: (.R1, d) :: rest
      | .RV => (.R01, k) :: (.RV, d) :: rest
      | .R0 => (.R01, k) :: (.R0, d) :: rest

def pushL0 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (t, d) :: rest =>
      match t with
      | .R0 => (.R0, d + 1) :: rest
      | .R1 => match d with | 0 => pushL01 0 rest | d' + 1 => pushL01 0 ((.R1, d') :: rest)
      | .R01 => (.R0, 0) :: (.R01, d) :: rest
      | .RV => (.R0, 0) :: (.RV, d) :: rest

def pushL_101111 (L : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushL1n 0 (pushL0 (pushL1n 3 L))

def pushL_011 (L : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushL0 (pushL1n 1 L)

/-- Pops the leading `0` bit from `L` when `L` does NOT start with `.R1`. -/
def popL0_tail : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, 0) :: rest => rest
  | (.R0, d + 1) :: rest => (.R0, d) :: rest
  | (.R01, 0) :: rest => pushL1n 0 rest
  | (.R01, d + 1) :: rest => (.R1, 0) :: (.R01, d) :: rest
  | (.RV, 0) :: rest => pushL_101111 rest
  | (.RV, d + 1) :: rest => pushL_101111 ((.RV, d) :: rest)
  | (.R1, d) :: rest => (.R1, d) :: rest

def pushRW (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.LW, d) :: rest => (.LW, d + k + 1) :: rest
  | R => (.LW, k) :: R

def pushR1n (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | R => (.L1, k) :: R

def pushR0 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (t, d) :: rest =>
      match t with
      | .L0 =>
          match d, rest with
          | 0, (.L1, m + 4) :: tail =>
              pushRW 0 (match m with | 0 => tail | m' + 1 => (.L1, m') :: tail)
          | _, _ => (.L0, d + 1) :: rest
      | .LW => (.L0, 0) :: (.LW, d) :: rest
      | .L1 => (.L0, 0) :: (.L1, d) :: rest

def pushR110 (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushR1n 1 (pushR0 R)
def pushR001 (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushR0 (pushR0 (pushR1n 0 R))
def pushR0001 (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushR0 (pushR001 R)

def pushRFromLV (k : ℕ) (R : List (TokL × ℕ)) : List (TokL × ℕ) :=
  let r1 := pushR001 R
  let r2 := match k with | 0 => r1 | k' + 1 => pushRW k' r1
  pushR1n 3 r2

/-- Decrements a counter record or drops it if count is `0` (top-level helper to avoid tactic-mode `match` capture). -/
def decTok {Tok : Type*} (t : Tok) : ℕ → List (Tok × ℕ) → List (Tok × ℕ)
  | 0, rest => rest
  | d + 1, rest => (t, d) :: rest

def stepMacro323 (s : GLCState ListCounterMode TokR TokL) :
    Option (GLCState ListCounterMode TokR TokL) :=
  match s.mode with
  | .mBL =>
      match s.R with
      | [] => some ⟨.mAR, pushL1n 1 s.L, [(.L1, 1)]⟩
      | (.LW, d) :: rest => some ⟨.mBL, pushLV d s.L, rest⟩
      | (.L1, 0) :: _ => none
      | (.L1, d + 1) :: rest =>
          let k := (d + 2) / 2
          let nR := if (d + 2) % 2 == 0 then rest else (.L1, 0) :: rest
          some ⟨.mBL, pushL01 (k - 1) s.L, nR⟩
      | (.L0, 0) :: (.L1, 0) :: tail =>
          some ⟨.mAR, pushL1n 0 s.L, pushR110 tail⟩
      | (.L0, 0) :: (.L1, d1 + 1) :: tail =>
          match s.L with
          | (.R1, _) :: _ =>
              some ⟨.mAR, pushL1n 0 s.L, pushR110 ((.L1, d1) :: tail)⟩
          | _ =>
              some ⟨.mBL, pushL0 (pushL1n d1 (popL0_tail s.L)), (.L0, 0) :: (.L1, 0) :: tail⟩
      | (.L0, 0) :: (.LW, dw) :: tail =>
          let r2 := decTok .LW dw tail
          some ⟨.mAR, pushL1n 1 s.L, pushR110 (pushR1n 4 r2)⟩
      | (.L0, 1) :: (.L1, d1) :: tail =>
          let r2 := decTok .L1 d1 tail
          some ⟨.mBL, pushL1n 2 s.L, r2⟩
      | (.L0, 1) :: (.LW, dw) :: tail =>
          some ⟨.mAR, pushL1n 1 s.L, (.L1, 1) :: (.LW, dw) :: tail⟩
      | (.L0, d + 2) :: rest =>
          let r2 := decTok .L0 d rest
          some ⟨.mAR, pushL1n 1 s.L, pushR110 r2⟩
      | (.L0, _) :: _ => some s
  | .mAR =>
      match s.L with
      | [] => some ⟨.mBL, [], pushR0 s.R⟩
      | (.RV, d) :: rest => some ⟨.mAR, rest, pushRFromLV d s.R⟩
      | (.R1, 0) :: [] => some ⟨.mBL, [], s.R⟩
      | (.R1, 0) :: (.R0, d0) :: tail =>
          some ⟨.mBL, decTok .R0 d0 tail, s.R⟩
      | (.R1, 0) :: (.R01, d01) :: tail =>
          some ⟨.mBL, pushL1n 0 (decTok .R01 d01 tail), s.R⟩
      | (.R1, 0) :: (.RV, dv) :: tail =>
          some ⟨.mBL, pushL_101111 (decTok .RV dv tail), s.R⟩
      | (.R1, 0) :: _ => some s
      | (.R1, d + 1) :: rest =>
          let k := (d + 2) / 2
          let nL := if (d + 2) % 2 == 0 then rest else (.R1, 0) :: rest
          some ⟨.mAR, nL, pushR1n (2 * k - 1) s.R⟩
      | (.R01, d + 2) :: rest =>
          let tl := decTok .R01 d rest
          some ⟨.mBL, pushL1n 3 tl, s.R⟩
      | (.R01, 1) :: rest => some ⟨.mAR, pushL1n 0 rest, pushR001 s.R⟩
      | (.R01, 0) :: [] => some ⟨.mAR, [], pushR001 s.R⟩
      | (.R01, 0) :: (.R1, d1) :: tail =>
          let l2 := decTok .R1 d1 tail
          some ⟨.mBL, pushL0 l2, s.R⟩
      | (.R01, 0) :: (.RV, dv) :: tail =>
          let tl := decTok .RV dv tail
          some ⟨.mBL, pushL1n 3 tl, pushR001 s.R⟩
      | (.R01, 0) :: (.R0, d0) :: tail =>
          match d0 with
          | 0 => some ⟨.mAR, tail, pushR001 s.R⟩
          | 1 => some ⟨.mAR, (.R0, 0) :: tail, pushR001 s.R⟩
          | 2 => some ⟨.mAR, (.R0, 1) :: tail, pushR001 s.R⟩
          | d0' + 3 =>
              let tl := decTok .R0 d0' tail
              some ⟨.mBL, tl, pushR0001 s.R⟩
      | (.R01, 0) :: _ => some s
      | (.R0, d + 2) :: rest =>
          let tl := decTok .R0 d rest
          some ⟨.mBL, tl, pushR0 s.R⟩
      | (.R0, 1) :: (.R01, d01) :: tail =>
          let tl := decTok .R01 d01 tail
          some ⟨.mBL, pushL1n 0 tl, pushR0 s.R⟩
      | (.R0, 1) :: (.RV, dv) :: tail =>
          let tl := decTok .RV dv tail
          some ⟨.mBL, pushL_101111 tl, pushR0 s.R⟩
      | (.R0, 0) :: (.RV, dv) :: tail =>
          let tl := decTok .RV dv tail
          some ⟨.mBL, pushL_011 tl, pushR110 s.R⟩
      | (.R0, 0) :: (.R01, d01) :: tail =>
          match d01 with
          | 0 => some ⟨.mAR, tail, pushR110 s.R⟩
          | 1 => some ⟨.mAR, (.R01, 0) :: tail, pushR110 s.R⟩
          | 2 => some ⟨.mAR, (.R01, 1) :: tail, pushR110 s.R⟩
          | d01' + 3 =>
              let tl := decTok .R01 d01' tail
              some ⟨.mBL, pushL1n 3 tl, pushR110 s.R⟩
      | (.R0, _) :: _ => some s


-- ============================================================================
-- Section 2: Oriented Mode Decoding (`modeIsRight323`, `modePfxL323`, `modePfxR323`) & Tape Algebra
-- ============================================================================

def modeIsRight323 : ListCounterMode → Bool
  | .mBL => true
  | .mAR => false

def modePfxL323 : ListCounterMode → List (Fin 2)
  | .mBL => [1, 1]
  | .mAR => []

def modePfxR323 : ListCounterMode → List (Fin 2)
  | _ => []

def eval323 : GLCState ListCounterMode TokR TokL → Cfg (Fin 2) (Fin 6)
  | ⟨.mBL, L, R⟩ => (([1, 1] : List (Fin 2)) +> encCounterHalf specR L) {{0}}> encCounterHalf specL R
  | ⟨.mAR, L, R⟩ => encCounterHalf specR L <{{2}} encCounterHalf specL R

private theorem effCushion_11 (L : List (TokR × ℕ)) : glcEffCushionLen ([1, 1] : List (Fin 2)) L = 2 := by
  cases L <;> rfl

private theorem list_pow_one {α : Type*} (l : List α) : l ^ (1 : ℕ) = l := by
  change l ++ [] = l; exact List.append_nil l

private theorem list_pow_succ_left {α : Type*} (l : List α) (n : ℕ) :
    l ^ (n + 1) = l ++ (l ^ n) := rfl

private theorem list_pow_add {α : Type*} (l : List α) (m n : ℕ) :
    l ^ (m + n) = (l ^ m) ++ (l ^ n) := by
  induction m with
  | zero => change l ^ (0 + n) = [] ++ (l ^ n); simp
  | succ m ih => rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

private theorem list_pow_length {α : Type*} (l : List α) : ∀ n : ℕ, (l ^ n).length = l.length * n
  | 0 => by change ([] : List α).length = l.length * 0; simp
  | n + 1 => by rw [list_pow_succ_left, List.length_append, list_pow_length l n, Nat.mul_succ, Nat.add_comm]

private theorem list_pow_one_split (n : ℕ) :
    ([1] : List (Fin 2)) ^ n =
      (([1, 1] : List (Fin 2)) ^ (n / 2)) ++ (if n % 2 = 0 then [] else [1]) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | n + 2 =>
          have hsub := ih n (by omega)
          rw [show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 2) % 2 = n % 2 by omega]
          rw [list_pow_succ_left ([1, 1] : List (Fin 2)), List.append_assoc, ← hsub]
          rfl

private theorem append_assoc_lb (a b : List (Fin 2)) (s : ListBlank (Fin 2)) :
    (a ++ b) +> s = a +> (b +> s) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  apply ListBlank.ext; intro i; cases i <;> rfl

private theorem cons_inj_lb {a b : Fin 2} {x y : ListBlank (Fin 2)}
    (h : a >> x = b >> y) : a = b ∧ x = y := by
  constructor
  · have := congrArg ListBlank.head h; simpa [ListBlank.head_cons] using this
  · have := congrArg ListBlank.tail h; simpa [ListBlank.tail_cons] using this

private theorem listblank_cons_head_tail (t : ListBlank (Fin 2)) : t.head >> t.tail = t := by
  apply ListBlank.ext; intro i; cases i with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons]
  | succ i => simp [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem lb_eq_default_imp_replicate :
    ∀ (u : List (Fin 2)), u +> (default : ListBlank (Fin 2)) = default →
      u = List.replicate u.length (0 : Fin 2)
  | [], _ => rfl
  | a :: xs, h => by
      simp only [ListBlank.append] at h
      have h0 : a >> (xs +> default) = (0 : Fin 2) >> default := by rw [zero_cons_default_lb]; exact h
      obtain ⟨rfl, htl⟩ := cons_inj_lb h0
      have ih := lb_eq_default_imp_replicate xs htl
      simp only [List.length_cons, List.replicate_succ]; exact congrArg (0 :: ·) ih

private theorem lb_append_eq_default_iff :
    ∀ (u v : List (Fin 2)),
      u +> (default : ListBlank (Fin 2)) = v +> (default : ListBlank (Fin 2)) →
      (∃ k, u = v ++ List.replicate k (0 : Fin 2)) ∨
      (∃ k, v = u ++ List.replicate k (0 : Fin 2))
  | [], v, h => Or.inr ⟨v.length, by simpa using lb_eq_default_imp_replicate v h.symm⟩
  | u, [], h => Or.inl ⟨u.length, by simpa using lb_eq_default_imp_replicate u h⟩
  | a :: us, b :: vs, h => by
      simp only [ListBlank.append] at h
      obtain ⟨rfl, htl⟩ := cons_inj_lb h
      rcases lb_append_eq_default_iff us vs htl with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨k, by simp [hk]⟩
      · exact Or.inr ⟨k, by simp [hk]⟩

private theorem list_not_ends_zero_eq_of_lb_eq {u v : List (Fin 2)}
    (hu : u.getLast? ≠ some 0) (hv : v.getLast? ≠ some 0)
    (heq : u +> (default : ListBlank (Fin 2)) = v +> (default : ListBlank (Fin 2))) : u = v := by
  rcases lb_append_eq_default_iff u v heq with ⟨k, hk⟩ | ⟨k, hk⟩
  · cases k with
    | zero => simpa using hk
    | succ k =>
        exfalso; apply hu; rw [hk]
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_replicate]; simp
  · cases k with
    | zero => simpa using hk.symm
    | succ k =>
        exfalso; apply hv; rw [hk]
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_replicate]; simp

private def encListL : List (TokR × ℕ) → List (Fin 2)
  | [] => []
  | r :: rs => evalCounterRecord specR r ++ encListL rs

private def encListR : List (TokL × ℕ) → List (Fin 2)
  | [] => []
  | r :: rs => evalCounterRecord specL r ++ encListR rs

private theorem encCounterHalf_eq_encListL :
    ∀ L : List (TokR × ℕ), encCounterHalf specR L = encListL L +> (default : ListBlank (Fin 2))
  | [] => rfl
  | r :: rs => by simp only [encCounterHalf, encListL, append_assoc_lb, encCounterHalf_eq_encListL rs]

private theorem encCounterHalf_eq_encListR :
    ∀ R : List (TokL × ℕ), encCounterHalf specL R = encListR R +> (default : ListBlank (Fin 2))
  | [] => rfl
  | r :: rs => by simp only [encCounterHalf, encListR, append_assoc_lb, encCounterHalf_eq_encListR rs]

private theorem evalRecL_LV (d : ℕ) : evalCounterRecord specR (.RV, d) = ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1) := by simp [evalCounterRecord, specR]
private theorem evalRecL_L01 (d : ℕ) : evalCounterRecord specR (.R01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by simp [evalCounterRecord, specR]
private theorem evalRecL_L1 (d : ℕ) : evalCounterRecord specR (.R1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by simp [evalCounterRecord, specR]
private theorem evalRecL_L0 (d : ℕ) : evalCounterRecord specR (.R0, d) = ([0] : List (Fin 2)) ^ (d + 1) := by simp [evalCounterRecord, specR]

private theorem evalRecR_RW (d : ℕ) : evalCounterRecord specL (.LW, d) = ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1) := by simp [evalCounterRecord, specL]
private theorem evalRecR_R1 (d : ℕ) : evalCounterRecord specL (.L1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by simp [evalCounterRecord, specL]
private theorem evalRecR_R0 (d : ℕ) : evalCounterRecord specL (.L0, d) = ([0] : List (Fin 2)) ^ (d + 1) := by simp [evalCounterRecord, specL]

private theorem recLenL_LV (d : ℕ) : recordBitLen specR (.RV, d) = 7 * (d + 1) := by simp [recordBitLen, evalRecL_LV, list_pow_length]
private theorem recLenL_L01 (d : ℕ) : recordBitLen specR (.R01, d) = 2 * (d + 1) := by simp [recordBitLen, evalRecL_L01, list_pow_length]
private theorem recLenL_L1 (d : ℕ) : recordBitLen specR (.R1, d) = d + 1 := by simp [recordBitLen, evalRecL_L1, list_pow_length]
private theorem recLenL_L0 (d : ℕ) : recordBitLen specR (.R0, d) = d + 1 := by simp [recordBitLen, evalRecL_L0, list_pow_length]

private theorem recLenR_RW (d : ℕ) : recordBitLen specL (.LW, d) = 7 * (d + 1) := by simp [recordBitLen, evalRecR_RW, list_pow_length]
private theorem recLenR_R1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by simp [recordBitLen, evalRecR_R1, list_pow_length]
private theorem recLenR_R0 (d : ℕ) : recordBitLen specL (.L0, d) = d + 1 := by simp [recordBitLen, evalRecR_R0, list_pow_length]

private theorem stackBitLen_append {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) :
    ∀ u v : List (Tok × ℕ), stackRecordBitLen spec (u ++ v) = stackRecordBitLen spec u + stackRecordBitLen spec v
  | [], v => by simp [stackRecordBitLen]
  | r :: us, v => by simp [stackRecordBitLen, stackBitLen_append spec us v, Nat.add_assoc]

-- ============================================================================
-- Section 3: Validity Preservation, Encoding Soundness & Global Injectivity
-- ============================================================================

private theorem validL_tail {f : TokR × ℕ} {Ls : List (TokR × ℕ)} (h : validL (f :: Ls) = true) :
    validL Ls = true := by
  rcases f with ⟨t, d⟩
  cases t <;> simp only [validL, Bool.and_eq_true] at h <;> exact h.2

private theorem validR_tail {f : TokL × ℕ} {Rs : List (TokL × ℕ)} (h : validR (f :: Rs) = true) :
    validR Rs = true := by
  rcases f with ⟨t, d⟩
  cases t <;> simp only [validR, Bool.and_eq_true] at h <;> exact h.2

private theorem validL_pushLV (k : ℕ) {L : List (TokR × ℕ)} (h : validL L = true) :
    validL (pushLV k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simpa [pushLV, validL] using h

private theorem validL_pushL1n (k : ℕ) {L : List (TokR × ℕ)} (h : validL L = true) :
    validL (pushL1n k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simpa [pushL1n, validL] using h

private theorem pushLV_head_is_LV (k : ℕ) (L : List (TokR × ℕ)) :
    ∃ d rest, pushLV k L = (.RV, d) :: rest := by
  cases L with
  | nil => exact ⟨k, [], rfl⟩
  | cons f rs =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV => exact ⟨d + k + 1, rs, rfl⟩
      | R01 => exact ⟨k, (.R01, d) :: rs, rfl⟩
      | R1 => exact ⟨k, (.R1, d) :: rs, rfl⟩
      | R0 => exact ⟨k, (.R0, d) :: rs, rfl⟩

private theorem validL_pushL01 (k : ℕ) {L : List (TokR × ℕ)} (h : validL L = true) :
    validL (pushL01 k L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV => simpa [pushL01, validL] using h
      | R0 => simpa [pushL01, validL] using h
      | R1 =>
          match d with
          | 0 => simpa [pushL01, validL] using h
          | 1 => simpa [pushL01, validL] using h
          | m + 2 =>
              match k with
              | 0 => simpa [pushL01, validL] using h
              | 1 =>
                  cases m with
                  | zero => exact validL_pushLV 0 (validL_tail h)
                  | succ m' =>
                      have ht : validL ((.R1, m') :: rest) = true := by
                        simp only [validL] at h ⊢; exact h
                      exact validL_pushLV 0 ht
              | k' + 2 =>
                  cases m with
                  | zero =>
                      have hlv : validL (pushLV 0 rest) = true := validL_pushLV 0 (validL_tail h)
                      obtain ⟨dv, restv, hres⟩ := pushLV_head_is_LV 0 rest
                      simp only [pushL01]; rw [hres] at hlv ⊢; simpa [validL] using hlv
                  | succ m' =>
                      have ht : validL ((.R1, m') :: rest) = true := by simp only [validL] at h ⊢; exact h
                      have hlv : validL (pushLV 0 ((.R1, m') :: rest)) = true := validL_pushLV 0 ht
                      obtain ⟨dv, restv, hres⟩ := pushLV_head_is_LV 0 ((.R1, m') :: rest)
                      simp only [pushL01]; rw [hres] at hlv ⊢; simpa [validL] using hlv
      | R01 =>
          cases d with
          | zero =>
              cases rest with
              | nil => rfl
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R01 => simp [validL] at h
                  | RV | R0 => simpa [pushL01, validL] using h
                  | R1 =>
                      match dg with
                      | 0 => simpa [pushL01, validL] using h
                      | 1 => simpa [pushL01, validL] using h
                      | m + 2 =>
                          have h1 := validL_tail h
                          cases m with
                          | zero =>
                              have hlv : validL (pushLV 0 tail) = true := validL_pushLV 0 (validL_tail h1)
                              cases k with
                              | zero => simpa [pushL01] using hlv
                              | succ k' =>
                                  obtain ⟨dv, tailv, hres⟩ := pushLV_head_is_LV 0 tail
                                  simp only [pushL01]; rw [hres] at hlv ⊢; simpa [validL] using hlv
                          | succ m' =>
                              have ht : validL ((.R1, m') :: tail) = true := by simp only [validL] at h1 ⊢; exact h1
                              have hlv : validL (pushLV 0 ((.R1, m') :: tail)) = true := validL_pushLV 0 ht
                              cases k with
                              | zero => simpa [pushL01] using hlv
                              | succ k' =>
                                  obtain ⟨dv, tailv, hres⟩ := pushLV_head_is_LV 0 ((.R1, m') :: tail)
                                  simp only [pushL01]; rw [hres] at hlv ⊢; simpa [validL] using hlv
          | succ d' =>
              cases rest with
              | nil => rfl
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R01 => simp [validL] at h
                  | RV | R0 => simpa [pushL01, validL] using h
                  | R1 =>
                      simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h
                      have hlt : dg < 2 := by omega
                      simp only [pushL01, validL, Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨Or.inr hlt, h.2⟩

private theorem validL_pushL0 {L : List (TokR × ℕ)} (h : validL L = true) :
    validL (pushL0 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => simpa [pushL0, validL] using h
      | R01 => simpa [pushL0, validL] using h
      | RV => simpa [pushL0, validL] using h
      | R1 =>
          cases d with
          | zero => exact validL_pushL01 0 (validL_tail h)
          | succ d' =>
              have ht : validL ((.R1, d') :: rest) = true := by simp only [validL] at h ⊢; exact h
              exact validL_pushL01 0 ht

private theorem validL_pushL_101111 {L : List (TokR × ℕ)} (h : validL L = true) :
    validL (pushL_101111 L) = true :=
  validL_pushL1n 0 (validL_pushL0 (validL_pushL1n 3 h))

private theorem validL_pushL_011 {L : List (TokR × ℕ)} (h : validL L = true) :
    validL (pushL_011 L) = true :=
  validL_pushL0 (validL_pushL1n 1 h)

private theorem validL_dec_L0 {d : ℕ} {rest : List (TokR × ℕ)} (h : validL ((.R0, d + 1) :: rest) = true) :
    validL ((.R0, d) :: rest) = true := by
  simp only [validL] at h ⊢; exact h

private theorem validL_dec_L01 {d : ℕ} {rest : List (TokR × ℕ)} (h : validL ((.R01, d + 1) :: rest) = true) :
    validL ((.R01, d) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons g tail =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | RV | R0 => simpa [validL] using h
      | R01 => simp [validL] at h
      | R1 =>
          simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          rcases h with ⟨hd | hm, ht⟩
          · omega
          · exact ⟨Or.inr hm, ht⟩

private theorem validL_popL0_tail {L : List (TokR × ℕ)} (h : validL L = true) :
    validL (popL0_tail L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact h
      | R0 =>
          cases d with
          | zero => exact validL_tail h
          | succ d' => exact validL_dec_L0 h
      | R01 =>
          cases d with
          | zero => exact validL_pushL1n 0 (validL_tail h)
          | succ d' =>
              have hd := validL_dec_L01 h
              simpa [popL0_tail, validL] using hd
      | RV =>
          cases d with
          | zero => exact validL_pushL_101111 (validL_tail h)
          | succ d' =>
              have hd : validL ((.RV, d') :: rest) = true := by simp only [validL] at h ⊢; exact h
              exact validL_pushL_101111 hd

private theorem validR_pushRW (k : ℕ) {R : List (TokL × ℕ)} (h : validR R = true) :
    validR (pushRW k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simpa [pushRW, validR] using h

private theorem validR_pushR1n (k : ℕ) {R : List (TokL × ℕ)} (h : validR R = true) :
    validR (pushR1n k R) = true := by
  cases R with
  | nil => rfl
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simpa [pushR1n, validR] using h

private theorem validR_pushR0 {R : List (TokL × ℕ)} (h : validR R = true) :
    validR (pushR0 R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW => simpa [pushR0, validR] using h
      | L1 => simpa [pushR0, validR] using h
      | L0 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp [validR] at h
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L0 => simp [validR] at h
                  | LW => simpa [pushR0, validR] using h
                  | L1 =>
                      match dg with
                      | 0 => simpa [pushR0, validR] using h
                      | 1 => simpa [pushR0, validR] using h
                      | 2 => simpa [pushR0, validR] using h
                      | 3 => simpa [pushR0, validR] using h
                      | m + 4 =>
                          have h1 := validR_tail h
                          cases m with
                          | zero => exact validR_pushRW 0 (validR_tail h1)
                          | succ m' =>
                              have ht : validR ((.L1, m') :: tail) = true := by simp only [validR] at h1 ⊢; exact h1
                              exact validR_pushRW 0 ht
          | succ d' =>
              cases rest with
              | nil => simp [validR] at h
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L0 => simp [validR] at h
                  | LW => simpa [pushR0, validR] using h
                  | L1 =>
                      simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                      have hlt : dg < 4 := by omega
                      simp only [pushR0, validR, List.isEmpty_cons, Bool.not_false, Bool.true_and,
                        Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨Or.inr hlt, h.2⟩

private theorem validR_pushR110 {R : List (TokL × ℕ)} (h : validR R = true) : validR (pushR110 R) = true :=
  validR_pushR1n 1 (validR_pushR0 h)
private theorem validR_pushR001 {R : List (TokL × ℕ)} (h : validR R = true) : validR (pushR001 R) = true :=
  validR_pushR0 (validR_pushR0 (validR_pushR1n 0 h))
private theorem validR_pushR0001 {R : List (TokL × ℕ)} (h : validR R = true) : validR (pushR0001 R) = true :=
  validR_pushR0 (validR_pushR001 h)
private theorem validR_pushRFromLV (k : ℕ) {R : List (TokL × ℕ)} (h : validR R = true) : validR (pushRFromLV k R) = true := by
  unfold pushRFromLV
  cases k with
  | zero => exact validR_pushR1n 3 (validR_pushR001 h)
  | succ k' => exact validR_pushR1n 3 (validR_pushRW k' (validR_pushR001 h))

-- Encoding soundness (`encCounterHalf` / `ListBlank`)
private theorem encL_pushLV (k : ℕ) (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushLV k L) =
      (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR L := by
  cases L with
  | nil => simp [pushLV, encCounterHalf, evalRecL_LV]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV =>
          simp only [pushLV, encCounterHalf, evalRecL_LV]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | R01 | R1 | R0 => simp [pushLV, encCounterHalf, evalRecL_LV]

private theorem encL_pushL1n (k : ℕ) (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushL1n k L) = (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR L := by
  cases L with
  | nil => simp [pushL1n, encCounterHalf, evalRecL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [pushL1n, encCounterHalf, evalRecL_L1]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | RV | R01 | R0 => simp [pushL1n, encCounterHalf, evalRecL_L1]

private theorem encL_pushL01 (k : ℕ) (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushL01 k L) = (([0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR L := by
  cases L with
  | nil => simp [pushL01, encCounterHalf, evalRecL_L01]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV | R0 => simp [pushL01, encCounterHalf, evalRecL_L01]
      | R01 =>
          cases d with
          | succ d' =>
              simp only [pushL01, encCounterHalf, evalRecL_L01]
              rw [show (d' + 1) + k + 1 + 1 = (k + 1) + (d' + 1 + 1) by omega, list_pow_add, append_assoc_lb]
          | zero =>
              cases rest with
              | nil =>
                  simp only [pushL01, encCounterHalf, evalRecL_L01]
                  rw [show 0 + k + 1 = (k + 1) + 0 by omega, show k + 1 + 1 = (k + 1) + 1 by omega, list_pow_add, append_assoc_lb]
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | RV | R01 | R0 =>
                      simp only [pushL01, encCounterHalf, evalRecL_L01]
                      rw [show 0 + k + 1 + 1 = (k + 1) + 1 by omega, list_pow_add, append_assoc_lb]
                  | R1 =>
                      match dg with
                      | 0 | 1 =>
                          simp only [pushL01, encCounterHalf, evalRecL_L01]
                          rw [show 0 + k + 1 + 1 = (k + 1) + 1 by omega, list_pow_add, append_assoc_lb]
                      | m + 2 =>
                          have hmerge : (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ 1) +>
                              encCounterHalf specR (match m with | 0 => tail | m' + 1 => (.R1, m') :: tail) =
                              [0, 1] +> [0, 1] +> (([1] : List (Fin 2)) ^ (m + 3)) +> encCounterHalf specR tail := by
                            cases m with
                            | zero => simp [list_pow_one, ListBlank.append]; rfl
                            | succ m' =>
                                simp only [list_pow_one, encCounterHalf, evalRecL_L1]
                                rw [show ([1] : List (Fin 2)) ^ (m' + 1 + 3) = [1, 1, 1] ++ ([1] : List (Fin 2)) ^ (m' + 1) by
                                  have h3 : ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] := rfl
                                  have := list_pow_add ([1] : List (Fin 2)) 3 (m' + 1)
                                  rw [h3, show 3 + (m' + 1) = m' + 1 + 3 by omega] at this; exact this]
                                rw [append_assoc_lb]
                                rfl
                          cases k with
                          | zero =>
                              simp only [pushL01, encL_pushLV, Nat.zero_add, encCounterHalf, evalRecL_L01, evalRecL_L1]
                              simpa [list_pow_one] using hmerge
                          | succ k' =>
                              simp only [pushL01, encCounterHalf, evalRecL_L01, evalRecL_L1, encL_pushLV, Nat.zero_add]
                              rw [hmerge]
                              rw [show ([0, 1] : List (Fin 2)) ^ (k' + 1 + 1) = (([0, 1] : List (Fin 2)) ^ (k' + 1)) ++ [0, 1] by
                                simpa [list_pow_one] using list_pow_add ([0, 1] : List (Fin 2)) (k' + 1) 1]
                              rw [append_assoc_lb, list_pow_one]
      | R1 =>
          match d with
          | 0 | 1 => simp [pushL01, encCounterHalf, evalRecL_L01]
          | m + 2 =>
              have hmerge : (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ 1) +>
                  encCounterHalf specR (match m with | 0 => rest | m' + 1 => (.R1, m') :: rest) =
                  ([0, 1] : List (Fin 2)) ^ 2 +> (([1] : List (Fin 2)) ^ (m + 3)) +> encCounterHalf specR rest := by
                cases m with
                | zero => simp [list_pow_one, ListBlank.append]; rfl
                | succ m' =>
                    simp only [list_pow_one, encCounterHalf, evalRecL_L1]
                    rw [show ([1] : List (Fin 2)) ^ (m' + 1 + 3) = [1, 1, 1] ++ ([1] : List (Fin 2)) ^ (m' + 1) by
                      have h3 : ([1] : List (Fin 2)) ^ 3 = [1, 1, 1] := rfl
                      have := list_pow_add ([1] : List (Fin 2)) 3 (m' + 1)
                      rw [h3, show 3 + (m' + 1) = m' + 1 + 3 by omega] at this; exact this]
                    rw [append_assoc_lb]
                    rfl
              match k with
              | 0 => simp [pushL01, encCounterHalf, evalRecL_L01]
              | 1 =>
                  simp only [pushL01, encL_pushLV, Nat.zero_add, encCounterHalf, evalRecL_L1]
                  exact hmerge
              | k' + 2 =>
                  simp only [pushL01, encCounterHalf, evalRecL_L01, evalRecL_L1, encL_pushLV, Nat.zero_add]
                  rw [hmerge]
                  rw [show ([0, 1] : List (Fin 2)) ^ (k' + 2 + 1) = (([0, 1] : List (Fin 2)) ^ (k' + 1)) ++ ([0, 1] : List (Fin 2)) ^ 2 by
                    simpa using list_pow_add ([0, 1] : List (Fin 2)) (k' + 1) 2]
                  rw [append_assoc_lb]

private theorem encL_pushL0 (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushL0 L) = (0 : Fin 2) >> encCounterHalf specR L := by
  cases L with
  | nil => simp [pushL0, encCounterHalf, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          simp only [pushL0, encCounterHalf, evalRecL_L0]
          rw [list_pow_succ_left ([0] : List (Fin 2)) (d + 1), append_assoc_lb]; rfl
      | R01 | RV => simp [pushL0, encCounterHalf, evalRecL_L0, list_pow_one, ListBlank.append]
      | R1 =>
          cases d with
          | zero =>
              simp only [pushL0, encL_pushL01, Nat.zero_add, list_pow_one, encCounterHalf, evalRecL_L1]
              rfl
          | succ d' =>
              simp only [pushL0, encL_pushL01, Nat.zero_add, list_pow_one, encCounterHalf, evalRecL_L1]
              rw [list_pow_succ_left ([1] : List (Fin 2)) (d' + 1), append_assoc_lb]; rfl

private theorem encL_pushL_101111 (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushL_101111 L) =
      ([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> encCounterHalf specR L := by
  simp only [pushL_101111, encL_pushL1n, encL_pushL0]; rfl

private theorem encL_pushL_011 (L : List (TokR × ℕ)) :
    encCounterHalf specR (pushL_011 L) =
      ([0, 1, 1] : List (Fin 2)) +> encCounterHalf specR L := by
  simp only [pushL_011, encL_pushL0, encL_pushL1n]; rfl

private theorem encL_popL0_tail {L : List (TokR × ℕ)} (hne : ∀ m r, L ≠ (.R1, m) :: r) :
    encCounterHalf specR L = (0 : Fin 2) >> encCounterHalf specR (popL0_tail L) := by
  cases L with
  | nil => exact zero_cons_default_lb.symm
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (hne d rest)
      | R0 =>
          cases d with
          | zero => rfl
          | succ d' =>
              simp only [popL0_tail, encCounterHalf, evalRecL_L0]
              rw [list_pow_succ_left ([0] : List (Fin 2)) (d' + 1), append_assoc_lb]; rfl
      | R01 =>
          cases d with
          | zero =>
              simp only [popL0_tail, encL_pushL1n, encCounterHalf, evalRecL_L01, list_pow_one]; rfl
          | succ d' =>
              simp only [popL0_tail, encCounterHalf, evalRecL_L01, evalRecL_L1, list_pow_one]
              rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d' + 1), append_assoc_lb]; rfl
      | RV =>
          cases d with
          | zero =>
              simp only [popL0_tail, encL_pushL_101111, encCounterHalf, evalRecL_LV, list_pow_one]; rfl
          | succ d' =>
              simp only [popL0_tail, encL_pushL_101111, encCounterHalf, evalRecL_LV]
              rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (d' + 1), append_assoc_lb]; rfl

private theorem encR_pushRW (k : ℕ) (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushRW k R) =
      (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL R := by
  cases R with
  | nil => simp [pushRW, encCounterHalf, evalRecR_RW]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW =>
          simp only [pushRW, encCounterHalf, evalRecR_RW]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | L1 | L0 => simp [pushRW, encCounterHalf, evalRecR_RW]

private theorem encR_pushR1n (k : ℕ) (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushR1n k R) = (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL R := by
  cases R with
  | nil => simp [pushR1n, encCounterHalf, evalRecR_R1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          simp only [pushR1n, encCounterHalf, evalRecR_R1]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | LW | L0 => simp [pushR1n, encCounterHalf, evalRecR_R1]

private theorem encR_pushR0 (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushR0 R) = (0 : Fin 2) >> encCounterHalf specL R := by
  cases R with
  | nil => simp [pushR0, encCounterHalf, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW | L1 => simp [pushR0, encCounterHalf, evalRecR_R0, list_pow_one, ListBlank.append]
      | L0 =>
          cases d with
          | succ d' =>
              simp only [pushR0, encCounterHalf, evalRecR_R0]
              rw [list_pow_succ_left ([0] : List (Fin 2)) (d' + 2), append_assoc_lb]; rfl
          | zero =>
              cases rest with
              | nil => simp [pushR0, encCounterHalf, evalRecR_R0, zeros_append_default, pow_succ_list, pow_zero_list]
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | LW | L0 => simp [pushR0, encCounterHalf, evalRecR_R0, zeros_append_default, pow_succ_list, pow_zero_list]
                  | L1 =>
                      match dg with
                      | 0 | 1 | 2 | 3 => simp [pushR0, encCounterHalf, evalRecR_R0, zeros_append_default, pow_succ_list, pow_zero_list]
                      | m + 4 =>
                          cases m with
                          | zero =>
                              simp only [pushR0, encR_pushRW, Nat.zero_add, list_pow_one, encCounterHalf, evalRecR_R0, evalRecR_R1]; rfl
                          | succ m' =>
                              simp only [pushR0, encR_pushRW, Nat.zero_add, list_pow_one, encCounterHalf, evalRecR_R0, evalRecR_R1]
                              rw [show ([1] : List (Fin 2)) ^ (m' + 1 + 5) = [1, 1, 1, 1, 1] ++ ([1] : List (Fin 2)) ^ (m' + 1) by
                                have h5 : ([1] : List (Fin 2)) ^ 5 = [1, 1, 1, 1, 1] := rfl
                                have := list_pow_add ([1] : List (Fin 2)) 5 (m' + 1)
                                rw [h5, show 5 + (m' + 1) = m' + 1 + 5 by omega] at this; exact this]
                              rw [append_assoc_lb]; rfl

private theorem encR_pushR110 (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushR110 R) = ([1, 1, 0] : List (Fin 2)) +> encCounterHalf specL R := by
  simp only [pushR110, encR_pushR1n, encR_pushR0]; rfl

private theorem encR_pushR001 (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushR001 R) = ([0, 0, 1] : List (Fin 2)) +> encCounterHalf specL R := by
  simp only [pushR001, encR_pushR0, encR_pushR1n, list_pow_one]; rfl

private theorem encR_pushR0001 (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushR0001 R) = ([0, 0, 0, 1] : List (Fin 2)) +> encCounterHalf specL R := by
  simp only [pushR0001, encR_pushR0, encR_pushR001]; rfl

private theorem encR_pushRFromLV (k : ℕ) (R : List (TokL × ℕ)) :
    encCounterHalf specL (pushRFromLV k R) =
      ([1, 1, 1, 1] : List (Fin 2)) +>
        ((([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +>
          (([0, 0, 1] : List (Fin 2)) +> encCounterHalf specL R)) := by
  unfold pushRFromLV
  cases k with
  | zero => simp only [encR_pushR1n, encR_pushR001]; rfl
  | succ k' => simp only [encR_pushR1n, encR_pushRW, encR_pushR001]; rfl

-- Anchoredness, MergedCounterSide (incl NoAdjStride0), and Fold-Inverse Injectivity
private theorem list_pow_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) (n : ℕ) : l ^ (n + 1) ≠ [] := by
  rw [list_pow_succ_left]; simp [hl]

private theorem list_pow_getLast_one {l : List (Fin 2)} (hl : l.getLast? = some 1) :
    ∀ n : ℕ, (l ^ (n + 1)).getLast? = some 1
  | 0 => by simpa [list_pow_one] using hl
  | n + 1 => by
      rw [list_pow_succ_left, List.getLast?_append_of_ne_nil _ (list_pow_ne_nil (by intro h; simp [h] at hl) n)]
      exact list_pow_getLast_one hl n

private theorem encListL_not_ends_zero :
    ∀ {L : List (TokR × ℕ)}, validL L = true → (encListL L).getLast? ≠ some 0
  | [], _ => by simp [encListL]
  | [(.RV, d)], _ => by
      have : (encListL [(.RV, d)]).getLast? = some 1 := by
        simp only [encListL, List.append_nil, evalRecL_LV]; exact list_pow_getLast_one (by decide) d
      simp [this]
  | [(.R01, d)], _ => by
      have : (encListL [(.R01, d)]).getLast? = some 1 := by
        simp only [encListL, List.append_nil, evalRecL_L01]; exact list_pow_getLast_one (by decide) d
      simp [this]
  | [(.R1, d)], _ => by
      have : (encListL [(.R1, d)]).getLast? = some 1 := by
        simp only [encListL, List.append_nil, evalRecL_L1]; exact list_pow_getLast_one (by decide) d
      simp [this]
  | [(.R0, _)], h => by simp [validL] at h
  | r :: r₂ :: rs, h => by
      have htl := encListL_not_ends_zero (validL_tail h)
      have hne : encListL (r₂ :: rs) ≠ [] := by
        rcases r₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [encListL, evalCounterRecord, specR, list_pow_succ_left]
      change (evalCounterRecord specR r ++ encListL (r₂ :: rs)).getLast? ≠ some 0
      rw [List.getLast?_append_of_ne_nil _ hne]; exact htl

private theorem encListR_not_ends_zero :
    ∀ {R : List (TokL × ℕ)}, validR R = true → (encListR R).getLast? ≠ some 0
  | [], _ => by simp [encListR]
  | [(.LW, d)], _ => by
      have : (encListR [(.LW, d)]).getLast? = some 1 := by
        simp only [encListR, List.append_nil, evalRecR_RW]; exact list_pow_getLast_one (by decide) d
      simp [this]
  | [(.L1, d)], _ => by
      have : (encListR [(.L1, d)]).getLast? = some 1 := by
        simp only [encListR, List.append_nil, evalRecR_R1]; exact list_pow_getLast_one (by decide) d
      simp [this]
  | [(.L0, _)], h => by simp [validR] at h
  | r :: r₂ :: rs, h => by
      have htl := encListR_not_ends_zero (validR_tail h)
      have hne : encListR (r₂ :: rs) ≠ [] := by
        rcases r₂ with ⟨t₂, d₂⟩; cases t₂ <;> simp [encListR, evalCounterRecord, specL, list_pow_succ_left]
      change (evalCounterRecord specL r ++ encListR (r₂ :: rs)).getLast? ≠ some 0
      rw [List.getLast?_append_of_ne_nil _ hne]; exact htl

private def pushLBit (b : Fin 2) (L : List (TokR × ℕ)) : List (TokR × ℕ) :=
  if b = 0 then pushL0 L else pushL1n 0 L

private def pushRBit (b : Fin 2) (R : List (TokL × ℕ)) : List (TokL × ℕ) :=
  if b = 0 then pushR0 R else pushR1n 0 R

private theorem foldr_pushLBit_ones :
    ∀ (d : ℕ) (L : List (TokR × ℕ)),
      List.foldr pushLBit L (([1] : List (Fin 2)) ^ (d + 1)) = pushL1n d L
  | 0, L => rfl
  | d + 1, L => by
      rw [list_pow_succ_left, List.foldr_append, foldr_pushLBit_ones d L]
      cases L with
      | nil => simp [pushLBit, pushL1n]
      | cons f rest => rcases f with ⟨t, d'⟩; cases t <;> simp [pushLBit, pushL1n] <;> omega

private theorem foldr_pushLBit_zeros :
    ∀ (d : ℕ) {L : List (TokR × ℕ)}, L ≠ [] → (∀ m r, L ≠ (.R1, m) :: r) → (∀ m r, L ≠ (.R0, m) :: r) →
      List.foldr pushLBit L (([0] : List (Fin 2)) ^ (d + 1)) = (.R0, d) :: L
  | 0, [], hne, _, _ => absurd rfl hne
  | 0, (t, d') :: rest, _, h1, h0 => by
      cases t with
      | R1 => exact absurd rfl (h1 d' rest)
      | R0 => exact absurd rfl (h0 d' rest)
      | RV | R01 => rfl
  | d + 1, L, hne, h1, h0 => by
      rw [list_pow_succ_left, List.foldr_append, foldr_pushLBit_zeros d hne h1 h0]; rfl

private theorem foldr_pushLBit_01_step (L : List (TokR × ℕ)) :
    List.foldr pushLBit L ([0, 1] : List (Fin 2)) = pushL01 0 L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV | R0 => rfl
      | R1 =>
          simp only [List.foldr, pushLBit, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, pushL1n, pushL0]
      | R01 => rfl

private theorem foldr_pushLBit_pow01 :
    ∀ (d : ℕ) {L : List (TokR × ℕ)}, validL L = true →
      (∀ m r, L ≠ (.R01, m) :: r) →
      (∀ m r, L = (.R1, m) :: r → d = 0 ∨ m < 2) →
      List.foldr pushLBit L (([0, 1] : List (Fin 2)) ^ (d + 1)) = (.R01, d) :: L
  | 0, L, _, h01, _ => by
      rw [list_pow_one, foldr_pushLBit_01_step]
      cases L with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, dg⟩
          cases t with
          | R01 => exact absurd rfl (h01 dg rest)
          | RV | R0 => rfl
          | R1 => match dg with | 0 | 1 | _ + 2 => rfl
  | d + 1, L, h, h01, h1 => by
      rw [list_pow_succ_left, List.foldr_append]
      have h1' : ∀ m r, L = (.R1, m) :: r → d = 0 ∨ m < 2 := by
        intro m r hEq; rcases h1 m r hEq with h0 | hm; cases h0; exact Or.inr hm
      rw [foldr_pushLBit_pow01 d h h01 h1', foldr_pushLBit_01_step]
      cases d with
      | zero =>
          cases L with
          | nil => rfl
          | cons f rest =>
              rcases f with ⟨t, dg⟩
              cases t with
              | RV | R0 | R01 => rfl
              | R1 =>
                  have hlt : dg < 2 := by rcases h1 dg rest rfl with h0 | hm; cases h0; exact hm
                  match dg with | 0 | 1 => rfl | _ + 2 => omega
      | succ d' => rfl

private theorem foldr_pushLBit_wordV (L : List (TokR × ℕ)) :
    List.foldr pushLBit L ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) = pushLV 0 L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV | R01 | R0 => rfl
      | R1 =>
          simp only [List.foldr, pushLBit, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            pushL1n, pushL0, pushL01, pushLV]

private theorem foldr_pushLBit_powV :
    ∀ (d : ℕ) (L : List (TokR × ℕ)),
      List.foldr pushLBit L (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) = pushLV d L
  | 0, L => by simpa [list_pow_one] using foldr_pushLBit_wordV L
  | d + 1, L => by
      rw [list_pow_succ_left, List.foldr_append, foldr_pushLBit_powV d L, foldr_pushLBit_wordV]
      cases L with
      | nil => simp [pushLV]; try omega
      | cons f rest => rcases f with ⟨t, d'⟩; cases t <;> simp [pushLV] <;> try omega

private theorem foldr_pushLBit_encListL :
    ∀ {L : List (TokR × ℕ)}, validL L = true → List.foldr pushLBit [] (encListL L) = L
  | [], _ => rfl
  | (t, d) :: rest, h => by
      have htail := validL_tail h
      have ih := foldr_pushLBit_encListL htail
      simp only [encListL, List.foldr_append, ih]
      cases t with
      | RV =>
          rw [evalRecL_LV, foldr_pushLBit_powV]
          cases rest with
          | nil => rfl
          | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with | RV => simp [validL] at h | _ => rfl
      | R1 =>
          rw [evalRecL_L1, foldr_pushLBit_ones]
          cases rest with
          | nil => rfl
          | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with | R1 => simp [validL] at h | _ => rfl
      | R01 =>
          rw [evalRecL_L01]
          apply foldr_pushLBit_pow01 d htail
          · intro m r hEq; subst hEq; simp [validL] at h
          · intro m r hEq; subst hEq; simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
      | R0 =>
          rw [evalRecL_L0]
          apply foldr_pushLBit_zeros d
          · intro hEq; subst hEq; simp [validL] at h
          · intro m r hEq; subst hEq; simp [validL] at h
          · intro m r hEq; subst hEq; simp [validL] at h

private theorem foldr_pushRBit_ones :
    ∀ (d : ℕ) (R : List (TokL × ℕ)),
      List.foldr pushRBit R (([1] : List (Fin 2)) ^ (d + 1)) = pushR1n d R
  | 0, R => rfl
  | d + 1, R => by
      rw [list_pow_succ_left, List.foldr_append, foldr_pushRBit_ones d R]
      cases R with
      | nil => simp [pushRBit, pushR1n]
      | cons f rest => rcases f with ⟨t, d'⟩; cases t <;> simp [pushRBit, pushR1n] <;> omega

private theorem foldr_pushRBit_zeros :
    ∀ (d : ℕ) {R : List (TokL × ℕ)}, R ≠ [] → (∀ m r, R ≠ (.L0, m) :: r) →
      (∀ m r, R = (.L1, m) :: r → d = 0 ∨ m < 4) →
      List.foldr pushRBit R (([0] : List (Fin 2)) ^ (d + 1)) = (.L0, d) :: R
  | 0, [], hne, _, _ => absurd rfl hne
  | 0, (t, d') :: rest, _, h0, _ => by
      cases t with
      | L0 => exact absurd rfl (h0 d' rest)
      | LW | L1 => rfl
  | d + 1, R, hne, h0, h1 => by
      rw [list_pow_succ_left, List.foldr_append]
      have h1' : ∀ m r, R = (.L1, m) :: r → d = 0 ∨ m < 4 := by
        intro m r hEq; rcases h1 m r hEq with hc | hm; cases hc; exact Or.inr hm
      rw [foldr_pushRBit_zeros d hne h0 h1']
      cases d with
      | zero =>
          cases R with
          | nil => exact absurd rfl hne
          | cons f rest =>
              rcases f with ⟨t, dg⟩
              cases t with
              | LW | L0 => rfl
              | L1 =>
                  have hlt : dg < 4 := by rcases h1 dg rest rfl with hc | hm; cases hc; exact hm
                  match dg with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | succ _ => rfl

private theorem foldr_pushRBit_wordW (R : List (TokL × ℕ)) :
    List.foldr pushRBit R ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) = pushRW 0 R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW | L0 => rfl
      | L1 =>
          simp only [List.foldr, pushRBit, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            pushR1n, pushR0, pushRW]

private theorem foldr_pushRBit_powW :
    ∀ (d : ℕ) (R : List (TokL × ℕ)),
      List.foldr pushRBit R (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) = pushRW d R
  | 0, R => by simpa [list_pow_one] using foldr_pushRBit_wordW R
  | d + 1, R => by
      rw [list_pow_succ_left, List.foldr_append, foldr_pushRBit_powW d R, foldr_pushRBit_wordW]
      cases R with
      | nil => simp [pushRW]; try omega
      | cons f rest => rcases f with ⟨t, d'⟩; cases t <;> simp [pushRW] <;> try omega

private theorem foldr_pushRBit_encListR :
    ∀ {R : List (TokL × ℕ)}, validR R = true → List.foldr pushRBit [] (encListR R) = R
  | [], _ => rfl
  | (t, d) :: rest, h => by
      have htail := validR_tail h
      have ih := foldr_pushRBit_encListR htail
      simp only [encListR, List.foldr_append, ih]
      cases t with
      | LW =>
          rw [evalRecR_RW, foldr_pushRBit_powW]
          cases rest with
          | nil => rfl
          | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with | LW => simp [validR] at h | _ => rfl
      | L1 =>
          rw [evalRecR_R1, foldr_pushRBit_ones]
          cases rest with
          | nil => rfl
          | cons g gs => rcases g with ⟨tg, dg⟩; cases tg with | L1 => simp [validR] at h | _ => rfl
      | L0 =>
          rw [evalRecR_R0]
          apply foldr_pushRBit_zeros d
          · intro hEq; subst hEq; simp [validR] at h
          · intro m r hEq; subst hEq; simp [validR] at h
          · intro m r hEq; subst hEq; simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

private theorem encL_inj {L₁ L₂ : List (TokR × ℕ)}
    (h1 : validL L₁ = true) (h2 : validL L₂ = true)
    (heq : encCounterHalf specR L₁ = encCounterHalf specR L₂) : L₁ = L₂ := by
  rw [encCounterHalf_eq_encListL, encCounterHalf_eq_encListL] at heq
  have hlist := list_not_ends_zero_eq_of_lb_eq (encListL_not_ends_zero h1) (encListL_not_ends_zero h2) heq
  rw [← foldr_pushLBit_encListL h1, ← foldr_pushLBit_encListL h2, hlist]

private theorem encR_inj {R₁ R₂ : List (TokL × ℕ)}
    (h1 : validR R₁ = true) (h2 : validR R₂ = true)
    (heq : encCounterHalf specL R₁ = encCounterHalf specL R₂) : R₁ = R₂ := by
  rw [encCounterHalf_eq_encListR, encCounterHalf_eq_encListR] at heq
  have hlist := list_not_ends_zero_eq_of_lb_eq (encListR_not_ends_zero h1) (encListR_not_ends_zero h2) heq
  rw [← foldr_pushRBit_encListR h1, ← foldr_pushRBit_encListR h2, hlist]

private theorem eval323_inj (s₁ s₂ : GLCState ListCounterMode TokR TokL)
    (hv₁ : validState323 s₁ = true) (hv₂ : validState323 s₂ = true)
    (heq : eval323 s₁ = eval323 s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩; rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [validState323, Bool.and_eq_true] at hv₁ hv₂
  have hq := congrArg Cfg.q heq
  cases m₁ <;> cases m₂ <;> simp [eval323] at hq heq
  · rcases heq with ⟨hhd, hL, htl⟩
    have hL' : encCounterHalf specR L₁ = encCounterHalf specR L₂ := (cons_inj_lb (cons_inj_lb hL).2).2
    have hR : encCounterHalf specL R₁ = encCounterHalf specL R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specL R₁),
          ← listblank_cons_head_tail (encCounterHalf specL R₂), hhd, htl]
    rw [encL_inj hv₁.1.1 hv₂.1.1 hL', encR_inj hv₁.1.2 hv₂.1.2 hR]
  · rcases heq with ⟨hhd, htl, hR⟩
    have hL : encCounterHalf specR L₁ = encCounterHalf specR L₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR L₁),
          ← listblank_cons_head_tail (encCounterHalf specR L₂), hhd, htl]
    rw [encL_inj hv₁.1.1 hv₂.1.1 hL, encR_inj hv₁.1.2 hv₂.1.2 hR]

private theorem mergedL_of_validL : ∀ (L : List (TokR × ℕ)), validL L = true → MergedCounterSide specR L
  | [], _ => trivial
  | [(_, _)], _ => fun hs => by cases hs
  | (t₁, _) :: (t₂, d₂) :: rest, h => by
      refine ⟨(fun hs => by cases hs), (fun hs => by cases hs), ?_, ?_, mergedL_of_validL ((t₂, d₂) :: rest) (validL_tail h)⟩
      · cases t₁ <;> cases t₂ <;> simp [specR, validL] at h ⊢
      · cases rest with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨_, _⟩
            cases t₁ <;> cases t₂ <;> simp [specR, validL] at h ⊢

private theorem mergedR_of_validR : ∀ (R : List (TokL × ℕ)), validR R = true → MergedCounterSide specL R
  | [], _ => trivial
  | [(_, _)], _ => fun hs => by cases hs
  | (t₁, _) :: (t₂, d₂) :: rest, h => by
      refine ⟨(fun hs => by cases hs), (fun hs => by cases hs), ?_, ?_, mergedR_of_validR ((t₂, d₂) :: rest) (validR_tail h)⟩
      · cases t₁ <;> cases t₂ <;> simp [specL, validR] at h ⊢
      · cases rest with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨_, _⟩
            cases t₁ <;> cases t₂ <;> simp [specL, validR] at h ⊢

private theorem anchoredL_of_validL : ∀ (L : List (TokR × ℕ)), validL L = true → AnchoredCounterSide specR L
  | [], _ => trivial
  | [(.RV, d)], _ => ⟨1, by rw [evalRecL_LV, list_pow_succ_left]; simp, by decide⟩
  | [(.R01, d)], _ => ⟨1, by rw [evalRecL_L01, list_pow_succ_left]; simp, by decide⟩
  | [(.R1, d)], _ => ⟨1, by rw [evalRecL_L1, list_pow_succ_left]; simp, by decide⟩
  | [(.R0, _)], h => by simp [validL] at h
  | _ :: r₂ :: rs, h => anchoredL_of_validL (r₂ :: rs) (validL_tail h)

private theorem anchoredR_of_validR : ∀ (R : List (TokL × ℕ)), validR R = true → AnchoredCounterSide specL R
  | [], _ => trivial
  | [(.LW, d)], _ => ⟨1, by rw [evalRecR_RW, list_pow_succ_left]; simp, by decide⟩
  | [(.L1, d)], _ => ⟨1, by rw [evalRecR_R1, list_pow_succ_left]; simp, by decide⟩
  | [(.L0, _)], h => by simp [validR] at h
  | _ :: r₂ :: rs, h => anchoredR_of_validR (r₂ :: rs) (validR_tail h)

-- ============================================================================
-- Section 4: 41-State Coupled DFA Algebra & `IsTrulyNowhereDenseFamily` on R
-- ============================================================================

private def dfaLe (s t : ℕ) : Bool :=
  match s with
  | 0 => t == 0 || t == 3
  | 1 => t == 1 || t == 2 || t == 3 || t == 4
  | 2 => t == 2 || t == 3
  | 3 => t == 3
  | 4 => t == 3 || t == 4
  | 5 => t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 8 || t == 9 || t == 10 || t == 11 || t == 12 || t == 13 || t == 18 || t == 19 || t == 20 || t == 32 || t == 35 || t == 36 || t == 38 || t == 39
  | 6 => t == 0 || t == 1 || t == 2 || t == 3 || t == 4 || t == 6 || t == 7 || t == 8 || t == 9 || t == 10 || t == 11 || t == 12 || t == 15 || t == 17 || t == 18 || t == 19 || t == 20 || t == 24 || t == 27 || t == 28 || t == 31 || t == 32 || t == 35 || t == 36 || t == 38 || t == 39
  | 7 => t == 3 || t == 7 || t == 10 || t == 12 || t == 18 || t == 19 || t == 31 || t == 32
  | 8 => t == 2 || t == 3 || t == 8 || t == 10 || t == 32
  | 9 => t == 1 || t == 2 || t == 3 || t == 4 || t == 8 || t == 9 || t == 10 || t == 11 || t == 12 || t == 18 || t == 19 || t == 20 || t == 32 || t == 35 || t == 36 || t == 38 || t == 39
  | 10 => t == 3 || t == 10 || t == 32
  | 11 => t == 3 || t == 10 || t == 11 || t == 12 || t == 18 || t == 19 || t == 32 || t == 39
  | 12 => t == 3 || t == 10 || t == 12 || t == 18 || t == 19 || t == 32
  | 13 => t == 2 || t == 3 || t == 8 || t == 10 || t == 11 || t == 12 || t == 13 || t == 18 || t == 19 || t == 32 || t == 39
  | 14 => t == 14 || t == 16 || t == 19 || t == 20
  | 15 => t == 2 || t == 3 || t == 8 || t == 10 || t == 11 || t == 12 || t == 15 || t == 17 || t == 18 || t == 19 || t == 24 || t == 27 || t == 28 || t == 32 || t == 39
  | 16 => t == 16 || t == 19 || t == 20
  | 17 => t == 3 || t == 17 || t == 18 || t == 19 || t == 32 || t == 39
  | 18 => t == 3 || t == 18 || t == 19 || t == 32
  | 19 => t == 19
  | 20 => t == 19 || t == 20
  | 21 => t == 2 || t == 3 || t == 8 || t == 10 || t == 11 || t == 12 || t == 13 || t == 15 || t == 17 || t == 18 || t == 19 || t == 21 || t == 24 || t == 27 || t == 28 || t == 29 || t == 32 || t == 34 || t == 39
  | 22 => t == 3 || t == 16 || t == 17 || t == 18 || t == 19 || t == 20 || t == 22 || t == 26 || t == 32 || t == 38 || t == 39
  | 23 => t == 3 || t == 4 || t == 14 || t == 16 || t == 18 || t == 19 || t == 20 || t == 23 || t == 25 || t == 26 || t == 27 || t == 28 || t == 31 || t == 32 || t == 35 || t == 36 || t == 38 || t == 39
  | 24 => t == 3 || t == 10 || t == 12 || t == 18 || t == 19 || t == 24 || t == 28 || t == 32
  | 25 => t == 3 || t == 16 || t == 18 || t == 19 || t == 20 || t == 25 || t == 26 || t == 32 || t == 36 || t == 38 || t == 39
  | 26 => t == 3 || t == 16 || t == 18 || t == 19 || t == 20 || t == 26 || t == 32 || t == 38 || t == 39
  | 27 => t == 3 || t == 18 || t == 19 || t == 27 || t == 28 || t == 32 || t == 39
  | 28 => t == 3 || t == 18 || t == 19 || t == 28 || t == 32
  | 29 => t == 3 || t == 17 || t == 18 || t == 19 || t == 27 || t == 28 || t == 29 || t == 32 || t == 34 || t == 39
  | 30 => decide (t < 41)
  | 31 => t == 3 || t == 18 || t == 19 || t == 31 || t == 32
  | 32 => t == 3 || t == 32
  | 33 => t == 3 || t == 4 || t == 14 || t == 16 || t == 17 || t == 18 || t == 19 || t == 20 || t == 22 || t == 23 || t == 25 || t == 26 || t == 27 || t == 28 || t == 29 || t == 31 || t == 32 || t == 33 || t == 34 || t == 35 || t == 36 || t == 37 || t == 38 || t == 39
  | 34 => t == 3 || t == 18 || t == 19 || t == 28 || t == 32 || t == 34
  | 35 => t == 3 || t == 4 || t == 18 || t == 19 || t == 20 || t == 32 || t == 35 || t == 36 || t == 38 || t == 39
  | 36 => t == 3 || t == 18 || t == 19 || t == 20 || t == 32 || t == 36 || t == 38 || t == 39
  | 37 => t == 3 || t == 18 || t == 19 || t == 28 || t == 31 || t == 32 || t == 34 || t == 37
  | 38 => t == 3 || t == 18 || t == 19 || t == 20 || t == 32 || t == 38 || t == 39
  | 39 => t == 3 || t == 18 || t == 19 || t == 32 || t == 39
  | 40 => t == 3 || t == 7 || t == 10 || t == 12 || t == 18 || t == 19 || t == 24 || t == 28 || t == 31 || t == 32 || t == 34 || t == 37 || t == 40
  | _ => false

private theorem fin2_eq (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private def runBits (q : ℕ) : List (Fin 2) → ℕ
  | [] => q
  | b :: bs => runBits (if b = 0 then dfaNxt0 q else dfaNxt1 q) bs

private theorem runBits_append (q : ℕ) (u v : List (Fin 2)) :
    runBits q (u ++ v) = runBits (runBits q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih _

private def lKeyBits : List (Fin 2) → ℕ
  | [] => 0
  | b :: bs => if b = 0 then keyPush0 (lKeyBits bs) else keyPush1 (lKeyBits bs)

private theorem keyPush0_lt : ∀ k : Fin 32, keyPush0 k.val < 32 := by decide +kernel
private theorem keyPush1_lt : ∀ k : Fin 32, keyPush1 k.val < 32 := by decide +kernel

private theorem lKeyBits_lt_32 : ∀ w : List (Fin 2), lKeyBits w < 32
  | [] => by decide
  | b :: bs => by
      have h := lKeyBits_lt_32 bs
      rcases fin2_eq b with rfl | rfl
      · simpa [lKeyBits] using keyPush0_lt ⟨lKeyBits bs, h⟩
      · simpa [lKeyBits] using keyPush1_lt ⟨lKeyBits bs, h⟩

private theorem lKeyBits_wordV_absorb :
    ∀ k : Fin 32, keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1 k.val)))))) = 18 := by
  decide +kernel

private theorem keyPush0_4_absorb :
    ∀ k : Fin 32, keyPush0 (keyPush0 (keyPush0 (keyPush0 k.val))) = if k.val == 0 then 0 else 31 := by
  decide +kernel

private theorem keyPush1_5_absorb :
    ∀ k : Fin 32, keyPush1 (keyPush1 (keyPush1 (keyPush1 (keyPush1 k.val)))) = 13 := by
  decide +kernel

private theorem keyPush01_3_absorb :
    ∀ k : Fin 32, keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush0 (keyPush1 k.val))))) = 18 := by
  decide +kernel

private theorem lKeyBits_pow0 : ∀ (d : ℕ) (w : List (Fin 2)),
    lKeyBits (([0] : List (Fin 2)) ^ (d + 1) ++ w) = keyPush0n d (lKeyBits w)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, w => by change keyPush0 (keyPush0 (keyPush0 (keyPush0 (lKeyBits w)))) = _; exact keyPush0_4_absorb ⟨lKeyBits w, lKeyBits_lt_32 w⟩
  | d + 4, w => by
      have ih := lKeyBits_pow0 (d + 3) w
      rw [list_pow_succ_left, List.append_assoc]
      change keyPush0 (lKeyBits (([0] : List (Fin 2)) ^ (d + 4) ++ w)) = keyPush0n (d + 4) (lKeyBits w)
      rw [ih]
      simp only [keyPush0n]
      split <;> rfl

private theorem lKeyBits_pow1 : ∀ (d : ℕ) (w : List (Fin 2)),
    lKeyBits (([1] : List (Fin 2)) ^ (d + 1) ++ w) = keyPush1n d (lKeyBits w)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, w => by change keyPush1 (keyPush1 (keyPush1 (keyPush1 (keyPush1 (lKeyBits w))))) = _; exact keyPush1_5_absorb ⟨lKeyBits w, lKeyBits_lt_32 w⟩
  | d + 5, w => by
      have ih := lKeyBits_pow1 (d + 4) w
      rw [list_pow_succ_left, List.append_assoc]
      change keyPush1 (lKeyBits (([1] : List (Fin 2)) ^ (d + 5) ++ w)) = keyPush1n (d + 5) (lKeyBits w)
      rw [ih]; rfl

private theorem lKeyBits_pow01 : ∀ (d : ℕ) (w : List (Fin 2)),
    lKeyBits (([0, 1] : List (Fin 2)) ^ (d + 1) ++ w) = keyPush01n d (lKeyBits w)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, w => by change keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (lKeyBits w)))))) = _; exact keyPush01_3_absorb ⟨lKeyBits w, lKeyBits_lt_32 w⟩
  | d + 3, w => by
      have ih := lKeyBits_pow01 (d + 2) w
      rw [list_pow_succ_left, List.append_assoc]
      change keyPush0 (keyPush1 (lKeyBits (([0, 1] : List (Fin 2)) ^ (d + 3) ++ w))) = keyPush01n (d + 3) (lKeyBits w)
      rw [ih]; rfl

private theorem lKey_eq_lKeyBits : ∀ (L : List (TokR × ℕ)), lKey L = lKeyBits (encListL L)
  | [] => rfl
  | (.RV, d) :: rest => by
      simp only [lKey, encListL, evalRecL_LV, list_pow_succ_left, List.append_assoc]
      exact (lKeyBits_wordV_absorb ⟨lKeyBits _, lKeyBits_lt_32 _⟩).symm
  | (.R01, d) :: rest => by
      simp only [lKey, encListL, evalRecL_L01, lKey_eq_lKeyBits rest]
      exact (lKeyBits_pow01 d (encListL rest)).symm
  | (.R1, d) :: rest => by
      simp only [lKey, encListL, evalRecL_L1, lKey_eq_lKeyBits rest]
      exact (lKeyBits_pow1 d (encListL rest)).symm
  | (.R0, d) :: rest => by
      simp only [lKey, encListL, evalRecL_L0, lKey_eq_lKeyBits rest]
      exact (lKeyBits_pow0 d (encListL rest)).symm

private theorem lKeyBits_append_zeros :
    ∀ (w : List (Fin 2)) (k : ℕ), lKeyBits (w ++ List.replicate k (0 : Fin 2)) = lKeyBits w
  | [], 0 => rfl
  | [], k + 1 => by
      simp only [List.nil_append, List.replicate_succ, lKeyBits, if_true]
      have h0 : lKeyBits (List.replicate k (0 : Fin 2)) = 0 := lKeyBits_append_zeros [] k
      rw [h0]; rfl
  | b :: bs, k => by simp only [List.cons_append, lKeyBits, lKeyBits_append_zeros bs k]

private theorem lKeyBits_eq_of_lb_eq {u v : List (Fin 2)}
    (heq : u +> (default : ListBlank (Fin 2)) = v +> (default : ListBlank (Fin 2))) :
    lKeyBits u = lKeyBits v := by
  rcases lb_append_eq_default_iff u v heq with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact lKeyBits_append_zeros v k
  · exact (lKeyBits_append_zeros u k).symm

private theorem lKey_lt_32 (L : List (TokR × ℕ)) : lKey L < 32 := by
  rw [lKey_eq_lKeyBits]; exact lKeyBits_lt_32 _

private theorem dfaNxt0_lt : ∀ q : Fin 41, dfaNxt0 q.val < 41 := by decide +kernel
private theorem dfaNxt1_lt : ∀ q : Fin 41, dfaNxt1 q.val < 41 := by decide +kernel
private theorem rootADir_lt : ∀ k : Fin 32, rootADir k.val < 41 := by decide +kernel
private theorem rootCDir_lt : ∀ k : Fin 32, rootCDir k.val < 41 := by decide +kernel
private theorem dfaStepW_lt : ∀ q : Fin 41, dfaStepW q.val < 41 := by decide +kernel
private theorem dfaStepW_eq_runBits : ∀ q : Fin 41, runBits q.val [0, 0, 1, 1, 1, 1, 1] = dfaStepW q.val := by decide +kernel
private theorem dfaStepW_idem : ∀ q : Fin 41, dfaStepW (dfaStepW (dfaStepW q.val)) = dfaStepW (dfaStepW q.val) := by decide +kernel
private theorem dfaNxt0_stab : ∀ q : Fin 41, dfaNxt0^[6] q.val = dfaNxt0^[5] q.val := by decide +kernel
private theorem dfaNxt1_stab : ∀ q : Fin 41, dfaNxt1^[7] q.val = dfaNxt1^[5] q.val := by decide +kernel
private theorem dfaAcc_nxt0 : ∀ q : Fin 41, dfaAcc (dfaNxt0 q.val) = dfaAcc q.val := by decide +kernel
private theorem dfa_no_000001 : ∀ q : Fin 41, runBits q.val [0, 0, 0, 0, 0, 1] = 30 := by decide +kernel
private theorem rootCDir_zero_rejects : ∀ k : Fin 32, dfaAcc (rootCDir (keyPush0 k.val)) = false := by decide +kernel
private theorem dfaLe_sound_step :
    ∀ s t : Fin 41, dfaLe s.val t.val = true →
      (dfaAcc s.val = true → dfaAcc t.val = true) ∧
      dfaLe (dfaNxt0 s.val) (dfaNxt0 t.val) = true ∧
      dfaLe (dfaNxt1 s.val) (dfaNxt1 t.val) = true := by decide +kernel

private theorem runBits_lt {q : ℕ} (hq : q < 41) (w : List (Fin 2)) : runBits q w < 41 := by
  induction w generalizing q with
  | nil => exact hq
  | cons b bs ih =>
      apply ih; rcases fin2_eq b with rfl | rfl
      · exact dfaNxt0_lt ⟨q, hq⟩
      · exact dfaNxt1_lt ⟨q, hq⟩

private theorem runBits_dead : ∀ w : List (Fin 2), runBits 30 w = 30
  | [] => rfl
  | b :: bs => by rcases fin2_eq b with rfl | rfl <;> exact runBits_dead bs

private theorem runBits_powW (q : ℕ) (hq : q < 41) :
    ∀ d : ℕ, runBits q (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) =
      if d == 0 then dfaStepW q else dfaStepW (dfaStepW q)
  | 0 => by simpa [list_pow_one] using dfaStepW_eq_runBits ⟨q, hq⟩
  | 1 => by
      rw [list_pow_succ_left, runBits_append, dfaStepW_eq_runBits ⟨q, hq⟩]
      simpa [list_pow_one] using dfaStepW_eq_runBits ⟨dfaStepW q, dfaStepW_lt ⟨q, hq⟩⟩
  | d + 2 => by
      rw [list_pow_succ_left, runBits_append, dfaStepW_eq_runBits ⟨q, hq⟩]
      rw [runBits_powW (dfaStepW q) (dfaStepW_lt ⟨q, hq⟩) (d + 1)]
      simpa using dfaStepW_idem ⟨q, hq⟩

private theorem runBits_pow0_iter (q : ℕ) : ∀ n : ℕ, runBits q (([0] : List (Fin 2)) ^ n) = dfaNxt0^[n] q
  | 0 => rfl
  | n + 1 => by rw [list_pow_succ_left, runBits_append, Function.iterate_succ_apply]; exact runBits_pow0_iter (dfaNxt0 q) n

private theorem runBits_pow1_iter (q : ℕ) : ∀ n : ℕ, runBits q (([1] : List (Fin 2)) ^ n) = dfaNxt1^[n] q
  | 0 => rfl
  | n + 1 => by rw [list_pow_succ_left, runBits_append, Function.iterate_succ_apply]; exact runBits_pow1_iter (dfaNxt1 q) n

private theorem runBits_pow0 {q : ℕ} (hq : q < 41) :
    ∀ d : ℕ, runBits q (([0] : List (Fin 2)) ^ (d + 1)) = dfaStep0n d q
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
  | d + 5 => by
      rw [runBits_pow0_iter, Function.iterate_succ_apply']
      have ih := runBits_pow0 hq (d + 4)
      rw [runBits_pow0_iter] at ih
      rw [ih]
      change dfaNxt0 (dfaNxt0^[5] q) = dfaNxt0^[5] q
      exact dfaNxt0_stab ⟨q, hq⟩

private theorem dfaNxt1_iter_stab (d : ℕ) {q : ℕ} (hq : q < 41) :
    dfaNxt1^[d + 7] q = dfaNxt1^[d + 5] q := by
  induction d with
  | zero => exact dfaNxt1_stab ⟨q, hq⟩
  | succ d' ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (Function.iterate_succ_apply' dfaNxt1 (d' + 5) q).symm

private theorem runBits_pow1 {q : ℕ} (hq : q < 41) :
    ∀ d : ℕ, runBits q (([1] : List (Fin 2)) ^ (d + 1)) = dfaStep1n d q
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
  | d + 6 => by
      have hsub := runBits_pow1 hq (d + 4)
      rw [runBits_pow1_iter] at hsub ⊢
      have h2 : dfaNxt1^[d + 7] q = dfaNxt1^[d + 5] q := dfaNxt1_iter_stab d hq
      rw [h2, hsub]
      simp only [dfaStep1n, show (d + 6 + 1) % 2 = (d + 4 + 1) % 2 by omega]

private theorem runRDFA_eq_runBits {q : ℕ} (hq : q < 41) :
    ∀ (R : List (TokL × ℕ)), runRDFA q R = runBits q (encListR R)
  | [] => rfl
  | (.LW, d) :: rest => by
      simp only [runRDFA, encListR, evalRecR_RW, runBits_append]
      rw [runBits_powW q hq d]
      have hq' : (if d == 0 then dfaStepW q else dfaStepW (dfaStepW q)) < 41 := by
        cases d with
        | zero => exact dfaStepW_lt ⟨q, hq⟩
        | succ _ => exact dfaStepW_lt ⟨dfaStepW q, dfaStepW_lt ⟨q, hq⟩⟩
      exact runRDFA_eq_runBits hq' rest
  | (.L1, d) :: rest => by
      simp only [runRDFA, encListR, evalRecR_R1, runBits_append]
      rw [runBits_pow1 hq d]
      have hq' : dfaStep1n d q < 41 := by rw [← runBits_pow1 hq d]; exact runBits_lt hq _
      exact runRDFA_eq_runBits hq' rest
  | (.L0, d) :: rest => by
      simp only [runRDFA, encListR, evalRecR_R0, runBits_append]
      rw [runBits_pow0 hq d]
      have hq' : dfaStep0n d q < 41 := by rw [← runBits_pow0 hq d]; exact runBits_lt hq _
      exact runRDFA_eq_runBits hq' rest

private theorem dfaAcc_append_zeros {q : ℕ} (hq : q < 41) :
    ∀ (k : ℕ), dfaAcc (runBits q (List.replicate k (0 : Fin 2))) = dfaAcc q
  | 0 => rfl
  | k + 1 => by
      simp only [List.replicate_succ, runBits, if_true]
      rw [dfaAcc_append_zeros (dfaNxt0_lt ⟨q, hq⟩) k, dfaAcc_nxt0 ⟨q, hq⟩]

private theorem dfaAcc_eq_of_lb_eq {q : ℕ} (hq : q < 41) {u v : List (Fin 2)}
    (heq : u +> (default : ListBlank (Fin 2)) = v +> (default : ListBlank (Fin 2))) :
    dfaAcc (runBits q u) = dfaAcc (runBits q v) := by
  rcases lb_append_eq_default_iff u v heq with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [runBits_append, dfaAcc_append_zeros (runBits_lt hq v) k]
  · rw [runBits_append, dfaAcc_append_zeros (runBits_lt hq u) k]

private theorem dfaLe_sound :
    ∀ (w : List (Fin 2)) {s t : ℕ}, s < 41 → t < 41 → dfaLe s t = true →
      dfaAcc (runBits s w) = true → dfaAcc (runBits t w) = true
  | [], s, t, hs, ht, hle, ha => (dfaLe_sound_step ⟨s, hs⟩ ⟨t, ht⟩ hle).1 ha
  | b :: bs, s, t, hs, ht, hle, ha => by
      have hst := dfaLe_sound_step ⟨s, hs⟩ ⟨t, ht⟩ hle
      rcases fin2_eq b with rfl | rfl
      · exact dfaLe_sound bs (dfaNxt0_lt ⟨s, hs⟩) (dfaNxt0_lt ⟨t, ht⟩) hst.2.1 ha
      · exact dfaLe_sound bs (dfaNxt1_lt ⟨s, hs⟩) (dfaNxt1_lt ⟨t, ht⟩) hst.2.2 ha

-- Finite LE closure checks over `Fin 32` (`decide +kernel`)
private theorem le_A_000 : ∀ k : Fin 32, dfaLe (runBits (rootADir k.val) [0, 0, 0]) (runBits (rootCDir (keyPush1 (keyPush1 k.val))) [1, 1, 0]) = true := by decide +kernel
private theorem le_A_001 : ∀ k : Fin 32, dfaLe (runBits (rootADir k.val) [0, 0, 1]) (rootADir (keyPush1 (keyPush1 (keyPush1 k.val)))) = true := by decide +kernel
private theorem le_A_01 : ∀ k : Fin 32, dfaLe (runBits (rootADir k.val) [0, 1]) (runBits (rootCDir (keyPush1 k.val)) [1, 1, 0]) = true := by decide +kernel
private theorem le_A_11 : ∀ k : Fin 32, dfaLe (runBits (rootADir k.val) [1, 1]) (rootADir (keyPush0 (keyPush1 k.val))) = true := by decide +kernel
private theorem le_A_R0_R1 : ∀ k : Fin 32, dfaLe (runBits (rootADir (keyPush0 k.val)) [0, 1]) (runBits (rootADir (keyPush0 (keyPush1 k.val))) [0]) = true := by decide +kernel
private theorem le_A_RW1 : ∀ k : Fin 32, dfaLe (dfaStepW (rootADir k.val)) (rootADir 18) = true := by decide +kernel
private theorem le_A_RW2 : ∀ k : Fin 32, dfaLe (dfaStepW (dfaStepW (rootADir k.val))) (rootADir 18) = true := by decide +kernel
private theorem le_C_11 : ∀ k : Fin 32, dfaLe (rootCDir (keyPush1 (keyPush1 k.val))) (runBits (rootCDir k.val) [1, 1]) = true := by decide +kernel
private theorem le_C_10 : ∀ k : Fin 32, dfaLe (rootCDir (keyPush1 (keyPush0 k.val))) (rootADir k.val) = true := by decide +kernel
private theorem le_C_010 : ∀ k : Fin 32, dfaLe (rootCDir (keyPush0 (keyPush1 (keyPush0 k.val)))) (runBits (rootCDir k.val) [0, 0, 1]) = true := by decide +kernel
private theorem le_C_011 : ∀ k : Fin 32, dfaLe (rootCDir (keyPush0 (keyPush1 (keyPush1 k.val)))) (rootADir (keyPush0 k.val)) = true := by decide +kernel
private theorem le_C_001 : ∀ k : Fin 32, dfaLe (rootCDir (keyPush0 (keyPush0 (keyPush1 k.val)))) (runBits (rootCDir k.val) [1, 1, 0]) = true := by decide +kernel
private theorem le_C_000 : ∀ k : Fin 32, dfaLe (rootCDir (keyPush0 (keyPush0 (keyPush0 k.val)))) (dfaNxt0 (rootADir k.val)) = true := by decide +kernel
private theorem le_C_LV0 : ∀ k : Fin 32, dfaLe (rootCDir 18) (runBits (runBits (rootCDir k.val) [1, 1, 1, 1]) [0, 0, 1]) = true := by decide +kernel
private theorem le_C_LV1 : ∀ k : Fin 32, dfaLe (rootCDir 18) (runBits (dfaStepW (runBits (rootCDir k.val) [1, 1, 1, 1])) [0, 0, 1]) = true := by decide +kernel
private theorem le_C_LV2 : ∀ k : Fin 32, dfaLe (rootCDir 18) (runBits (dfaStepW (dfaStepW (runBits (rootCDir k.val) [1, 1, 1, 1]))) [0, 0, 1]) = true := by decide +kernel
private theorem le_C_L01_ge2 : ∀ k : Fin 32, dfaLe (rootCDir 18) (rootADir (keyPush1 (keyPush1 (keyPush1 (keyPush1 k.val))))) = true := by decide +kernel
private theorem le_C_L01_LV : ∀ k : Fin 32, dfaLe (rootCDir 18) (runBits (rootADir (keyPush1 (keyPush1 (keyPush1 (keyPush1 k.val))))) [0, 0, 1]) = true := by decide +kernel
private theorem le_C_L01_L0_ge3 : ∀ k : Fin 32, dfaLe (rootCDir (keyPush0 (keyPush1 (keyPush0 (keyPush0 (keyPush0 (keyPush0 k.val))))))) (runBits (rootADir k.val) [0, 0, 0, 1]) = true := by decide +kernel
private theorem le_C_L0_LV : ∀ k : Fin 32, dfaLe (rootCDir (keyPush0 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1 k.val))))))))) (runBits (rootADir (keyPush0 (keyPush1 (keyPush1 k.val)))) [1, 1, 0]) = true := by decide +kernel
private theorem le_C_L0_L01_ge3 : ∀ k : Fin 32, dfaLe (rootCDir (keyPush0 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush0 (keyPush1 k.val)))))))))) (runBits (rootADir (keyPush1 (keyPush1 (keyPush1 (keyPush1 k.val))))) [1, 1, 0]) = true := by decide +kernel

private theorem dfaAcc_A_R1_sweep : ∀ (k : ℕ) (l r : List (Fin 2)),
    dfaAcc (runBits (rootADir (lKeyBits l)) (([1, 1] : List (Fin 2)) ^ k ++ r)) = true →
    dfaAcc (runBits (rootADir (lKeyBits (([0, 1] : List (Fin 2)) ^ k ++ l))) r) = true
  | 0, _, _, h => h
  | k + 1, l, r, h => by
      rw [list_pow_succ_left ([1, 1] : List (Fin 2)), List.append_assoc, runBits_append] at h
      have hlt := rootADir_lt ⟨lKeyBits l, lKeyBits_lt_32 l⟩
      have hstep : dfaAcc (runBits (rootADir (keyPush0 (keyPush1 (lKeyBits l)))) (([1, 1] : List (Fin 2)) ^ k ++ r)) = true :=
        dfaLe_sound _ (runBits_lt hlt [1, 1]) (rootADir_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, lKeyBits_lt_32 l⟩⟩⟩)
          (le_A_11 ⟨lKeyBits l, lKeyBits_lt_32 l⟩) h
      have h01 : lKeyBits ([0, 1] ++ l) = keyPush0 (keyPush1 (lKeyBits l)) := by
        simp only [List.cons_append, List.nil_append, lKeyBits, if_true, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [← h01] at hstep
      have ih := dfaAcc_A_R1_sweep k ([0, 1] ++ l) r hstep
      have hpow : (([0, 1] : List (Fin 2)) ^ k) ++ ([0, 1] ++ l) = (([0, 1] : List (Fin 2)) ^ (k + 1)) ++ l := by
        rw [← List.append_assoc, show (([0, 1] : List (Fin 2)) ^ k) ++ [0, 1] = ([0, 1] : List (Fin 2)) ^ (k + 1) by
          simpa [list_pow_one] using (list_pow_add ([0, 1] : List (Fin 2)) k 1).symm]
      rwa [hpow] at ih

private theorem dfaAcc_A_R0_R1_sweep : ∀ (k : ℕ) (l r : List (Fin 2)),
    dfaAcc (runBits (rootADir (keyPush0 (lKeyBits l))) (0 :: (([1] : List (Fin 2)) ^ k ++ r))) = true →
    dfaAcc (runBits (rootADir (keyPush0 (lKeyBits (([1] : List (Fin 2)) ^ k ++ l)))) (0 :: r)) = true
  | 0, _, _, h => h
  | k + 1, l, r, h => by
      rw [list_pow_succ_left ([1] : List (Fin 2)), List.append_assoc] at h
      have h' : dfaAcc (runBits (runBits (rootADir (keyPush0 (lKeyBits l))) [0, 1]) (([1] : List (Fin 2)) ^ k ++ r)) = true := by
        simpa [runBits] using h
      have hlt0 := rootADir_lt ⟨keyPush0 (lKeyBits l), keyPush0_lt ⟨_, lKeyBits_lt_32 l⟩⟩
      have hlt1 := rootADir_lt ⟨keyPush0 (keyPush1 (lKeyBits l)), keyPush0_lt ⟨_, keyPush1_lt ⟨_, lKeyBits_lt_32 l⟩⟩⟩
      have hstep : dfaAcc (runBits (rootADir (keyPush0 (keyPush1 (lKeyBits l)))) (0 :: (([1] : List (Fin 2)) ^ k ++ r))) = true := by
        have := dfaLe_sound (([1] : List (Fin 2)) ^ k ++ r) (runBits_lt hlt0 [0, 1]) (runBits_lt hlt1 [0])
          (le_A_R0_R1 ⟨lKeyBits l, lKeyBits_lt_32 l⟩) h'
        simpa [runBits] using this
      have h1k : lKeyBits (1 :: l) = keyPush1 (lKeyBits l) := by
        simp only [lKeyBits, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [← h1k] at hstep
      have ih := dfaAcc_A_R0_R1_sweep k (1 :: l) r hstep
      have hpow : (([1] : List (Fin 2)) ^ k) ++ (1 :: l) = (([1] : List (Fin 2)) ^ (k + 1)) ++ l := by
        rw [show 1 :: l = [1] ++ l from rfl, ← List.append_assoc,
            show (([1] : List (Fin 2)) ^ k) ++ [1] = ([1] : List (Fin 2)) ^ (k + 1) by
              simpa [list_pow_one] using (list_pow_add ([1] : List (Fin 2)) k 1).symm]
      rwa [hpow] at ih

private theorem dfaAcc_C_L1_sweep : ∀ (k : ℕ) (l r : List (Fin 2)),
    dfaAcc (runBits (rootCDir (lKeyBits (([1, 1] : List (Fin 2)) ^ k ++ l))) r) = true →
    dfaAcc (runBits (rootCDir (lKeyBits l)) (([1, 1] : List (Fin 2)) ^ k ++ r)) = true
  | 0, _, _, h => h
  | k + 1, l, r, h => by
      rw [list_pow_succ_left ([1, 1] : List (Fin 2)), List.append_assoc] at h
      have hk := lKeyBits_lt_32 (([1, 1] : List (Fin 2)) ^ k ++ l)
      have hstep : dfaAcc (runBits (rootCDir (lKeyBits (([1, 1] : List (Fin 2)) ^ k ++ l))) ([1, 1] ++ r)) = true := by
        rw [runBits_append]
        exact dfaLe_sound r (rootCDir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hk⟩⟩⟩)
          (runBits_lt (rootCDir_lt ⟨_, hk⟩) [1, 1]) (le_C_11 ⟨_, hk⟩) h
      have ih := dfaAcc_C_L1_sweep k l ([1, 1] ++ r) hstep
      have hpow : (([1, 1] : List (Fin 2)) ^ k) ++ ([1, 1] ++ r) = (([1, 1] : List (Fin 2)) ^ (k + 1)) ++ r := by
        rw [← List.append_assoc, show (([1, 1] : List (Fin 2)) ^ k) ++ [1, 1] = ([1, 1] : List (Fin 2)) ^ (k + 1) by
          simpa [list_pow_one] using (list_pow_add ([1, 1] : List (Fin 2)) k 1).symm]
      rwa [hpow] at ih

private theorem dfaAcc_transfer_m
    {qStart1 qStart2 : ℕ} (hs1 : qStart1 < 41) (hs2 : qStart2 < 41)
    (p₁ p₂ : List (Fin 2))
    (hle : dfaLe (runBits qStart1 p₁) (runBits qStart2 p₂) = true)
    {R₁ R₂ : List (TokL × ℕ)} (r : List (Fin 2))
    (heq1 : encCounterHalf specL R₁ = p₁ +> (r +> default))
    (heq2 : encCounterHalf specL R₂ = p₂ +> (r +> default))
    (hacc : dfaAcc (runRDFA qStart1 R₁) = true) :
    dfaAcc (runRDFA qStart2 R₂) = true := by
  rw [runRDFA_eq_runBits hs1] at hacc
  rw [runRDFA_eq_runBits hs2]
  rw [encCounterHalf_eq_encListR, ← append_assoc_lb] at heq1 heq2
  rw [dfaAcc_eq_of_lb_eq hs1 heq1, runBits_append] at hacc
  rw [dfaAcc_eq_of_lb_eq hs2 heq2, runBits_append]
  exact dfaLe_sound r (runBits_lt hs1 p₁) (runBits_lt hs2 p₂) hle hacc

private theorem R_ne_nil_of_zero_L {L : List (TokR × ℕ)} {R : List (TokL × ℕ)}
    (hL0 : dfaAcc (rootCDir (lKey L)) = false)
    (hacc : dfaAcc (runRDFA (rootDFA .mAR L) R) = true) : R ≠ [] := by
  intro h; subst h; simp [rootDFA, runRDFA, hL0] at hacc

-- True Cantor cylinder-exclusion nowhere-density on R (`NoFactor [0, 0, 0, 0, 0, 1]`)
private theorem lb_append_nth (u : List (Fin 2)) (i : ℕ) :
    (u +> (default : ListBlank (Fin 2))).nth i = if h : i < u.length then u[i] else 0 := by
  induction u generalizing i with
  | nil => rfl
  | cons a xs ih =>
      cases i with
      | zero => simp [ListBlank.append, ListBlank.nth_zero, ListBlank.head_cons]
      | succ i =>
          simp only [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons, ih,
            List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

private theorem list_split_factor {w : List (Fin 2)} {pos : ℕ}
    (h5 : pos + 5 < w.length)
    (h0 : w[pos]'(by omega) = 0) (h1 : w[pos + 1]'(by omega) = 0)
    (h2 : w[pos + 2]'(by omega) = 0) (h3 : w[pos + 3]'(by omega) = 0)
    (h4 : w[pos + 4]'(by omega) = 0) (h5v : w[pos + 5]'h5 = 1) :
    w = w.take pos ++ [0, 0, 0, 0, 0, 1] ++ w.drop (pos + 6) := by
  have hslice : (w.drop pos).take 6 = [0, 0, 0, 0, 0, 1] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_take, List.getElem_drop]
      match i with
      | 0 => simpa using h0 | 1 => simpa using h1 | 2 => simpa using h2
      | 3 => simpa using h3 | 4 => simpa using h4 | 5 => simpa using h5v
  calc w = w.take pos ++ w.drop pos := (List.take_append_drop pos w).symm
    _ = w.take pos ++ ((w.drop pos).take 6 ++ (w.drop pos).drop 6) := by rw [List.take_append_drop 6 (w.drop pos)]
    _ = w.take pos ++ [0, 0, 0, 0, 0, 1] ++ w.drop (pos + 6) := by rw [hslice, List.drop_drop, List.append_assoc]

private theorem right_truly_nowhere_dense_323 :
    IsTrulyNowhereDenseFamily
      (fun s : GLCState ListCounterMode TokR TokL => validState323 s = true)
      (fun s => encCounterHalf specL s.R) := by
  intro _ _ pos
  refine ⟨[(0 : Fin 2), 0, 0, 0, 0, 1], by decide, fun s hv ⟨_, hmatch⟩ => ?_⟩
  simp only [validState323, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨_, _⟩, hacc⟩
  have hroot_lt : rootDFA s.mode s.L < 41 := by
    cases s.mode with
    | mBL => exact rootADir_lt ⟨lKey s.L, lKey_lt_32 s.L⟩
    | mAR => exact rootCDir_lt ⟨lKey s.L, lKey_lt_32 s.L⟩
  rw [runRDFA_eq_runBits hroot_lt] at hacc
  have getj : ∀ j (hj : j < 6),
      (encListR s.R +> default).nth (pos + j) = ([(0 : Fin 2), 0, 0, 0, 0, 1])[j] := by
    intro j hj; simpa [encCounterHalf_eq_encListR] using hmatch j hj
  have hj5 := getj 5 (by decide); rw [lb_append_nth] at hj5
  have hlt : pos + 5 < (encListR s.R).length := by by_contra hge; simp [hge] at hj5
  have h0 : (encListR s.R)[pos]'(by omega) = 0 := by have t := getj 0 (by decide); rw [lb_append_nth] at t; simp [show pos < (encListR s.R).length by omega] at t; exact t
  have h1 : (encListR s.R)[pos + 1]'(by omega) = 0 := by have t := getj 1 (by decide); rw [lb_append_nth] at t; simp [show pos + 1 < (encListR s.R).length by omega] at t; exact t
  have h2 : (encListR s.R)[pos + 2]'(by omega) = 0 := by have t := getj 2 (by decide); rw [lb_append_nth] at t; simp [show pos + 2 < (encListR s.R).length by omega] at t; exact t
  have h3 : (encListR s.R)[pos + 3]'(by omega) = 0 := by have t := getj 3 (by decide); rw [lb_append_nth] at t; simp [show pos + 3 < (encListR s.R).length by omega] at t; exact t
  have h4 : (encListR s.R)[pos + 4]'(by omega) = 0 := by have t := getj 4 (by decide); rw [lb_append_nth] at t; simp [show pos + 4 < (encListR s.R).length by omega] at t; exact t
  have h5 : (encListR s.R)[pos + 5]'hlt = 1 := by simp [hlt] at hj5; exact hj5
  rw [list_split_factor hlt h0 h1 h2 h3 h4 h5, runBits_append, runBits_append] at hacc
  rw [dfa_no_000001 ⟨_, runBits_lt hroot_lt ((encListR s.R).take pos)⟩, runBits_dead] at hacc
  exact absurd hacc (by decide)

-- ============================================================================
-- Section 5: Raw TM Multi-Step Lemmas, `GLCFinalStepDir`, & FIVE Live Inductive Sweeps
-- ============================================================================

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep tm323 cfg (n + 1) = (multiStep tm323 cfg n).bind (step tm323) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep tm323 c₁ m = some c₂) (h2 : multiStep tm323 c₂ n = some c₃) :
    multiStep tm323 c₁ (m + n) = some c₃ := by
  induction n generalizing c₃ with
  | zero =>
      simp only [multiStep, Function.iterate_zero_apply] at h2
      have : c₂ = c₃ := Option.some.inj h2
      subst this; simpa using h1
  | succ n ih =>
      rw [← Nat.add_assoc, ms_succ]
      rw [ms_succ] at h2
      cases hm : multiStep tm323 c₂ n with
      | none => rw [hm] at h2; cases h2
      | some cm =>
          rw [ih hm]; rw [hm] at h2; exact h2

private theorem glcFinalStepDir_of_add {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d : Dir}
    (h1 : multiStep tm323 c₁ m = some c₂) (hn : 1 ≤ n)
    (hd : GLCFinalStepDir tm323 c₂ n d) :
    GLCFinalStepDir tm323 c₁ (m + n) d := by
  rcases hd with ⟨cp, hcp, hmv⟩
  refine ⟨cp, ?_, hmv⟩
  rw [show m + n - 1 = m + (n - 1) by omega]
  exact ms_add h1 hcp

private theorem step_A_000 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 0, 0] : List (Fin 2)) +> r)) 7 =
      some ((([1, 1] : List (Fin 2)) +> l) <{{2}} (([1, 1, 0] : List (Fin 2)) +> r)) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem dir_A_000 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 0, 0] : List (Fin 2)) +> r)) 7 Dir.left := by
  refine ⟨⟨some 3, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_A_001 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 0, 1] : List (Fin 2)) +> r)) 5 =
      some ((([1, 1, 1, 1, 1] : List (Fin 2)) +> l) {{0}}> r) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem dir_A_001 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 0, 1] : List (Fin 2)) +> r)) 5 Dir.right := by
  refine ⟨⟨some 4, ⟨1, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_A_01 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 1] : List (Fin 2)) +> r)) 4 =
      some (((1 : Fin 2) >> l) <{{2}} (([1, 1, 0] : List (Fin 2)) +> r)) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem dir_A_01 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 1] : List (Fin 2)) +> r)) 4 Dir.left := by
  refine ⟨⟨some 3, ⟨1, (1 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_A_11 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([1, 1] : List (Fin 2)) +> r)) 4 =
      some ((([1, 1, 0, 1] : List (Fin 2)) +> l) {{0}}> r) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_A_10_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h,
      multiStep tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> r)) 3 = some cfg_h ∧
      (step tm323 cfg_h).isNone := by
  refine ⟨⟨some 4, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_A_RW_one (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) +> r)) 13 =
      some ((([1, 1] : List (Fin 2)) +> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l)) {{0}}> r) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

/-- Live inductive sweep 1: rightward `mBL` across `LW^(d+1)` (`13*(d+1)` raw steps). -/
theorem step_A_RW (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep tm323
      ((([1, 1] : List (Fin 2)) +> l) {{0}}> ((([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> r))
      (13 * (d + 1)) =
      some ((([1, 1] : List (Fin 2)) +> ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> l)) {{0}}> r) := by
  induction d generalizing l with
  | zero => simpa [list_pow_one] using step_A_RW_one l r
  | succ d ih =>
      rw [list_pow_succ_left ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 := step_A_RW_one l ((([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> r)
      have h2 := ih (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l)
      have hpow : (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) =
          (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 2)) +> l := by
        rw [← append_assoc_lb, show ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 2) =
          (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) ++ [0, 1, 0, 1, 1, 1, 1] by
            simpa [list_pow_one] using list_pow_add ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (d + 1) 1]
      rw [hpow] at h2
      rw [show 13 * (d + 1 + 1) = 13 + 13 * (d + 1) by omega]
      exact ms_add h1 h2

/-- Live inductive sweep 2: rightward `mBL` across `11^k` (`4*k` raw steps). -/
theorem step_A_R1_sweep (k : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep tm323
      ((([1, 1] : List (Fin 2)) +> l) {{0}}> ((([1, 1] : List (Fin 2)) ^ k) +> r)) (4 * k) =
      some ((([1, 1] : List (Fin 2)) +> ((([0, 1] : List (Fin 2)) ^ k) +> l)) {{0}}> r) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left ([1, 1] : List (Fin 2)) k, append_assoc_lb]
      have h1 := step_A_11 l ((([1, 1] : List (Fin 2)) ^ k) +> r)
      have h2 := ih (([0, 1] : List (Fin 2)) +> l)
      have hpow : (([0, 1] : List (Fin 2)) ^ k) +> (([0, 1] : List (Fin 2)) +> l) =
          (([0, 1] : List (Fin 2)) ^ (k + 1)) +> l := by
        rw [← append_assoc_lb, show ([0, 1] : List (Fin 2)) ^ (k + 1) = (([0, 1] : List (Fin 2)) ^ k) ++ [0, 1] by
          simpa [list_pow_one] using list_pow_add ([0, 1] : List (Fin 2)) k 1]
      rw [hpow] at h2
      rw [show 4 * (k + 1) = 4 + 4 * k by omega]
      exact ms_add h1 h2

private theorem step_C_11 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([1, 1] : List (Fin 2)) +> l) <{{2}} r) 2 =
      some (l <{{2}} (([1, 1] : List (Fin 2)) +> r)) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

/-- Live inductive sweep 3: leftward `mAR` across `11^k` (`2*k` raw steps). -/
theorem step_C_L1_sweep (k : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep tm323 (((([1, 1] : List (Fin 2)) ^ k) +> l) <{{2}} r) (2 * k) =
      some (l <{{2}} ((([1, 1] : List (Fin 2)) ^ k) +> r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left ([1, 1] : List (Fin 2)) k, append_assoc_lb]
      have h1 := step_C_11 ((([1, 1] : List (Fin 2)) ^ k) +> l) r
      have h2 := ih (([1, 1] : List (Fin 2)) +> r)
      have hpow : (([1, 1] : List (Fin 2)) ^ k) +> (([1, 1] : List (Fin 2)) +> r) =
          (([1, 1] : List (Fin 2)) ^ (k + 1)) +> r := by
        rw [← append_assoc_lb, show ([1, 1] : List (Fin 2)) ^ (k + 1) = (([1, 1] : List (Fin 2)) ^ k) ++ [1, 1] by
          simpa [list_pow_one] using list_pow_add ([1, 1] : List (Fin 2)) k 1]
      rw [hpow] at h2
      rw [show 2 * (k + 1) = 2 + 2 * k by omega]
      exact ms_add h1 h2

private theorem step_C_10 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([1, 0] : List (Fin 2)) +> l) <{{2}} r) 3 =
      some ((([1, 1] : List (Fin 2)) +> l) {{0}}> r) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem dir_C_10 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([1, 0] : List (Fin 2)) +> l) <{{2}} r) 3 Dir.right := by
  refine ⟨⟨some 4, ⟨1, (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

/-- Live inductive sweep 4: `11*k` zigzag pump accelerating `A_R0_1 → C_L1_0 → A_R1_sweep` (`mBL → mBL`). -/
theorem step_A_R0_R1_sweep (k : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep tm323
      ((([1, 1] : List (Fin 2)) +> ((0 : Fin 2) >> l)) {{0}}> ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> r)))
      (11 * k) =
      some ((([1, 1] : List (Fin 2)) +> ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> l))) {{0}}> ((0 : Fin 2) >> r)) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left ([1] : List (Fin 2)) k, append_assoc_lb]
      have h1 := step_A_01 ((0 : Fin 2) >> l) ((([1] : List (Fin 2)) ^ k) +> r)
      have h2 := step_C_10 l (([1, 1, 0] : List (Fin 2)) +> ((([1] : List (Fin 2)) ^ k) +> r))
      have h3 := step_A_11 l ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> r))
      have hone : multiStep tm323
          ((([1, 1] : List (Fin 2)) +> ((0 : Fin 2) >> l)) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> r))) 11 =
          some ((([1, 1] : List (Fin 2)) +> ((0 : Fin 2) >> (1 : Fin 2) >> l)) {{0}}> ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> r))) :=
        ms_add h1 (ms_add h2 h3)
      have h2' := ih ((1 : Fin 2) >> l)
      have hpow : (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> l) =
          (([1] : List (Fin 2)) ^ (k + 1)) +> l := by
        rw [show (1 : Fin 2) >> l = [1] +> l from rfl, ← append_assoc_lb,
            show ([1] : List (Fin 2)) ^ (k + 1) = (([1] : List (Fin 2)) ^ k) ++ [1] by
              simpa [list_pow_one] using list_pow_add ([1] : List (Fin 2)) k 1]
      rw [hpow] at h2'
      rw [show 11 * (k + 1) = 11 + 11 * k by omega]
      exact ms_add hone h2'

private theorem step_C_010 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 1, 0] : List (Fin 2)) +> l) <{{2}} r) 3 =
      some (l <{{2}} (([0, 0, 1] : List (Fin 2)) +> r)) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_C_011 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 1, 1] : List (Fin 2)) +> l) <{{2}} r) 5 =
      some ((([1, 1, 0] : List (Fin 2)) +> l) {{0}}> r) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem dir_C_011 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([0, 1, 1] : List (Fin 2)) +> l) <{{2}} r) 5 Dir.right := by
  refine ⟨⟨some 4, ⟨1, (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_C_001 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 0, 1] : List (Fin 2)) +> l) <{{2}} r) 5 =
      some (l <{{2}} (([1, 1, 0] : List (Fin 2)) +> r)) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_C_000 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 0, 0] : List (Fin 2)) +> l) <{{2}} r) 6 =
      some ((([1, 1] : List (Fin 2)) +> l) {{0}}> ((0 : Fin 2) >> r)) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem dir_C_000 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([0, 0, 0] : List (Fin 2)) +> l) <{{2}} r) 6 Dir.right := by
  refine ⟨⟨some 4, ⟨1, (1 : Fin 2) >> l, (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

private theorem step_C_LV_one (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) <{{2}} r) 7 =
      some (l <{{2}} (([1, 1, 1, 1, 0, 0, 1] : List (Fin 2)) +> r)) := by
  simp only [ms_succ]
  simp only [multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some,
    Option.map, step, tm323, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
    ListBlank.append, zero_cons_default_lb]

/-- Live inductive sweep 5: leftward `mAR` across `RV^(d+1)` (`7*(d+1)` raw steps). -/
theorem step_C_LV (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep tm323
      (((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> l) <{{2}} r)
      (7 * (d + 1)) =
      some (l <{{2}} (([1, 1, 1, 1] : List (Fin 2)) +>
        ((([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d) +> (([0, 0, 1] : List (Fin 2)) +> r)))) := by
  induction d generalizing r with
  | zero =>
      have h0 : (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 0) = [] := rfl
      rw [h0]; simpa [list_pow_one, ListBlank.append] using step_C_LV_one l r
  | succ d ih =>
      rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (d + 1), append_assoc_lb]
      have h1 := step_C_LV_one ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> l) r
      have h2 := ih (([1, 1, 1, 1, 0, 0, 1] : List (Fin 2)) +> r)
      have hmid : (([0, 0, 1] : List (Fin 2)) +> (([1, 1, 1, 1, 0, 0, 1] : List (Fin 2)) +> r)) =
          (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 0, 1] : List (Fin 2)) +> r)) := rfl
      have hpow : (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d) ++ [0, 0, 1, 1, 1, 1, 1] =
          ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1) := by
        simpa [list_pow_one] using (list_pow_add ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) d 1).symm
      rw [hmid, ← append_assoc_lb (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d), hpow] at h2
      rw [show 7 * (d + 1 + 1) = 7 + 7 * (d + 1) by omega]
      exact ms_add h1 h2

-- 5 composed bounce lemmas + their exact `GLCFinalStepDir` witnesses
private theorem step_C_010101 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 1, 0, 1, 0, 1] : List (Fin 2)) +> l) <{{2}} r) 11 =
      some ((([1, 1, 1, 1, 1, 1] : List (Fin 2)) +> l) {{0}}> r) :=
  ms_add (step_C_010 (([1, 0, 1] : List (Fin 2)) +> l) r)
    (ms_add (step_C_10 ((1 : Fin 2) >> l) (([0, 0, 1] : List (Fin 2)) +> r))
            (step_A_001 ((1 : Fin 2) >> l) r))

private theorem dir_C_010101 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([0, 1, 0, 1, 0, 1] : List (Fin 2)) +> l) <{{2}} r) 11 Dir.right :=
  glcFinalStepDir_of_add
    (ms_add (step_C_010 (([1, 0, 1] : List (Fin 2)) +> l) r)
            (step_C_10 ((1 : Fin 2) >> l) (([0, 0, 1] : List (Fin 2)) +> r)))
    (by decide) (dir_A_001 ((1 : Fin 2) >> l) r)

private theorem step_C_01_LV (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) <{{2}} r) 6 =
      some ((([1, 1, 1, 1, 1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 0, 1] : List (Fin 2)) +> r)) :=
  ms_add (step_C_010 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) r)
         (step_C_10 (([1, 1, 1, 1] : List (Fin 2)) +> l) (([0, 0, 1] : List (Fin 2)) +> r))

private theorem dir_C_01_LV (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([0, 1, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) <{{2}} r) 6 Dir.right :=
  glcFinalStepDir_of_add
    (step_C_010 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) r)
    (by decide) (dir_C_10 (([1, 1, 1, 1] : List (Fin 2)) +> l) (([0, 0, 1] : List (Fin 2)) +> r))

private theorem step_C_010000 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 1, 0, 0, 0, 0] : List (Fin 2)) +> l) <{{2}} r) 9 =
      some ((([1, 1] : List (Fin 2)) +> l) {{0}}> (([0, 0, 0, 1] : List (Fin 2)) +> r)) :=
  ms_add (step_C_010 (([0, 0, 0] : List (Fin 2)) +> l) r)
         (step_C_000 l (([0, 0, 1] : List (Fin 2)) +> r))

private theorem dir_C_010000 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([0, 1, 0, 0, 0, 0] : List (Fin 2)) +> l) <{{2}} r) 9 Dir.right :=
  glcFinalStepDir_of_add
    (step_C_010 (([0, 0, 0] : List (Fin 2)) +> l) r)
    (by decide) (dir_C_000 l (([0, 0, 1] : List (Fin 2)) +> r))

private theorem step_C_0_LV (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) <{{2}} r) 10 =
      some ((([1, 1, 0, 1, 1] : List (Fin 2)) +> l) {{0}}> (([1, 1, 0] : List (Fin 2)) +> r)) :=
  ms_add (step_C_001 (([0, 1, 1, 1, 1] : List (Fin 2)) +> l) r)
         (step_C_011 (([1, 1] : List (Fin 2)) +> l) (([1, 1, 0] : List (Fin 2)) +> r))

private theorem dir_C_0_LV (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([0, 0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) +> l) <{{2}} r) 10 Dir.right :=
  glcFinalStepDir_of_add
    (step_C_001 (([0, 1, 1, 1, 1] : List (Fin 2)) +> l) r)
    (by decide) (dir_C_011 (([1, 1] : List (Fin 2)) +> l) (([1, 1, 0] : List (Fin 2)) +> r))

private theorem step_C_0_01010101 (l r : ListBlank (Fin 2)) :
    multiStep tm323 ((([0, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) +> l) <{{2}} r) 16 =
      some ((([1, 1, 1, 1, 1, 1] : List (Fin 2)) +> l) {{0}}> (([1, 1, 0] : List (Fin 2)) +> r)) :=
  ms_add (step_C_001 (([0, 1, 0, 1, 0, 1] : List (Fin 2)) +> l) r)
         (step_C_010101 l (([1, 1, 0] : List (Fin 2)) +> r))

private theorem dir_C_0_01010101 (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir tm323 ((([0, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) +> l) <{{2}} r) 16 Dir.right :=
  glcFinalStepDir_of_add
    (step_C_001 (([0, 1, 0, 1, 0, 1] : List (Fin 2)) +> l) r)
    (by decide) (dir_C_010101 l (([1, 1, 0] : List (Fin 2)) +> r))

-- ============================================================================
-- Section 6: Exact `stackRecordBitLen`, `CounterHalfUpdate`, & `StrictCounterProgress`
-- ============================================================================

private theorem huL_A {xs xs' : List (TokR × ℕ)} (u v rest : List (TokR × ℕ))
    (h1 : xs = u ++ rest) (h2 : xs' = v ++ rest)
    {rd wr : ℕ} (hrd : rd = stackRecordBitLen specR u) (hwr : wr = stackRecordBitLen specR v) :
    CounterHalfUpdate specR xs xs' rd wr false :=
  Or.inl ⟨u, v, rest, h1, h2, hrd, hwr, rfl⟩

private theorem huR_A {xs xs' : List (TokL × ℕ)} (u v rest : List (TokL × ℕ))
    (h1 : xs = u ++ rest) (h2 : xs' = v ++ rest)
    {rd wr : ℕ} (hrd : rd = stackRecordBitLen specL u) (hwr : wr = stackRecordBitLen specL v) :
    CounterHalfUpdate specL xs xs' rd wr false :=
  Or.inl ⟨u, v, rest, h1, h2, hrd, hwr, rfl⟩

private theorem huL_A0 {xs xs' : List (TokR × ℕ)} (u v rest : List (TokR × ℕ))
    (h1 : xs = u ++ rest) (h2 : xs' = v ++ rest) :
    CounterHalfUpdate specR xs xs' (stackRecordBitLen specR u) (stackRecordBitLen specR v) false :=
  Or.inl ⟨u, v, rest, h1, h2, rfl, rfl, rfl⟩

private theorem huR_A0 {xs xs' : List (TokL × ℕ)} (u v rest : List (TokL × ℕ))
    (h1 : xs = u ++ rest) (h2 : xs' = v ++ rest) :
    CounterHalfUpdate specL xs xs' (stackRecordBitLen specL u) (stackRecordBitLen specL v) false :=
  Or.inl ⟨u, v, rest, h1, h2, rfl, rfl, rfl⟩

private theorem hu_caseB_raw {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (rest : List (Tok × ℕ))
    (hs : 1 ≤ spec.stride t) :
    CounterHalfUpdate spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest)
      (stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length)
      (stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length)
      (decide (d' < d ∧ 2 ≤ d)) :=
  Or.inr ⟨u, v, t, d, d', rest, rfl, rfl, hs, rfl, rfl, rfl⟩

private theorem hu_caseB {Tok : Type*} {spec : CounterRecordSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} (u v : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (rest : List (Tok × ℕ))
    (h1 : xs = u ++ (t, d) :: rest) (h2 : xs' = v ++ (t, d') :: rest)
    (hs : 1 ≤ spec.stride t) :
    CounterHalfUpdate spec xs xs'
      (stackRecordBitLen spec u + (d - d') * spec.stride t * (spec.body t).length)
      (stackRecordBitLen spec v + (d' - d) * spec.stride t * (spec.body t).length)
      (decide (d' < d ∧ 2 ≤ d)) := by
  subst h1; subst h2; exact hu_caseB_raw spec u v t d d' rest hs


private theorem hu_eq {Tok : Type*} {spec : CounterRecordSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd₁ wr₁ rd₂ wr₂ : ℕ} {p₁ p₂ : Bool}
    (h : CounterHalfUpdate spec xs xs' rd₁ wr₁ p₁)
    (hrd : rd₁ = rd₂) (hwr : wr₁ = wr₂) (hp : p₁ = p₂) :
    CounterHalfUpdate spec xs xs' rd₂ wr₂ p₂ := by
  rw [← hrd, ← hwr, ← hp]; exact h

private theorem hu_id {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    CounterHalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_prepend {Tok : Type*} {spec : CounterRecordSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {peel : Bool}
    (uPre vPre : List (Tok × ℕ))
    (h : CounterHalfUpdate spec xs xs' rd wr peel) :
    CounterHalfUpdate spec (uPre ++ xs) (vPre ++ xs')
      (stackRecordBitLen spec uPre + rd) (stackRecordBitLen spec vPre + wr) peel := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hs, hrd, hwr, hp⟩
  · refine Or.inl ⟨uPre ++ u, vPre ++ v, rest, ?_, ?_, ?_, ?_, hp⟩
    · rw [h1, List.append_assoc]
    · rw [h2, List.append_assoc]
    · rw [stackBitLen_append, hrd]
    · rw [stackBitLen_append, hwr]
  · refine Or.inr ⟨uPre ++ u, vPre ++ v, t, d, d', rest, ?_, ?_, hs, ?_, ?_, hp⟩
    · rw [h1, List.append_assoc]
    · rw [h2, List.append_assoc]
    · rw [stackBitLen_append, hrd, Nat.add_assoc]
    · rw [stackBitLen_append, hwr, Nat.add_assoc]

-- Exact `stackRecordBitLen` conservation lemmas (`L`)
private theorem bitLen_pushLV (k : ℕ) (L : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushLV k L) = stackRecordBitLen specR L + 7 * (k + 1) := by
  cases L with
  | nil => simp [pushLV, stackRecordBitLen, recLenL_LV]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushLV, stackRecordBitLen, recLenL_LV] <;> omega

private theorem bitLen_pushL1n (k : ℕ) (L : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushL1n k L) = stackRecordBitLen specR L + (k + 1) := by
  cases L with
  | nil => simp [pushL1n, stackRecordBitLen, recLenL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushL1n, stackRecordBitLen, recLenL_L1] <;> omega

private theorem bitLen_pushL01 (k : ℕ) (L : List (TokR × ℕ)) :
    stackRecordBitLen specR (pushL01 k L) = stackRecordBitLen specR L + 2 * (k + 1) := by
  cases L with
  | nil => simp [pushL01, stackRecordBitLen, recLenL_L01]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV | R0 => simp [pushL01, stackRecordBitLen, recLenL_L01]; omega
      | R1 =>
          match d with
          | 0 | 1 => simp [pushL01, stackRecordBitLen, recLenL_L01]; omega
          | m + 2 =>
              match k with
              | 0 => simp [pushL01, stackRecordBitLen, recLenL_L01]; omega
              | 1 =>
                  cases m <;> simp [pushL01, bitLen_pushLV, stackRecordBitLen, recLenL_L1] <;> omega
              | k' + 2 =>
                  cases m <;> simp [pushL01, bitLen_pushLV, stackRecordBitLen, recLenL_L01, recLenL_L1] <;> omega
      | R01 =>
          cases d with
          | succ d' => simp [pushL01, stackRecordBitLen, recLenL_L01]; omega
          | zero =>
              cases rest with
              | nil => simp [pushL01, stackRecordBitLen, recLenL_L01]; omega
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | RV | R01 | R0 => simp [pushL01, stackRecordBitLen, recLenL_L01]; omega
                  | R1 =>
                      match dg with
                      | 0 | 1 => simp [pushL01, stackRecordBitLen, recLenL_L01]; omega
                      | m + 2 =>
                          cases k <;> (cases m <;> simp [pushL01, bitLen_pushLV, stackRecordBitLen, recLenL_L01, recLenL_L1] <;> omega)

-- Exact `stackRecordBitLen` conservation lemmas (`R`)
private theorem bitLen_pushRW (k : ℕ) (R : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushRW k R) = stackRecordBitLen specL R + 7 * (k + 1) := by
  cases R with
  | nil => simp [pushRW, stackRecordBitLen, recLenR_RW]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushRW, stackRecordBitLen, recLenR_RW] <;> omega

private theorem bitLen_pushR1n (k : ℕ) (R : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushR1n k R) = stackRecordBitLen specL R + (k + 1) := by
  cases R with
  | nil => simp [pushR1n, stackRecordBitLen, recLenR_R1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushR1n, stackRecordBitLen, recLenR_R1] <;> omega

private theorem bitLen_pushR0_ne {R : List (TokL × ℕ)} (hne : R ≠ []) :
    stackRecordBitLen specL (pushR0 R) = stackRecordBitLen specL R + 1 := by
  cases R with
  | nil => exact absurd rfl hne
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW | L1 => simp [pushR0, stackRecordBitLen, recLenR_R0]; omega
      | L0 =>
          cases d with
          | succ d' => simp [pushR0, stackRecordBitLen, recLenR_R0]; omega
          | zero =>
              cases rest with
              | nil => simp [pushR0, stackRecordBitLen, recLenR_R0]
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | LW | L0 => simp [pushR0, stackRecordBitLen, recLenR_R0]; omega
                  | L1 =>
                      match dg with
                      | 0 | 1 | 2 | 3 => simp [pushR0, stackRecordBitLen, recLenR_R0]; omega
                      | m + 4 =>
                          cases m <;> simp [pushR0, bitLen_pushRW, stackRecordBitLen, recLenR_R0, recLenR_R1] <;> omega

private theorem bitLen_pushR110_ne {R : List (TokL × ℕ)} (hne : R ≠ []) :
    stackRecordBitLen specL (pushR110 R) = stackRecordBitLen specL R + 3 := by
  simp only [pushR110, bitLen_pushR1n, bitLen_pushR0_ne hne]

private theorem pushR1n_ne_nil (k : ℕ) (R : List (TokL × ℕ)) : pushR1n k R ≠ [] := by
  cases R with
  | nil => simp [pushR1n]
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushR1n]

private theorem pushR0_ne_nil {R : List (TokL × ℕ)} (hne : R ≠ []) : pushR0 R ≠ [] := by
  cases R with
  | nil => exact absurd rfl hne
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW | L1 => simp [pushR0]
      | L0 =>
          cases d with
          | succ _ => simp [pushR0]
          | zero =>
              cases rest with
              | nil => simp [pushR0]
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | LW | L0 => simp [pushR0]
                  | L1 =>
                      match dg with
                      | 0 | 1 | 2 | 3 => simp [pushR0]
                      | m + 4 =>
                          cases m with
                          | zero =>
                              cases tail with
                              | nil => simp [pushR0, pushRW]
                              | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> simp [pushR0, pushRW]
                          | succ _ => simp [pushR0, pushRW]

private theorem bitLen_pushR001 (R : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushR001 R) = stackRecordBitLen specL R + 3 := by
  have h1 := pushR1n_ne_nil 0 R
  have h2 := pushR0_ne_nil h1
  simp only [pushR001, bitLen_pushR0_ne h2, bitLen_pushR0_ne h1, bitLen_pushR1n]

private theorem bitLen_pushR0001 (R : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushR0001 R) = stackRecordBitLen specL R + 4 := by
  have h1 : pushR001 R ≠ [] := pushR0_ne_nil (pushR0_ne_nil (pushR1n_ne_nil 0 R))
  simp only [pushR0001, bitLen_pushR0_ne h1, bitLen_pushR001]

private theorem bitLen_pushRFromLV (k : ℕ) (R : List (TokL × ℕ)) :
    stackRecordBitLen specL (pushRFromLV k R) = stackRecordBitLen specL R + 7 * (k + 1) := by
  unfold pushRFromLV
  cases k with
  | zero => simp [bitLen_pushR1n, bitLen_pushR001]
  | succ k' => simp [bitLen_pushR1n, bitLen_pushRW, bitLen_pushR001]; omega

-- Universal `CounterHalfUpdate` lemmas (`L` side)
private theorem hu_pushLV (k : ℕ) (L : List (TokR × ℕ)) :
    CounterHalfUpdate specR L (pushLV k L) 0 (7 * (k + 1)) false := by
  cases L with
  | nil => exact huL_A [] [(.RV, k)] [] rfl rfl rfl (by simp [stackRecordBitLen, recLenL_LV])
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV =>
          have h := hu_caseB (spec := specR) [] [] .RV d (d + k + 1) rest rfl rfl (by decide)
          exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
      | R01 | R1 | R0 =>
          exact huL_A [] [(.RV, k)] _ rfl rfl rfl (by simp [stackRecordBitLen, recLenL_LV])

private theorem hu_pushL1n (k : ℕ) (L : List (TokR × ℕ)) :
    CounterHalfUpdate specR L (pushL1n k L) 0 (k + 1) false := by
  cases L with
  | nil => exact huL_A [] [(.R1, k)] [] rfl rfl rfl (by simp [stackRecordBitLen, recLenL_L1])
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          have h := hu_caseB (spec := specR) [] [] .R1 d (d + k + 1) rest rfl rfl (by decide)
          exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
      | RV | R01 | R0 =>
          exact huL_A [] [(.R1, k)] _ rfl rfl rfl (by simp [stackRecordBitLen, recLenL_L1])

private theorem hu_pushL01 (k : ℕ) (L : List (TokR × ℕ)) :
    ∃ rd wr peel, CounterHalfUpdate specR L (pushL01 k L) rd wr peel ∧
      rd ≤ 5 ∧ wr ≤ 2 * (k + 1) + 5 := by
  cases L with
  | nil =>
      refine ⟨0, 2 * (k + 1), false,
        huL_A [] [(.R01, k)] [] rfl rfl rfl (by simp [stackRecordBitLen, recLenL_L01]), by omega, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV | R0 =>
          refine ⟨0, 2 * (k + 1), false,
            huL_A [] [(.R01, k)] _ rfl rfl rfl (by simp [stackRecordBitLen, recLenL_L01]), by omega, by omega⟩
      | R1 =>
          match d with
          | 0 =>
              refine ⟨0, 2 * (k + 1), false,
                huL_A [] [(.R01, k)] ((.R1, 0) :: rest) rfl rfl rfl (by simp [stackRecordBitLen, recLenL_L01]), by omega, by omega⟩
          | 1 =>
              refine ⟨0, 2 * (k + 1), false,
                huL_A [] [(.R01, k)] ((.R1, 1) :: rest) rfl rfl rfl (by simp [stackRecordBitLen, recLenL_L01]), by omega, by omega⟩
          | m + 2 =>
              match k with
              | 0 =>
                  refine ⟨0, 2, false,
                    huL_A [] [(.R01, 0)] ((.R1, m + 2) :: rest) rfl rfl rfl (by simp [stackRecordBitLen, recLenL_L01]), by omega, by omega⟩
              | 1 =>
                  cases m with
                  | zero =>
                      have h := hu_prepend [(.R1, 2)] [] (hu_pushLV 0 rest)
                      refine ⟨3, 7, false, ?_, by omega, by omega⟩
                      simpa [pushL01, stackRecordBitLen, recLenL_L1] using h
                  | succ m' =>
                      have h := hu_caseB (spec := specR) [] [(.RV, 0)] .R1 (m' + 3) m' rest rfl rfl (by decide)
                      refine ⟨3, 7, decide (m' < m' + 3 ∧ 2 ≤ m' + 3), ?_, by omega, by omega⟩
                      simp only [pushL01, pushLV]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) rfl
              | k' + 2 =>
                  cases m with
                  | zero =>
                      have h := hu_prepend [(.R1, 2)] [(.R01, k')] (hu_pushLV 0 rest)
                      refine ⟨3, 2 * (k' + 1) + 7, false, ?_, by omega, by omega⟩
                      simpa [pushL01, stackRecordBitLen, recLenL_L1, recLenL_L01] using h
                  | succ m' =>
                      have h := hu_caseB (spec := specR) [] [(.R01, k'), (.RV, 0)] .R1 (m' + 3) m' rest rfl rfl (by decide)
                      refine ⟨3, 2 * (k' + 1) + 7, decide (m' < m' + 3 ∧ 2 ≤ m' + 3), ?_, by omega, by omega⟩
                      simp only [pushL01, pushLV]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) rfl
      | R01 =>
          cases d with
          | succ d' =>
              have h := hu_caseB (spec := specR) [] [] .R01 (d' + 1) (d' + 1 + k + 1) rest rfl rfl (by decide)
              refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
              simp only [pushL01]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
          | zero =>
              cases rest with
              | nil =>
                  have h := hu_caseB (spec := specR) [] [] .R01 0 (k + 1) [] rfl rfl (by decide)
                  refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
                  simp only [pushL01, Nat.zero_add]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp)
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | RV =>
                      have h := hu_caseB (spec := specR) [] [] .R01 0 (k + 1) ((.RV, dg) :: tail) rfl rfl (by decide)
                      refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
                      simp only [pushL01, Nat.zero_add]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp)
                  | R01 =>
                      have h := hu_caseB (spec := specR) [] [] .R01 0 (k + 1) ((.R01, dg) :: tail) rfl rfl (by decide)
                      refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
                      simp only [pushL01, Nat.zero_add]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp)
                  | R0 =>
                      have h := hu_caseB (spec := specR) [] [] .R01 0 (k + 1) ((.R0, dg) :: tail) rfl rfl (by decide)
                      refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
                      simp only [pushL01, Nat.zero_add]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp)
                  | R1 =>
                      match dg with
                      | 0 =>
                          have h := hu_caseB (spec := specR) [] [] .R01 0 (k + 1) ((.R1, 0) :: tail) rfl rfl (by decide)
                          refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
                          simp only [pushL01, Nat.zero_add]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp)
                      | 1 =>
                          have h := hu_caseB (spec := specR) [] [] .R01 0 (k + 1) ((.R1, 1) :: tail) rfl rfl (by decide)
                          refine ⟨0, 2 * (k + 1), false, ?_, by omega, by omega⟩
                          simp only [pushL01, Nat.zero_add]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp)
                      | m + 2 =>
                          cases k with
                          | zero =>
                              cases m with
                              | zero =>
                                  have h := hu_prepend [(.R01, 0), (.R1, 2)] [] (hu_pushLV 0 tail)
                                  refine ⟨5, 7, false, ?_, by omega, by omega⟩
                                  simpa [pushL01, stackRecordBitLen, recLenL_L01, recLenL_L1] using h
                              | succ m' =>
                                  have h := hu_caseB (spec := specR) [(.R01, 0)] [(.RV, 0)] .R1 (m' + 3) m' tail rfl rfl (by decide)
                                  refine ⟨5, 7, decide (m' < m' + 3 ∧ 2 ≤ m' + 3), ?_, by omega, by omega⟩
                                  simp only [pushL01, pushLV]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) rfl
                          | succ k' =>
                              cases m with
                              | zero =>
                                  have h := hu_prepend [(.R01, 0), (.R1, 2)] [(.R01, k')] (hu_pushLV 0 tail)
                                  refine ⟨5, 2 * (k' + 1) + 7, false, ?_, by omega, by omega⟩
                                  simpa [pushL01, stackRecordBitLen, recLenL_L01, recLenL_L1] using h
                              | succ m' =>
                                  have h := hu_caseB (spec := specR) [(.R01, 0)] [(.R01, k'), (.RV, 0)] .R1 (m' + 3) m' tail rfl rfl (by decide)
                                  refine ⟨5, 2 * (k' + 1) + 7, decide (m' < m' + 3 ∧ 2 ≤ m' + 3), ?_, by omega, by omega⟩
                                  simp only [pushL01, pushLV]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) rfl

private theorem hu_pushL_101111 (L : List (TokR × ℕ)) :
    CounterHalfUpdate specR L (pushL_101111 L) 0 6 false := by
  cases L with
  | nil => exact huL_A [] [(.R1, 0), (.R01, 0), (.R1, 2)] [] rfl rfl rfl (by decide)
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          have h := hu_caseB (spec := specR) [] [(.R1, 0), (.R01, 0)] .R1 d (d + 3) rest rfl rfl (by decide)
          have heq : pushL_101111 ((.R1, d) :: rest) = (.R1, 0) :: (.R01, 0) :: (.R1, d + 3) :: rest := by
            simp [pushL_101111, pushL1n, pushL0, pushL01]
          rw [heq]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
      | RV => exact huL_A [] [(.R1, 0), (.R01, 0), (.R1, 2)] ((.RV, d) :: rest) rfl rfl rfl (by decide)
      | R01 => exact huL_A [] [(.R1, 0), (.R01, 0), (.R1, 2)] ((.R01, d) :: rest) rfl rfl rfl (by decide)
      | R0 => exact huL_A [] [(.R1, 0), (.R01, 0), (.R1, 2)] ((.R0, d) :: rest) rfl rfl rfl (by decide)

private theorem hu_pushL_011 (L : List (TokR × ℕ)) :
    CounterHalfUpdate specR L (pushL_011 L) 0 3 false := by
  cases L with
  | nil => exact huL_A [] [(.R01, 0), (.R1, 0)] [] rfl rfl rfl (by decide)
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          have h := hu_caseB (spec := specR) [] [(.R01, 0)] .R1 d (d + 1) rest rfl rfl (by decide)
          have heq : pushL_011 ((.R1, d) :: rest) = (.R01, 0) :: (.R1, d + 1) :: rest := by
            simp [pushL_011, pushL1n, pushL0, pushL01]
          rw [heq]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
      | RV => exact huL_A [] [(.R01, 0), (.R1, 0)] ((.RV, d) :: rest) rfl rfl rfl (by decide)
      | R01 => exact huL_A [] [(.R01, 0), (.R1, 0)] ((.R01, d) :: rest) rfl rfl rfl (by decide)
      | R0 => exact huL_A [] [(.R01, 0), (.R1, 0)] ((.R0, d) :: rest) rfl rfl rfl (by decide)

private theorem pushL_101111_head_eq (L : List (TokR × ℕ)) :
    match L with
    | (.R1, m) :: t => pushL_101111 L = (.R1, 0) :: (.R01, 0) :: (.R1, m + 3) :: t
    | _ => pushL_101111 L = (.R1, 0) :: (.R01, 0) :: (.R1, 2) :: L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RV | R01 | R0 => rfl
      | R1 =>
          simp [pushL_101111, pushL1n, pushL0, pushL01]

/-- Universal `CounterHalfUpdate` + strict growth lemma for the `11 * (d1 + 1)` `A_R0_R1_sweep` `L`-side update! -/
private theorem hu_A_R0_R1_L (d1 : ℕ) {L : List (TokR × ℕ)}
    (hne : ∀ m r, L ≠ (.R1, m) :: r) (hval : validL L = true) :
    ∃ rd wr peel,
      CounterHalfUpdate specR L (pushL0 (pushL1n d1 (popL0_tail L))) rd wr peel ∧
      rd ≤ 7 ∧ wr ≤ d1 + 8 ∧
      stackRecordBitLen specR L < stackRecordBitLen specR (pushL0 (pushL1n d1 (popL0_tail L))) := by
  cases L with
  | nil =>
      cases d1 with
      | zero =>
          refine ⟨0, 2, false, huL_A [] [(.R01, 0)] [] rfl rfl rfl (by decide), by omega, by omega, by decide⟩
      | succ d1' =>
          have heq : pushL0 (pushL1n (d1' + 1) (popL0_tail [])) = [(.R01, 0), (.R1, d1')] := by
            simp [popL0_tail, pushL1n, pushL0, pushL01]
          rw [heq]
          refine ⟨0, d1' + 3, false, huL_A [] [(.R01, 0), (.R1, d1')] [] rfl rfl rfl
            (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega), by omega, by omega,
            by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (hne d rest)
      | R0 =>
          cases d with
          | zero =>
              have hnotL1 : ∀ m r, rest ≠ (.R1, m) :: r := by
                intro m r h; subst h; simp [validL] at hval
              have hpush : pushL1n d1 rest = (.R1, d1) :: rest := by
                cases rest with
                | nil => rfl
                | cons g gs =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | R1 => exact absurd rfl (hnotL1 dg gs)
                    | RV | R01 | R0 => rfl
              simp only [popL0_tail, hpush]
              cases d1 with
              | zero =>
                  obtain ⟨rd', wr', p', hu', hrd', hwr'⟩ := hu_pushL01 0 rest
                  have hp := hu_prepend [(.R0, 0)] [] hu'
                  refine ⟨1 + rd', wr', p', ?_, by omega, by omega, ?_⟩
                  · simpa [pushL0, stackRecordBitLen, recLenL_L0] using hp
                  · simp only [pushL0, bitLen_pushL01, stackRecordBitLen, recLenL_L0]; omega
              | succ d1' =>
                  have heq : pushL0 ((.R1, d1' + 1) :: rest) = (.R01, 0) :: (.R1, d1') :: rest := by
                    simp [pushL0, pushL01]
                  rw [heq]
                  refine ⟨1, d1' + 3, false, huL_A [(.R0, 0)] [(.R01, 0), (.R1, d1')] rest rfl rfl
                    (by simp [stackRecordBitLen, recLenL_L0])
                    (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                    by omega, by omega, by simp [stackRecordBitLen, recLenL_L0, recLenL_L01, recLenL_L1]; omega⟩
          | succ d' =>
              cases d1 with
              | zero =>
                  have h := hu_caseB (spec := specR) [] [(.R01, 0)] .R0 (d' + 1) d' rest rfl rfl (by decide)
                  refine ⟨1, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega, ?_⟩
                  · simp only [popL0_tail, pushL1n, pushL0, pushL01]; exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) rfl
                  · simp [popL0_tail, pushL1n, pushL0, pushL01, stackRecordBitLen, recLenL_L0, recLenL_L01]; omega
              | succ d1' =>
                  have heq : pushL0 (pushL1n (d1' + 1) (popL0_tail ((.R0, d' + 1) :: rest))) =
                      (.R01, 0) :: (.R1, d1') :: (.R0, d') :: rest := by
                    simp [popL0_tail, pushL1n, pushL0, pushL01]
                  rw [heq]
                  have h := hu_caseB (spec := specR) [] [(.R01, 0), (.R1, d1')] .R0 (d' + 1) d' rest rfl rfl (by decide)
                  refine ⟨1, d1' + 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) rfl, by omega, by omega,
                    by simp [stackRecordBitLen, recLenL_L0, recLenL_L01, recLenL_L1]; omega⟩
      | R01 =>
          cases d with
          | zero =>
              cases rest with
              | nil =>
                  have heq : pushL0 (pushL1n d1 (popL0_tail [(.R01, 0)])) = [(.R01, 0), (.R1, d1)] := by
                    simp [popL0_tail, pushL1n, pushL0, pushL01]
                  rw [heq]
                  refine ⟨2, d1 + 3, false, huL_A [(.R01, 0)] [(.R01, 0), (.R1, d1)] [] rfl rfl
                    (by simp [stackRecordBitLen, recLenL_L01])
                    (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                    by omega, by omega, by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega⟩
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R1 =>
                      have heq : pushL0 (pushL1n d1 (popL0_tail ((.R01, 0) :: (.R1, dg) :: tail))) =
                          (.R01, 0) :: (.R1, dg + d1 + 1) :: tail := by
                        simp [popL0_tail, pushL1n, pushL0, pushL01]; omega
                      rw [heq]
                      have h := hu_caseB (spec := specR) [(.R01, 0)] [(.R01, 0)] .R1 dg (dg + d1 + 1) tail rfl rfl (by decide)
                      refine ⟨2, d1 + 3, false, ?_, by omega, by omega, ?_⟩
                      · exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
                      · simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
                  | RV =>
                      have heq : pushL0 (pushL1n d1 (popL0_tail ((.R01, 0) :: (.RV, dg) :: tail))) =
                          (.R01, 0) :: (.R1, d1) :: (.RV, dg) :: tail := by
                        simp [popL0_tail, pushL1n, pushL0, pushL01]
                      rw [heq]
                      refine ⟨2, d1 + 3, false, huL_A [(.R01, 0)] [(.R01, 0), (.R1, d1)] ((.RV, dg) :: tail) rfl rfl
                        (by simp [stackRecordBitLen, recLenL_L01])
                        (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                        by omega, by omega, by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega⟩
                  | R01 =>
                      have heq : pushL0 (pushL1n d1 (popL0_tail ((.R01, 0) :: (.R01, dg) :: tail))) =
                          (.R01, 0) :: (.R1, d1) :: (.R01, dg) :: tail := by
                        simp [popL0_tail, pushL1n, pushL0, pushL01]
                      rw [heq]
                      refine ⟨2, d1 + 3, false, huL_A [(.R01, 0)] [(.R01, 0), (.R1, d1)] ((.R01, dg) :: tail) rfl rfl
                        (by simp [stackRecordBitLen, recLenL_L01])
                        (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                        by omega, by omega, by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega⟩
                  | R0 =>
                      have heq : pushL0 (pushL1n d1 (popL0_tail ((.R01, 0) :: (.R0, dg) :: tail))) =
                          (.R01, 0) :: (.R1, d1) :: (.R0, dg) :: tail := by
                        simp [popL0_tail, pushL1n, pushL0, pushL01]
                      rw [heq]
                      refine ⟨2, d1 + 3, false, huL_A [(.R01, 0)] [(.R01, 0), (.R1, d1)] ((.R0, dg) :: tail) rfl rfl
                        (by simp [stackRecordBitLen, recLenL_L01])
                        (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                        by omega, by omega, by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega⟩
          | succ d' =>
              have heq : pushL0 (pushL1n d1 (popL0_tail ((.R01, d' + 1) :: rest))) =
                  (.R01, 0) :: (.R1, d1) :: (.R01, d') :: rest := by
                simp [popL0_tail, pushL1n, pushL0, pushL01]
              rw [heq]
              have h := hu_caseB (spec := specR) [] [(.R01, 0), (.R1, d1)] .R01 (d' + 1) d' rest rfl rfl (by decide)
              refine ⟨2, d1 + 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) rfl, by omega, by omega,
                by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega⟩
      | RV =>
          cases d with
          | zero =>
              have hp1 := pushL_101111_head_eq rest
              cases rest with
              | nil =>
                  simp only [popL0_tail, hp1]
                  have heq : pushL0 (pushL1n d1 [(.R1, 0), (.R01, 0), (.R1, 2)]) =
                      [(.R01, 0), (.R1, d1), (.R01, 0), (.R1, 2)] := by
                    simp [pushL1n, pushL0, pushL01]
                  rw [heq]
                  refine ⟨7, d1 + 8, false, huL_A [(.RV, 0)] [(.R01, 0), (.R1, d1), (.R01, 0), (.R1, 2)] [] rfl rfl
                    (by simp [stackRecordBitLen, recLenL_LV])
                    (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                    by omega, by omega, by simp [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1]; omega⟩
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R1 =>
                      simp only [popL0_tail, hp1]
                      have heq : pushL0 (pushL1n d1 ((.R1, 0) :: (.R01, 0) :: (.R1, dg + 3) :: tail)) =
                          (.R01, 0) :: (.R1, d1) :: (.R01, 0) :: (.R1, dg + 3) :: tail := by
                        simp [pushL1n, pushL0, pushL01]
                      rw [heq]
                      have h := hu_caseB (spec := specR) [(.RV, 0)] [(.R01, 0), (.R1, d1), (.R01, 0)] .R1 dg (dg + 3) tail rfl rfl (by decide)
                      refine ⟨7, d1 + 8, false, ?_, by omega, by omega, ?_⟩
                      · exact hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
                      · simp [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1]; omega
                  | RV =>
                      simp only [popL0_tail, hp1]
                      have heq : pushL0 (pushL1n d1 ((.R1, 0) :: (.R01, 0) :: (.R1, 2) :: (.RV, dg) :: tail)) =
                          (.R01, 0) :: (.R1, d1) :: (.R01, 0) :: (.R1, 2) :: (.RV, dg) :: tail := by
                        simp [pushL1n, pushL0, pushL01]
                      rw [heq]
                      refine ⟨7, d1 + 8, false, huL_A [(.RV, 0)] [(.R01, 0), (.R1, d1), (.R01, 0), (.R1, 2)] ((.RV, dg) :: tail) rfl rfl
                        (by simp [stackRecordBitLen, recLenL_LV])
                        (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                        by omega, by omega, by simp [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1]; omega⟩
                  | R01 =>
                      simp only [popL0_tail, hp1]
                      have heq : pushL0 (pushL1n d1 ((.R1, 0) :: (.R01, 0) :: (.R1, 2) :: (.R01, dg) :: tail)) =
                          (.R01, 0) :: (.R1, d1) :: (.R01, 0) :: (.R1, 2) :: (.R01, dg) :: tail := by
                        simp [pushL1n, pushL0, pushL01]
                      rw [heq]
                      refine ⟨7, d1 + 8, false, huL_A [(.RV, 0)] [(.R01, 0), (.R1, d1), (.R01, 0), (.R1, 2)] ((.R01, dg) :: tail) rfl rfl
                        (by simp [stackRecordBitLen, recLenL_LV])
                        (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                        by omega, by omega, by simp [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1]; omega⟩
                  | R0 =>
                      simp only [popL0_tail, hp1]
                      have heq : pushL0 (pushL1n d1 ((.R1, 0) :: (.R01, 0) :: (.R1, 2) :: (.R0, dg) :: tail)) =
                          (.R01, 0) :: (.R1, d1) :: (.R01, 0) :: (.R1, 2) :: (.R0, dg) :: tail := by
                        simp [pushL1n, pushL0, pushL01]
                      rw [heq]
                      refine ⟨7, d1 + 8, false, huL_A [(.RV, 0)] [(.R01, 0), (.R1, d1), (.R01, 0), (.R1, 2)] ((.R0, dg) :: tail) rfl rfl
                        (by simp [stackRecordBitLen, recLenL_LV])
                        (by simp [stackRecordBitLen, recLenL_L01, recLenL_L1]; try omega),
                        by omega, by omega, by simp [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1]; omega⟩
          | succ d' =>
              have hp1 : pushL_101111 ((.RV, d') :: rest) = (.R1, 0) :: (.R01, 0) :: (.R1, 2) :: (.RV, d') :: rest := rfl
              simp only [popL0_tail, hp1]
              have heq : pushL0 (pushL1n d1 ((.R1, 0) :: (.R01, 0) :: (.R1, 2) :: (.RV, d') :: rest)) =
                  (.R01, 0) :: (.R1, d1) :: (.R01, 0) :: (.R1, 2) :: (.RV, d') :: rest := by
                simp [pushL1n, pushL0, pushL01]
              rw [heq]
              have h := hu_caseB (spec := specR) [] [(.R01, 0), (.R1, d1), (.R01, 0), (.R1, 2)] .RV (d' + 1) d' rest rfl rfl (by decide)
              refine ⟨7, d1 + 8, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) rfl, by omega, by omega,
                by simp [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1]; omega⟩

-- Universal `CounterHalfUpdate` lemmas (`R` side)
private theorem hu_pushRW (k : ℕ) (R : List (TokL × ℕ)) :
    CounterHalfUpdate specL R (pushRW k R) 0 (7 * (k + 1)) false := by
  cases R with
  | nil => exact huR_A [] [(.LW, k)] [] rfl rfl rfl (by simp [stackRecordBitLen, recLenR_RW])
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW =>
          have h := hu_caseB (spec := specL) [] [] .LW d (d + k + 1) rest rfl rfl (by decide)
          exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
      | L1 | L0 =>
          exact huR_A [] [(.LW, k)] _ rfl rfl rfl (by simp [stackRecordBitLen, recLenR_RW])

private theorem hu_pushR1n (k : ℕ) (R : List (TokL × ℕ)) :
    CounterHalfUpdate specL R (pushR1n k R) 0 (k + 1) false := by
  cases R with
  | nil => exact huR_A [] [(.L1, k)] [] rfl rfl rfl (by simp [stackRecordBitLen, recLenR_R1])
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          have h := hu_caseB (spec := specL) [] [] .L1 d (d + k + 1) rest rfl rfl (by decide)
          exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
      | LW | L0 =>
          exact huR_A [] [(.L1, k)] _ rfl rfl rfl (by simp [stackRecordBitLen, recLenR_R1])

private theorem hu_pushR0 (R : List (TokL × ℕ)) :
    ∃ rd wr peel, CounterHalfUpdate specL R (pushR0 R) rd wr peel ∧
      rd ≤ 6 ∧ wr ≤ 7 ∧ (R = [] → peel = false) := by
  cases R with
  | nil => exact ⟨0, 0, false, hu_id specL [], by omega, by omega, fun _ => rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW | L1 =>
          refine ⟨0, 1, false,
            huR_A [] [(.L0, 0)] _ rfl rfl rfl (by simp [stackRecordBitLen, recLenR_R0]),
            by omega, by omega, fun _ => rfl⟩
      | L0 =>
          cases d with
          | succ d' =>
              have h := hu_caseB (spec := specL) [] [] .L0 (d' + 1) (d' + 2) rest rfl rfl (by decide)
              refine ⟨0, 1, false, ?_, by omega, by omega, fun _ => rfl⟩
              simp only [pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp; try omega)
          | zero =>
              cases rest with
              | nil =>
                  refine ⟨1, 2, false, huR_A [(.L0, 0)] [(.L0, 1)] [] rfl rfl (by decide) (by decide),
                    by omega, by omega, fun _ => rfl⟩
              | cons g tail =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | LW | L0 =>
                      refine ⟨1, 2, false, huR_A [(.L0, 0)] [(.L0, 1)] _ rfl rfl (by decide) (by decide),
                        by omega, by omega, fun _ => rfl⟩
                  | L1 =>
                      match dg with
                      | 0 =>
                          refine ⟨1, 2, false, huR_A [(.L0, 0)] [(.L0, 1)] ((.L1, 0) :: tail) rfl rfl (by decide) (by decide),
                            by omega, by omega, fun _ => rfl⟩
                      | 1 =>
                          refine ⟨1, 2, false, huR_A [(.L0, 0)] [(.L0, 1)] ((.L1, 1) :: tail) rfl rfl (by decide) (by decide),
                            by omega, by omega, fun _ => rfl⟩
                      | 2 =>
                          refine ⟨1, 2, false, huR_A [(.L0, 0)] [(.L0, 1)] ((.L1, 2) :: tail) rfl rfl (by decide) (by decide),
                            by omega, by omega, fun _ => rfl⟩
                      | 3 =>
                          refine ⟨1, 2, false, huR_A [(.L0, 0)] [(.L0, 1)] ((.L1, 3) :: tail) rfl rfl (by decide) (by decide),
                            by omega, by omega, fun _ => rfl⟩
                      | m + 4 =>
                          cases m with
                          | zero =>
                              have h := hu_prepend [(.L0, 0), (.L1, 4)] [] (hu_pushRW 0 tail)
                              refine ⟨6, 7, false, ?_, by omega, by omega, fun _ => rfl⟩
                              simpa [pushR0, stackRecordBitLen, recLenR_R0, recLenR_R1] using h
                          | succ m' =>
                              have h := hu_caseB (spec := specL) [(.L0, 0)] [(.LW, 0)] .L1 (m' + 5) m' tail rfl rfl (by decide)
                              refine ⟨6, 7, decide (m' < m' + 5 ∧ 2 ≤ m' + 5), ?_, by omega, by omega, by simp⟩
                              simp only [pushR0, pushRW]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) rfl

private theorem hu_pushR110 (R : List (TokL × ℕ)) :
    ∃ rd wr peel, CounterHalfUpdate specL R (pushR110 R) rd wr peel ∧
      rd ≤ 6 ∧ wr ≤ 9 ∧ (R = [] → peel = false) := by
  cases R with
  | nil =>
      refine ⟨0, 2, false, huR_A [] [(.L1, 1)] [] rfl rfl rfl (by decide), by omega, by omega, fun _ => rfl⟩
  | cons f rest =>
      have hne : (f :: rest) ≠ [] := List.cons_ne_nil _ _
      have h0 : match pushR0 (f :: rest) with | (.L1, _) :: _ => False | _ => True := by
        rcases f with ⟨t, d⟩
        cases t with
        | LW | L1 => trivial
        | L0 =>
            cases d with
            | succ _ => trivial
            | zero =>
                cases rest with
                | nil => trivial
                | cons g tail =>
                    rcases g with ⟨tg, dg⟩
                    cases tg with
                    | LW | L0 => trivial
                    | L1 =>
                        match dg with
                        | 0 | 1 | 2 | 3 => trivial
                        | m + 4 =>
                            cases m with
                            | zero =>
                                cases tail with
                                | nil => trivial
                                | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> trivial
                            | succ _ => trivial
      have hpush : pushR110 (f :: rest) = (.L1, 1) :: pushR0 (f :: rest) := by
        unfold pushR110
        cases hres : pushR0 (f :: rest) with
        | nil => rfl
        | cons x xs =>
            rw [hres] at h0
            rcases x with ⟨tx, dx⟩
            cases tx with
            | L1 => exact False.elim h0
            | LW | L0 => rfl
      obtain ⟨rd, wr, peel, hu, hrd, hwr, _⟩ := hu_pushR0 (f :: rest)
      have hp := hu_prepend [] [(.L1, 1)] hu
      simp only [List.nil_append, List.cons_append] at hp; rw [← hpush] at hp
      refine ⟨rd, 2 + wr, peel, ?_, by omega, by omega, by simp⟩
      simpa [stackRecordBitLen, recLenR_R1] using hp

private theorem hu_pushR001 (R : List (TokL × ℕ)) :
    ∃ rd wr peel, CounterHalfUpdate specL R (pushR001 R) rd wr peel ∧ rd ≤ 4 ∧ wr ≤ 7 := by
  cases R with
  | nil =>
      refine ⟨0, 3, false, huR_A [] [(.L0, 1), (.L1, 0)] [] rfl rfl rfl (by decide), by omega, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW =>
          exact ⟨0, 3, false, huR_A [] [(.L0, 1), (.L1, 0)] ((.LW, d) :: rest) rfl rfl rfl (by decide), by omega, by omega⟩
      | L0 =>
          exact ⟨0, 3, false, huR_A [] [(.L0, 1), (.L1, 0)] ((.L0, d) :: rest) rfl rfl rfl (by decide), by omega, by omega⟩
      | L1 =>
          match d with
          | 0 =>
              have h := hu_caseB (spec := specL) [] [(.L0, 1)] .L1 0 1 rest rfl rfl (by decide)
              refine ⟨0, 3, false, ?_, by omega, by omega⟩
              simp only [pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
          | 1 =>
              have h := hu_caseB (spec := specL) [] [(.L0, 1)] .L1 1 2 rest rfl rfl (by decide)
              refine ⟨0, 3, false, ?_, by omega, by omega⟩
              simp only [pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
          | 2 =>
              have h := hu_caseB (spec := specL) [] [(.L0, 1)] .L1 2 3 rest rfl rfl (by decide)
              refine ⟨0, 3, false, ?_, by omega, by omega⟩
              simp only [pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
          | 3 =>
              have h := hu_prepend [(.L1, 3)] [] (hu_pushRW 0 rest)
              refine ⟨4, 7, false, ?_, by omega, by omega⟩
              simpa [pushR001, pushR1n, pushR0, stackRecordBitLen, recLenR_R1] using h
          | m + 4 =>
              have h := hu_caseB (spec := specL) [] [(.LW, 0)] .L1 (m + 4) m rest rfl rfl (by decide)
              refine ⟨4, 7, decide (m < m + 4 ∧ 2 ≤ m + 4), ?_, by omega, by omega⟩
              simp only [pushR001, pushR1n, pushR0, pushRW]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) rfl

private theorem hu_pushR0001 (R : List (TokL × ℕ)) :
    ∃ rd wr peel, CounterHalfUpdate specL R (pushR0001 R) rd wr peel ∧ rd ≤ 4 ∧ wr ≤ 8 := by
  cases R with
  | nil =>
      exact ⟨0, 4, false, huR_A [] [(.L0, 2), (.L1, 0)] [] rfl rfl rfl (by decide), by omega, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW =>
          exact ⟨0, 4, false, huR_A [] [(.L0, 2), (.L1, 0)] ((.LW, d) :: rest) rfl rfl rfl (by decide), by omega, by omega⟩
      | L0 =>
          exact ⟨0, 4, false, huR_A [] [(.L0, 2), (.L1, 0)] ((.L0, d) :: rest) rfl rfl rfl (by decide), by omega, by omega⟩
      | L1 =>
          match d with
          | 0 =>
              have h := hu_caseB (spec := specL) [] [(.L0, 2)] .L1 0 1 rest rfl rfl (by decide)
              refine ⟨0, 4, false, ?_, by omega, by omega⟩
              simp only [pushR0001, pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
          | 1 =>
              have h := hu_caseB (spec := specL) [] [(.L0, 2)] .L1 1 2 rest rfl rfl (by decide)
              refine ⟨0, 4, false, ?_, by omega, by omega⟩
              simp only [pushR0001, pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
          | 2 =>
              have h := hu_caseB (spec := specL) [] [(.L0, 2)] .L1 2 3 rest rfl rfl (by decide)
              refine ⟨0, 4, false, ?_, by omega, by omega⟩
              simp only [pushR0001, pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
          | 3 =>
              have heq : pushR0001 ((.L1, 3) :: rest) = (.L0, 0) :: pushRW 0 rest := by
                cases rest with
                | nil => rfl
                | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> rfl
              rw [heq]
              have h := hu_prepend [(.L1, 3)] [(.L0, 0)] (hu_pushRW 0 rest)
              refine ⟨4, 8, false, ?_, by omega, by omega⟩
              simpa [stackRecordBitLen, recLenR_R1, recLenR_R0] using h
          | m + 4 =>
              have h := hu_caseB (spec := specL) [] [(.L0, 0), (.LW, 0)] .L1 (m + 4) m rest rfl rfl (by decide)
              refine ⟨4, 8, decide (m < m + 4 ∧ 2 ≤ m + 4), ?_, by omega, by omega⟩
              simp only [pushR0001, pushR001, pushR1n, pushR0, pushRW]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) rfl

private theorem hu_pushRFromLV (k : ℕ) (R : List (TokL × ℕ)) :
    ∃ rd wr peel, CounterHalfUpdate specL R (pushRFromLV k R) rd wr peel ∧
      rd ≤ 4 ∧ wr ≤ 7 * (k + 1) + 4 := by
  cases k with
  | zero =>
      cases R with
      | nil =>
          exact ⟨0, 7, false, huR_A [] [(.L1, 3), (.L0, 1), (.L1, 0)] [] rfl rfl rfl (by decide), by omega, by omega⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW =>
              exact ⟨0, 7, false, huR_A [] [(.L1, 3), (.L0, 1), (.L1, 0)] ((.LW, d) :: rest) rfl rfl rfl (by decide), by omega, by omega⟩
          | L0 =>
              exact ⟨0, 7, false, huR_A [] [(.L1, 3), (.L0, 1), (.L1, 0)] ((.L0, d) :: rest) rfl rfl rfl (by decide), by omega, by omega⟩
          | L1 =>
              match d with
              | 0 =>
                  have h := hu_caseB (spec := specL) [] [(.L1, 3), (.L0, 1)] .L1 0 1 rest rfl rfl (by decide)
                  refine ⟨0, 7, false, ?_, by omega, by omega⟩
                  simp only [pushRFromLV, pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
              | 1 =>
                  have h := hu_caseB (spec := specL) [] [(.L1, 3), (.L0, 1)] .L1 1 2 rest rfl rfl (by decide)
                  refine ⟨0, 7, false, ?_, by omega, by omega⟩
                  simp only [pushRFromLV, pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
              | 2 =>
                  have h := hu_caseB (spec := specL) [] [(.L1, 3), (.L0, 1)] .L1 2 3 rest rfl rfl (by decide)
                  refine ⟨0, 7, false, ?_, by omega, by omega⟩
                  simp only [pushRFromLV, pushR001, pushR1n, pushR0]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
              | 3 =>
                  have heq : pushRFromLV 0 ((.L1, 3) :: rest) = (.L1, 3) :: pushRW 0 rest := by
                    cases rest with | nil => rfl | cons x _ => rcases x with ⟨tx, _⟩; cases tx <;> rfl
                  rw [heq]
                  have h := hu_prepend [(.L1, 3)] [(.L1, 3)] (hu_pushRW 0 rest)
                  refine ⟨4, 11, false, ?_, by omega, by omega⟩
                  simpa [stackRecordBitLen, recLenR_R1] using h
              | m + 4 =>
                  have h := hu_caseB (spec := specL) [] [(.L1, 3), (.LW, 0)] .L1 (m + 4) m rest rfl rfl (by decide)
                  refine ⟨4, 11, decide (m < m + 4 ∧ 2 ≤ m + 4), ?_, by omega, by omega⟩
                  simp only [pushRFromLV, pushR001, pushR1n, pushR0, pushRW]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) rfl
  | succ k' =>
      cases R with
      | nil =>
          refine ⟨0, 7 * (k' + 2), false,
            huR_A [] [(.L1, 3), (.LW, k'), (.L0, 1), (.L1, 0)] [] rfl rfl rfl
              (by simp [stackRecordBitLen, recLenR_R1, recLenR_RW, recLenR_R0]; try omega), by omega, by omega⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW =>
              exact ⟨0, 7 * (k' + 2), false,
                huR_A [] [(.L1, 3), (.LW, k'), (.L0, 1), (.L1, 0)] ((.LW, d) :: rest) rfl rfl rfl
                  (by simp [stackRecordBitLen, recLenR_R1, recLenR_RW, recLenR_R0]; try omega), by omega, by omega⟩
          | L0 =>
              exact ⟨0, 7 * (k' + 2), false,
                huR_A [] [(.L1, 3), (.LW, k'), (.L0, 1), (.L1, 0)] ((.L0, d) :: rest) rfl rfl rfl
                  (by simp [stackRecordBitLen, recLenR_R1, recLenR_RW, recLenR_R0]; try omega), by omega, by omega⟩
          | L1 =>
              match d with
              | 0 =>
                  have h := hu_caseB (spec := specL) [] [(.L1, 3), (.LW, k'), (.L0, 1)] .L1 0 1 rest rfl rfl (by decide)
                  refine ⟨0, 7 * (k' + 2), false, ?_, by omega, by omega⟩
                  simp only [pushRFromLV, pushR001, pushR1n, pushR0, pushRW]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
              | 1 =>
                  have h := hu_caseB (spec := specL) [] [(.L1, 3), (.LW, k'), (.L0, 1)] .L1 1 2 rest rfl rfl (by decide)
                  refine ⟨0, 7 * (k' + 2), false, ?_, by omega, by omega⟩
                  simp only [pushRFromLV, pushR001, pushR1n, pushR0, pushRW]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
              | 2 =>
                  have h := hu_caseB (spec := specL) [] [(.L1, 3), (.LW, k'), (.L0, 1)] .L1 2 3 rest rfl rfl (by decide)
                  refine ⟨0, 7 * (k' + 2), false, ?_, by omega, by omega⟩
                  simp only [pushRFromLV, pushR001, pushR1n, pushR0, pushRW]; exact hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by decide)
              | 3 =>
                  have heq : pushRFromLV (k' + 1) ((.L1, 3) :: rest) = (.L1, 3) :: pushRW (k' + 1) rest := by
                    cases rest with
                    | nil => simp [pushRFromLV, pushR001, pushR1n, pushR0, pushRW]; try omega
                    | cons x _ =>
                        rcases x with ⟨tx, dx⟩
                        cases tx with
                        | LW =>
                            simp [pushRFromLV, pushR001, pushR1n, pushR0, pushRW]; try omega
                        | L1 | L0 => simp [pushRFromLV, pushR001, pushR1n, pushR0, pushRW]; try omega
                  rw [heq]
                  have h := hu_prepend [(.L1, 3)] [(.L1, 3)] (hu_pushRW (k' + 1) rest)
                  refine ⟨4, 4 + 7 * (k' + 2), false, ?_, by omega, by omega⟩
                  simpa [stackRecordBitLen, recLenR_R1] using h
              | m + 4 =>
                  have heq : pushRFromLV (k' + 1) ((.L1, m + 4) :: rest) =
                      (.L1, 3) :: (.LW, k' + 1) :: (.L1, m) :: rest := by
                    simp [pushRFromLV, pushR001, pushR1n, pushR0, pushRW]; try omega
                  rw [heq]
                  have h := hu_caseB (spec := specL) [] [(.L1, 3), (.LW, k' + 1)] .L1 (m + 4) m rest rfl rfl (by decide)
                  refine ⟨4, 4 + 7 * (k' + 2), decide (m < m + 4 ∧ 2 ≤ m + 4), hu_eq h (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specL, List.length_cons, List.length_nil]; try omega) rfl, by omega, by omega⟩

-- Four `StrictCounterProgress` combinators for exact `14:39:50` directed signed `CounterUnifiedJBLU` + unconditional `GLCFinalStepDir`!
private theorem scp_same_AR {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)} {k rdL wrL rdR wrR : ℕ} {peelL : Bool}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specR L L' rdL wrL peelL)
    (hR : CounterHalfUpdate specL R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hgrowL : stackRecordBitLen specR L < stackRecordBitLen specR L') :
    StrictCounterProgress tm323 specR specL eval323 modeIsRight323 modePfxL323 modePfxR323
      ⟨.mBL, L, R⟩ ⟨.mBL, L', R'⟩ k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, peelL, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, ⟨hfalse, _⟩⟩; cases hfalse
  · intro _
    dsimp only [modeIsRight323, modePfxL323]
    rw [effCushion_11, effCushion_11]
    exact ⟨Or.inr (by omega), rfl⟩
  · intro _; left
    dsimp only [modePfxL323]
    rw [effCushion_11, effCushion_11]
    omega
  · intro hfalse; cases hfalse
  · intro _ h; cases h
  · intro h _; cases h

private theorem scp_same_CL {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)} {k rdL wrL rdR wrR : ℕ} {peelR : Bool}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specR L L' rdL wrL false)
    (hR : CounterHalfUpdate specL R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hgrowR : stackRecordBitLen specL R < stackRecordBitLen specL R') :
    StrictCounterProgress tm323 specR specL eval323 modeIsRight323 modePfxL323 modePfxR323
      ⟨.mAR, L, R⟩ ⟨.mAR, L', R'⟩ k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, peelR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨hfalse, _⟩, _⟩; cases hfalse
  · intro _
    dsimp only [modeIsRight323, modePfxR323, glcEffCushionLen]
    exact ⟨Or.inr (by omega), rfl⟩
  · intro hfalse; cases hfalse
  · intro _; left
    dsimp only [modePfxR323, glcEffCushionLen]
    omega
  · intro h _; cases h
  · intro _ h; cases h

private theorem scp_flip_AC {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)} {k rdL wrL rdR wrR : ℕ} {peelR : Bool}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specR L L' rdL wrL false)
    (hR : CounterHalfUpdate specL R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (htot : peelR = true → 2 + stackRecordBitLen specR L + stackRecordBitLen specL R ≤
      stackRecordBitLen specR L' + stackRecordBitLen specL R')
    (hdir : GLCFinalStepDir tm323 (eval323 ⟨.mBL, L, R⟩) k Dir.left) :
    StrictCounterProgress tm323 specR specL eval323 modeIsRight323 modePfxL323 modePfxR323
      ⟨.mBL, L, R⟩ ⟨.mAR, L', R'⟩ k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, peelR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨hfalse, _⟩, _⟩; cases hfalse
  · intro h; cases h
  · intro hfalse; cases hfalse
  · intro hp; right
    refine ⟨rfl, rfl, ?_⟩
    dsimp only [modePfxL323, modePfxR323]
    rw [effCushion_11]
    simp only [glcEffCushionLen]
    have := htot hp; omega
  · intro _ _; exact hdir
  · intro h _; cases h

private theorem scp_flip_CA {L L' : List (TokR × ℕ)} {R R' : List (TokL × ℕ)} {k rdL wrL rdR wrR : ℕ} {peelL peelR : Bool}
    (hk : 1 ≤ k)
    (hL : CounterHalfUpdate specR L L' rdL wrL peelL)
    (hR : CounterHalfUpdate specL R R' rdR wrR peelR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hgrowR : peelR = true → stackRecordBitLen specL R < stackRecordBitLen specL R')
    (htot : peelL = true → stackRecordBitLen specR L + stackRecordBitLen specL R ≤
      2 + stackRecordBitLen specR L' + stackRecordBitLen specL R')
    (hdir : GLCFinalStepDir tm323 (eval323 ⟨.mAR, L, R⟩) k Dir.right) :
    StrictCounterProgress tm323 specR specL eval323 modeIsRight323 modePfxL323 modePfxR323
      ⟨.mAR, L, R⟩ ⟨.mBL, L', R'⟩ k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, peelL, peelR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, ⟨hpR, hng⟩⟩
    apply hng
    dsimp only [modePfxR323, glcEffCushionLen]
    have := hgrowR hpR; omega
  · intro h; cases h
  · intro hpL; right
    refine ⟨rfl, rfl, ?_⟩
    dsimp only [modePfxL323, modePfxR323]
    rw [effCushion_11]
    simp only [glcEffCushionLen]
    have := htot hpL; omega
  · intro hpR; left
    dsimp only [modePfxR323, glcEffCushionLen]
    have := hgrowR hpR; omega
  · intro h _; cases h
  · intro _ _; exact hdir

-- ============================================================================
-- Section 7: Soundness of `stepMacro323` (all 29 branches) & Halting Branch Fidelity
-- ============================================================================

-- Helper for `lKey` update under push helpers
private theorem lKey_pushL1n_0 (L : List (TokR × ℕ)) :
    lKey (pushL1n 0 L) = keyPush1 (lKey L) := by
  rw [lKey_eq_lKeyBits, lKey_eq_lKeyBits]
  have h : encListL (pushL1n 0 L) +> (default : ListBlank (Fin 2)) =
      ((1 : Fin 2) :: encListL L) +> default := by
    rw [← encCounterHalf_eq_encListL, encL_pushL1n, list_pow_one, encCounterHalf_eq_encListL]; rfl
  exact lKeyBits_eq_of_lb_eq h

private theorem lKey_pushL1n_1 (L : List (TokR × ℕ)) :
    lKey (pushL1n 1 L) = keyPush1 (keyPush1 (lKey L)) := by
  rw [lKey_eq_lKeyBits, lKey_eq_lKeyBits]
  have h : encListL (pushL1n 1 L) +> (default : ListBlank (Fin 2)) =
      ([1, 1] ++ encListL L) +> default := by
    rw [← encCounterHalf_eq_encListL, encL_pushL1n, encCounterHalf_eq_encListL, append_assoc_lb]; rfl
  exact lKeyBits_eq_of_lb_eq h

private theorem lKey_pushL1n_2 (L : List (TokR × ℕ)) :
    lKey (pushL1n 2 L) = keyPush1 (keyPush1 (keyPush1 (lKey L))) := by
  rw [lKey_eq_lKeyBits, lKey_eq_lKeyBits]
  have h : encListL (pushL1n 2 L) +> (default : ListBlank (Fin 2)) =
      ([1, 1, 1] ++ encListL L) +> default := by
    rw [← encCounterHalf_eq_encListL, encL_pushL1n, encCounterHalf_eq_encListL, append_assoc_lb]; rfl
  exact lKeyBits_eq_of_lb_eq h

private theorem lKey_pushL1n_3 (L : List (TokR × ℕ)) :
    lKey (pushL1n 3 L) = keyPush1 (keyPush1 (keyPush1 (keyPush1 (lKey L)))) := by
  rw [lKey_eq_lKeyBits, lKey_eq_lKeyBits]
  have h : encListL (pushL1n 3 L) +> (default : ListBlank (Fin 2)) =
      ([1, 1, 1, 1] ++ encListL L) +> default := by
    rw [← encCounterHalf_eq_encListL, encL_pushL1n, encCounterHalf_eq_encListL, append_assoc_lb]; rfl
  exact lKeyBits_eq_of_lb_eq h

private theorem lKey_pushL0 (L : List (TokR × ℕ)) :
    lKey (pushL0 L) = keyPush0 (lKey L) := by
  rw [lKey_eq_lKeyBits, lKey_eq_lKeyBits]
  have h : encListL (pushL0 L) +> (default : ListBlank (Fin 2)) =
      ((0 : Fin 2) :: encListL L) +> default := by
    rw [← encCounterHalf_eq_encListL, encL_pushL0, encCounterHalf_eq_encListL]; rfl
  exact lKeyBits_eq_of_lb_eq h

private theorem lKey_pushL_101111 (L : List (TokR × ℕ)) :
    lKey (pushL_101111 L) =
      keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1 (lKey L)))))) := by
  simp only [pushL_101111, lKey_pushL1n_0, lKey_pushL0, lKey_pushL1n_3]

private theorem lKey_pushL_011 (L : List (TokR × ℕ)) :
    lKey (pushL_011 L) = keyPush0 (keyPush1 (keyPush1 (lKey L))) := by
  simp only [pushL_011, lKey_pushL0, lKey_pushL1n_1]

private theorem lKey_pushLV (k : ℕ) (L : List (TokR × ℕ)) :
    lKey (pushLV k L) = 18 := by
  cases L with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

-- Helper to show `lKey ((.R0, d) :: rest) = keyPush0 ...`
private theorem lKey_cons_L0 (d : ℕ) (rest : List (TokR × ℕ)) :
    lKey ((.R0, d) :: rest) = keyPush0 (lKey (decTok .R0 d rest)) := by
  rw [lKey_eq_lKeyBits, lKey_eq_lKeyBits]
  cases d with
  | zero => rfl
  | succ d' =>
      have h : encListL ((.R0, d' + 1) :: rest) +> (default : ListBlank (Fin 2)) =
          ((0 : Fin 2) :: encListL ((.R0, d') :: rest)) +> default := by
        simp only [encListL, evalRecL_L0, list_pow_succ_left, List.append_assoc]; rfl
      exact lKeyBits_eq_of_lb_eq h

private theorem lKey_cons_L01 (d : ℕ) (rest : List (TokR × ℕ)) :
    lKey ((.R01, d) :: rest) =
      keyPush0 (keyPush1 (lKey (decTok .R01 d rest))) := by
  rw [lKey_eq_lKeyBits, lKey_eq_lKeyBits]
  cases d with
  | zero => rfl
  | succ d' =>
      have h : encListL ((.R01, d' + 1) :: rest) +> (default : ListBlank (Fin 2)) =
          ([0, 1] ++ encListL ((.R01, d') :: rest)) +> default := by
        simp only [encListL, evalRecL_L01, list_pow_succ_left, List.append_assoc]
      exact lKeyBits_eq_of_lb_eq h

private theorem lKey_cons_L1 (d : ℕ) (rest : List (TokR × ℕ)) :
    lKey ((.R1, d) :: rest) =
      keyPush1 (lKey (decTok .R1 d rest)) := by
  rw [lKey_eq_lKeyBits, lKey_eq_lKeyBits]
  cases d with
  | zero => rfl
  | succ d' =>
      have h : encListL ((.R1, d' + 1) :: rest) +> (default : ListBlank (Fin 2)) =
          ((1 : Fin 2) :: encListL ((.R1, d') :: rest)) +> default := by
        simp only [encListL, evalRecL_L1, list_pow_succ_left, List.append_assoc]; rfl
      exact lKeyBits_eq_of_lb_eq h

private theorem lKey_cons_LV (d : ℕ) (rest : List (TokR × ℕ)) :
    lKey ((.RV, d) :: rest) =
      keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1
        (lKey (decTok .RV d rest)))))))) := by
  have hk := lKey_lt_32 (decTok .RV d rest)
  rw [lKeyBits_wordV_absorb ⟨_, hk⟩]; rfl

-- Validity helper when decrementing a head record
private theorem validL_dec_L1 {d : ℕ} {rest : List (TokR × ℕ)} (h : validL ((.R1, d + 1) :: rest) = true) :
    validL ((.R1, d) :: rest) = true := by
  simp only [validL] at h ⊢; exact h

private theorem validL_dec_LV {d : ℕ} {rest : List (TokR × ℕ)} (h : validL ((.RV, d + 1) :: rest) = true) :
    validL ((.RV, d) :: rest) = true := by
  simp only [validL] at h ⊢; exact h

private theorem validR_dec_R1 {d : ℕ} {rest : List (TokL × ℕ)} (h : validR ((.L1, d + 1) :: rest) = true) :
    validR ((.L1, d) :: rest) = true := by
  simp only [validR] at h ⊢; exact h

private theorem validR_dec_RW {d : ℕ} {rest : List (TokL × ℕ)} (h : validR ((.LW, d + 1) :: rest) = true) :
    validR ((.LW, d) :: rest) = true := by
  simp only [validR] at h ⊢; exact h

private theorem validR_dec_R0 {d : ℕ} {rest : List (TokL × ℕ)} (h : validR ((.L0, d + 1) :: rest) = true) :
    validR ((.L0, d) :: rest) = true := by
  cases rest with
  | nil => simp [validR] at h
  | cons g tail =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | LW => simpa [validR] using h
      | L0 => simp [validR] at h
      | L1 =>
          simp only [validR, List.isEmpty_cons, Bool.not_false, Bool.true_and,
            Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          rcases h with ⟨hd | hm, ht⟩
          · omega
          · exact ⟨Or.inr hm, ht⟩

-- Macro soundness split into `mBL` and `mAR` helper theorems for fast elaboration
private theorem step_sound_A_R0_R1_sweep (L : List (TokR × ℕ)) (d1 : ℕ) (tail : List (TokL × ℕ))
    (hneL : ∀ m r, L ≠ (.R1, m) :: r)
    (hvL : validL L = true) (hvR : validR ((.L0, 0) :: (.L1, d1 + 1) :: tail) = true)
    (hacc : dfaAcc (runRDFA (rootDFA .mBL L) ((.L0, 0) :: (.L1, d1 + 1) :: tail)) = true) :
    validState323 ⟨.mBL, pushL0 (pushL1n d1 (popL0_tail L)), (.L0, 0) :: (.L1, 0) :: tail⟩ = true ∧
    ∃ k_step,
      StrictCounterProgress tm323 specR specL eval323
        modeIsRight323 modePfxL323 modePfxR323
        ⟨.mBL, L, (.L0, 0) :: (.L1, d1 + 1) :: tail⟩
        ⟨.mBL, pushL0 (pushL1n d1 (popL0_tail L)), (.L0, 0) :: (.L1, 0) :: tail⟩ k_step ∧
      multiStep tm323 (eval323 ⟨.mBL, L, (.L0, 0) :: (.L1, d1 + 1) :: tail⟩) k_step =
        some (eval323 ⟨.mBL, pushL0 (pushL1n d1 (popL0_tail L)), (.L0, 0) :: (.L1, 0) :: tail⟩) := by
  have hvr_nR : validR ((.L0, 0) :: (.L1, 0) :: tail) = true := by
    have ht := validR_tail (validR_tail hvR)
    cases tail with
    | nil => rfl
    | cons g gs =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | L1 => simp [validR] at hvR
        | LW | L0 => simpa [validR] using ht
  refine ⟨?_, 11 * (d1 + 1), ?_, ?_⟩
  · simp only [validState323, Bool.and_eq_true]
    refine ⟨⟨validL_pushL0 (validL_pushL1n d1 (validL_popL0_tail hvL)), hvr_nR⟩, ?_⟩
    simp only [rootDFA] at hacc ⊢
    have hq1 : rootADir (lKey L) < 41 := rootADir_lt ⟨lKey L, lKey_lt_32 L⟩
    have hq2 : rootADir (lKey (pushL0 (pushL1n d1 (popL0_tail L)))) < 41 :=
      rootADir_lt ⟨_, lKey_lt_32 (pushL0 (pushL1n d1 (popL0_tail L)))⟩
    rw [runRDFA_eq_runBits hq1] at hacc
    rw [runRDFA_eq_runBits hq2]
    have hL0 : lKey L = keyPush0 (lKeyBits (encListL (popL0_tail L))) := by
      rw [lKey_eq_lKeyBits]
      change lKeyBits (encListL L) = lKeyBits (0 :: encListL (popL0_tail L))
      apply lKeyBits_eq_of_lb_eq
      rw [← encCounterHalf_eq_encListL, encL_popL0_tail hneL, encCounterHalf_eq_encListL]; rfl
    have hL1 : lKey (pushL0 (pushL1n d1 (popL0_tail L))) =
        keyPush0 (lKeyBits ((([1] : List (Fin 2)) ^ (d1 + 1)) ++ encListL (popL0_tail L))) := by
      rw [lKey_pushL0, lKey_eq_lKeyBits]
      congr 1
      apply lKeyBits_eq_of_lb_eq
      rw [← encCounterHalf_eq_encListL, encL_pushL1n, encCounterHalf_eq_encListL, append_assoc_lb]
    rw [hL0] at hacc; rw [hL1]
    have hR_in : encListR ((.L0, 0) :: (.L1, d1 + 1) :: tail) =
        0 :: (([1] : List (Fin 2)) ^ (d1 + 1) ++ (1 :: encListR tail)) := by
      simp only [encListR, evalRecR_R0, evalRecR_R1, list_pow_one]
      rw [show ([1] : List (Fin 2)) ^ (d1 + 1 + 1) = ([1] : List (Fin 2)) ^ (d1 + 1) ++ [1] by
        simpa [list_pow_one] using list_pow_add ([1] : List (Fin 2)) (d1 + 1) 1]
      simp [list_pow_one, List.append_assoc]
    have hR_out : encListR ((.L0, 0) :: (.L1, 0) :: tail) = 0 :: (1 :: encListR tail) := by
      simp [encListR, evalRecR_R0, evalRecR_R1, list_pow_one]
    rw [hR_in] at hacc; rw [hR_out]
    exact dfaAcc_A_R0_R1_sweep (d1 + 1) (encListL (popL0_tail L)) (1 :: encListR tail) hacc
  · obtain ⟨rdL, wrL, peelL, huL, hrdL, hwrL, hgrowL⟩ := hu_A_R0_R1_L d1 hneL hvL
    have huR := huR_A0 [(.L0, 0), (.L1, d1 + 1)] [(.L0, 0), (.L1, 0)] tail rfl rfl
    refine scp_same_AR (by omega) huL huR
      (by simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega)
      (by simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega)
      hgrowL
  · simp only [eval323, encL_pushL0, encL_pushL1n, encCounterHalf, evalRecR_R0, evalRecR_R1, list_pow_one]
    rw [encL_popL0_tail hneL]
    rw [show ([1] : List (Fin 2)) ^ (d1 + 1 + 1) = ([1] : List (Fin 2)) ^ (d1 + 1) ++ [1] by
      simpa [list_pow_one] using list_pow_add ([1] : List (Fin 2)) (d1 + 1) 1, append_assoc_lb]
    exact step_A_R0_R1_sweep (d1 + 1) (encCounterHalf specR (popL0_tail L)) ((1 : Fin 2) >> encCounterHalf specL tail)

private theorem step_sound_mAR (L : List (TokR × ℕ)) (R : List (TokL × ℕ))
    (s' : GLCState ListCounterMode TokR TokL)
    (hv : validState323 ⟨.mBL, L, R⟩ = true)
    (hstep : stepMacro323 ⟨.mBL, L, R⟩ = some s') :
    validState323 s' = true ∧
    ∃ k_step,
      StrictCounterProgress tm323 specR specL eval323
        modeIsRight323 modePfxL323 modePfxR323 ⟨.mBL, L, R⟩ s' k_step ∧
      multiStep tm323 (eval323 ⟨.mBL, L, R⟩) k_step = some (eval323 s') := by
  simp only [validState323, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, hvR⟩, hacc⟩
  match R with
  | [] =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 7, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 1 hvL, rfl⟩, ?_⟩
        have hlt := lKey_lt_32 L
        rw [rootDFA, lKey_pushL1n_1]
        refine dfaAcc_transfer_m (R₁ := []) (rootADir_lt ⟨_, hlt⟩)
          (rootCDir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩)
          [0, 0, 0] [1, 1, 0] (le_A_000 ⟨_, hlt⟩) [] ?_ ?_ ?_
        · simp [encCounterHalf, ListBlank.append, zero_cons_default_lb]
        · have h2 : ([1] : List (Fin 2)) ^ 2 = [1, 1] := rfl
          simp only [encCounterHalf, evalRecR_R1, h2, ListBlank.append, zero_cons_default_lb]
        · simpa [rootDFA] using hacc
      · refine scp_flip_AC (by decide) (hu_pushL1n 1 L)
          (huR_A0 [] [(.L1, 1)] [] rfl rfl)
          (by simp only [stackRecordBitLen]; omega)
          (by simp only [stackRecordBitLen, recLenR_R1]; omega) (fun hf => by cases hf) ?_
        have h0 : (default : ListBlank (Fin 2)) = ([0, 0, 0] : List (Fin 2)) +> default := by
          simp [ListBlank.append, zero_cons_default_lb]
        simp only [eval323, encCounterHalf]
        rw [h0]; exact dir_A_000 (encCounterHalf specR L) default
      · have h0 : (default : ListBlank (Fin 2)) = ([0, 0, 0] : List (Fin 2)) +> default := by
          simp [ListBlank.append, zero_cons_default_lb]
        have h2 : ([1] : List (Fin 2)) ^ 2 = [1, 1] := rfl
        have h1 : encCounterHalf specL [(.L1, 1)] = ([1, 1, 0] : List (Fin 2)) +> default := by
          simp only [encCounterHalf, evalRecR_R1, h2, ListBlank.append, zero_cons_default_lb]
        simp only [eval323, encL_pushL1n, h1]
        change multiStep tm323 ((([1, 1] : List (Fin 2)) +> encCounterHalf specR L) {{0}}> default) 7 =
          some ((([1, 1] : List (Fin 2)) +> encCounterHalf specR L) <{{2}} (([1, 1, 0] : List (Fin 2)) +> default))
        conv_lhs => rw [show (default : ListBlank (Fin 2)) = ([0, 0, 0] : List (Fin 2)) +> default from h0]
        exact step_A_000 (encCounterHalf specR L) default
  | (.LW, d) :: rest =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 13 * (d + 1), ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushLV d hvL, validR_tail hvR⟩, ?_⟩
        simp only [rootDFA, lKey_pushLV]
        have hlt := lKey_lt_32 L
        have hle : dfaLe (if d == 0 then dfaStepW (rootADir (lKey L)) else dfaStepW (dfaStepW (rootADir (lKey L))))
            (rootADir 18) = true := by
          cases d with
          | zero => exact le_A_RW1 ⟨_, hlt⟩
          | succ _ => exact le_A_RW2 ⟨_, hlt⟩
        have hlt1 : (if d == 0 then dfaStepW (rootADir (lKey L)) else dfaStepW (dfaStepW (rootADir (lKey L)))) < 41 := by
          cases d with
          | zero => exact dfaStepW_lt ⟨_, rootADir_lt ⟨_, hlt⟩⟩
          | succ _ => exact dfaStepW_lt ⟨_, dfaStepW_lt ⟨_, rootADir_lt ⟨_, hlt⟩⟩⟩
        simp only [rootDFA, runRDFA] at hacc
        rw [runRDFA_eq_runBits hlt1] at hacc
        rw [runRDFA_eq_runBits (rootADir_lt ⟨18, by decide⟩)]
        exact dfaLe_sound (encListR rest) hlt1 (rootADir_lt ⟨18, by decide⟩) hle hacc
      · refine scp_same_AR (by omega) (hu_pushLV d L)
          (huR_A0 [(.LW, d)] [] rest rfl rfl)
          (by simp only [stackRecordBitLen, recLenR_RW]; omega)
          (by simp only [stackRecordBitLen]; omega)
          (by rw [bitLen_pushLV]; omega)
      · simp only [eval323, encL_pushLV, encCounterHalf, evalRecR_RW]
        exact step_A_RW d (encCounterHalf specR L) (encCounterHalf specL rest)
  | (.L1, 0) :: rest =>
      simp [stepMacro323] at hstep
  | (.L1, d + 1) :: rest =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      set k := (d + 2) / 2 with hk_def
      have hk_pos : 1 ≤ k := by omega
      have hkm : k - 1 + 1 = k := by omega
      have hsplit : ([1] : List (Fin 2)) ^ (d + 2) =
          (([1, 1] : List (Fin 2)) ^ k) ++ (if (d + 2) % 2 = 0 then [] else [1]) := list_pow_one_split (d + 2)
      refine ⟨?_, 4 * k, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        have hvnR : validR (if (d + 2) % 2 == 0 then rest else (.L1, 0) :: rest) = true := by
          by_cases he : (d + 2) % 2 = 0
          · simp [he, validR_tail hvR]
          · simp only [beq_iff_eq, he, ↓reduceIte]
            simp only [validR] at hvR ⊢; exact hvR
        refine ⟨⟨validL_pushL01 (k - 1) hvL, hvnR⟩, ?_⟩
        simp only [rootDFA] at hacc ⊢
        have hq1 : rootADir (lKey L) < 41 := rootADir_lt ⟨lKey L, lKey_lt_32 L⟩
        have hq2 : rootADir (lKey (pushL01 (k - 1) L)) < 41 := rootADir_lt ⟨_, lKey_lt_32 _⟩
        rw [runRDFA_eq_runBits hq1] at hacc
        rw [runRDFA_eq_runBits hq2]
        rw [lKey_eq_lKeyBits] at hacc ⊢
        have hLkey : lKeyBits (encListL (pushL01 (k - 1) L)) = lKeyBits ((([0, 1] : List (Fin 2)) ^ k) ++ encListL L) := by
          apply lKeyBits_eq_of_lb_eq
          rw [← encCounterHalf_eq_encListL, encL_pushL01, hkm, encCounterHalf_eq_encListL, append_assoc_lb]
        rw [hLkey]
        have hacc' : dfaAcc (runBits (rootADir (lKeyBits (encListL L)))
            ((([1, 1] : List (Fin 2)) ^ k) ++ encListR (if (d + 2) % 2 == 0 then rest else (.L1, 0) :: rest))) = true := by
          by_cases he : (d + 2) % 2 = 0
          · simp only [beq_iff_eq, he, ↓reduceIte]
            simp only [encListR, evalRecR_R1, hsplit, he, ↓reduceIte, List.nil_append, List.append_assoc] at hacc
            exact hacc
          · simp only [beq_iff_eq, he, ↓reduceIte]
            simp only [encListR, evalRecR_R1, hsplit, he, ↓reduceIte, List.append_assoc] at hacc
            simpa [encListR, evalRecR_R1, list_pow_one] using hacc
        exact dfaAcc_A_R1_sweep k (encListL L) _ hacc'
      · obtain ⟨rdL, wrL, peelL, huL, hrdL, hwrL⟩ := hu_pushL01 (k - 1) L
        by_cases he : (d + 2) % 2 = 0
        · simp only [beq_iff_eq, he, ↓reduceIte]
          have h2k : d + 2 = 2 * k := by omega
          refine scp_same_AR (by omega) huL
            (huR_A0 [(.L1, d + 1)] [] rest rfl rfl)
            (by simp only [stackRecordBitLen, recLenR_R1]; omega)
            (by simp only [stackRecordBitLen]; omega)
            (by rw [bitLen_pushL01]; omega)
        · simp only [beq_iff_eq, he, ↓reduceIte]
          have h2k : d + 2 = 2 * k + 1 := by omega
          refine scp_same_AR (by omega) huL
            (huR_A0 [(.L1, d + 1)] [(.L1, 0)] rest rfl rfl)
            (by simp only [stackRecordBitLen, recLenR_R1]; omega)
            (by simp only [stackRecordBitLen, recLenR_R1]; omega)
            (by rw [bitLen_pushL01]; omega)
      · simp only [eval323, encL_pushL01, hkm, encCounterHalf, evalRecR_R1]
        rw [hsplit, append_assoc_lb]
        by_cases he : (d + 2) % 2 = 0
        · simp only [beq_iff_eq, he, ↓reduceIte, if_true, ListBlank.append]
          exact step_A_R1_sweep k (encCounterHalf specR L) (encCounterHalf specL rest)
        · simp only [beq_iff_eq, he, ↓reduceIte, if_false]
          simpa [encCounterHalf, evalRecR_R1, list_pow_one] using
            step_A_R1_sweep k (encCounterHalf specR L) ((1 : Fin 2) >> encCounterHalf specL rest)
  | (.L0, 0) :: [] => simp [validR] at hvR
  | (.L0, 0) :: (.L0, _) :: _ => simp [validR] at hvR
  | (.L0, 0) :: (.L1, 0) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 4, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 0 hvL, validR_pushR110 (validR_tail (validR_tail hvR))⟩, ?_⟩
        have hlt := lKey_lt_32 L
        rw [rootDFA, lKey_pushL1n_0]
        refine dfaAcc_transfer_m (R₁ := (.L0, 0) :: (.L1, 0) :: tail) (rootADir_lt ⟨_, hlt⟩)
          (rootCDir_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩)
          [0, 1] [1, 1, 0] (le_A_01 ⟨_, hlt⟩) (encListR tail) ?_ ?_ ?_
        · simp [encCounterHalf, evalRecR_R0, evalRecR_R1, list_pow_one, encCounterHalf_eq_encListR]
        · rw [encR_pushR110, encCounterHalf_eq_encListR]
        · simpa [rootDFA] using hacc
      · obtain ⟨rd', wr', p', hu', hrd', hwr', hnil'⟩ := hu_pushR110 tail
        have hp := hu_prepend [(.L0, 0), (.L1, 0)] [] hu'
        have hp' : CounterHalfUpdate specL ((.L0, 0) :: (.L1, 0) :: tail) (pushR110 tail) (2 + rd') wr' p' := by
          simpa [stackRecordBitLen, recLenR_R0, recLenR_R1] using hp
        refine scp_flip_AC (by decide) (hu_pushL1n 0 L) hp' (by omega) (by omega) ?_ ?_
        · intro hp_eq
          have hne : tail ≠ [] := by intro h; rw [hnil' h] at hp_eq; cases hp_eq
          simp only [bitLen_pushL1n, bitLen_pushR110_ne hne, stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
        · simp only [eval323, encCounterHalf, evalRecR_R0, evalRecR_R1, list_pow_one]
          exact dir_A_01 (encCounterHalf specR L) (encCounterHalf specL tail)
      · simp only [eval323, encL_pushL1n, encR_pushR110, encCounterHalf, evalRecR_R0, evalRecR_R1, list_pow_one]
        exact step_A_01 (encCounterHalf specR L) (encCounterHalf specL tail)
  | (.L0, 0) :: (.L1, d1 + 1) :: tail =>
      match L with
      | (.R1, m) :: lrest =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          have hvr1 : validR ((.L1, d1) :: tail) = true := validR_dec_R1 (validR_tail hvR)
          refine ⟨?_, 4, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨validL_pushL1n 0 hvL, validR_pushR110 hvr1⟩, ?_⟩
            have hlt := lKey_lt_32 ((.R1, m) :: lrest)
            rw [rootDFA, lKey_pushL1n_0]
            refine dfaAcc_transfer_m (R₁ := (.L0, 0) :: (.L1, d1 + 1) :: tail) (rootADir_lt ⟨_, hlt⟩)
              (rootCDir_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩)
              [0, 1] [1, 1, 0] (le_A_01 ⟨_, hlt⟩) (encListR ((.L1, d1) :: tail)) ?_ ?_ ?_
            · simp only [encCounterHalf, evalRecR_R0, evalRecR_R1, list_pow_one, encCounterHalf_eq_encListR, encListR]
              rw [list_pow_succ_left ([1] : List (Fin 2)) (d1 + 1), append_assoc_lb, append_assoc_lb] <;> rfl
            · rw [encR_pushR110, encCounterHalf_eq_encListR]
            · simpa [rootDFA] using hacc
          · have hR_eq : pushR110 ((.L1, d1) :: tail) = (.L1, 1) :: (.L0, 0) :: (.L1, d1) :: tail := rfl
            rw [hR_eq]
            have huR := hu_caseB (spec := specL) [(.L0, 0)] [(.L1, 1), (.L0, 0)] .L1 (d1 + 1) d1 tail rfl rfl (by decide)
            refine scp_flip_AC (by decide) (hu_pushL1n 0 _) huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) ?_ ?_
            · intro _
              simp only [bitLen_pushL1n, stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
            · simp only [eval323, encCounterHalf, evalRecR_R0, evalRecR_R1, list_pow_one]
              rw [list_pow_succ_left ([1] : List (Fin 2)) (d1 + 1), append_assoc_lb]
              exact dir_A_01 (encCounterHalf specR ((.R1, m) :: lrest))
                ((([1] : List (Fin 2)) ^ (d1 + 1)) +> encCounterHalf specL tail)
          · simp only [eval323, encL_pushL1n, encR_pushR110, encCounterHalf, evalRecR_R0, evalRecR_R1, list_pow_one]
            rw [list_pow_succ_left ([1] : List (Fin 2)) (d1 + 1), append_assoc_lb]
            exact step_A_01 (encCounterHalf specR ((.R1, m) :: lrest))
              ((([1] : List (Fin 2)) ^ (d1 + 1)) +> encCounterHalf specL tail)
      | [] =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          exact step_sound_A_R0_R1_sweep [] d1 tail (fun _ _ h => by cases h) hvL hvR hacc
      | (.RV, dv) :: lr =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          exact step_sound_A_R0_R1_sweep ((.RV, dv) :: lr) d1 tail (fun _ _ h => by cases h) hvL hvR hacc
      | (.R01, d01) :: lr =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          exact step_sound_A_R0_R1_sweep ((.R01, d01) :: lr) d1 tail (fun _ _ h => by cases h) hvL hvR hacc
      | (.R0, d0) :: lr =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          exact step_sound_A_R0_R1_sweep ((.R0, d0) :: lr) d1 tail (fun _ _ h => by cases h) hvL hvR hacc
  | (.L0, 0) :: (.LW, dw) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let r2 : List (TokL × ℕ) := decTok .LW dw tail
      have hvr2 : validR r2 = true := by
        cases dw with
        | zero => exact validR_tail (validR_tail hvR)
        | succ _ => exact validR_dec_RW (validR_tail hvR)
      refine ⟨?_, 7, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 1 hvL, validR_pushR110 (validR_pushR1n 4 hvr2)⟩, ?_⟩
        have hlt := lKey_lt_32 L
        rw [rootDFA, lKey_pushL1n_1]
        refine dfaAcc_transfer_m (R₁ := (.L0, 0) :: (.LW, dw) :: tail) (rootADir_lt ⟨_, hlt⟩)
          (rootCDir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩)
          [0, 0, 0] [1, 1, 0] (le_A_000 ⟨_, hlt⟩) ([1, 1, 1, 1, 1] ++ encListR r2) ?_ ?_ ?_
        · cases dw with
          | zero => simp [r2, encCounterHalf, evalRecR_R0, evalRecR_RW, list_pow_one, encCounterHalf_eq_encListR] <;> rfl
          | succ dw' =>
              simp only [r2, decTok, encCounterHalf, evalRecR_R0, evalRecR_RW, list_pow_one, encCounterHalf_eq_encListR, encListR]
              rw [list_pow_succ_left ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) (dw' + 1)]
              simp only [append_assoc_lb]; rfl
        · rw [encR_pushR110, encR_pushR1n, encCounterHalf_eq_encListR, append_assoc_lb] <;> rfl
        · simpa [rootDFA] using hacc
      · cases dw with
        | zero =>
            have hpush : pushR110 (pushR1n 4 tail) = (.L1, 1) :: (.L0, 0) :: pushR1n 4 tail := by
              cases tail with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
            dsimp only [decTok]; rw [hpush]
            have huR := hu_prepend [(.L0, 0), (.LW, 0)] [(.L1, 1), (.L0, 0)] (hu_pushR1n 4 tail)
            have huR' : CounterHalfUpdate specL ((.L0, 0) :: (.LW, 0) :: tail)
                ((.L1, 1) :: (.L0, 0) :: pushR1n 4 tail) 8 8 false := by
              simpa [stackRecordBitLen, recLenR_R0, recLenR_RW, recLenR_R1] using huR
            refine scp_flip_AC (by decide) (hu_pushL1n 1 L) huR' (by omega) (by omega) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecR_R0, evalRecR_RW, list_pow_one]
            exact dir_A_000 (encCounterHalf specR L) (([1, 1, 1, 1, 1] : List (Fin 2)) +> encCounterHalf specL tail)
        | succ dw' =>
            have hpush : pushR110 (pushR1n 4 ((.LW, dw') :: tail)) =
                (.L1, 1) :: (.L0, 0) :: (.L1, 4) :: (.LW, dw') :: tail := rfl
            dsimp only [decTok]; rw [hpush]
            have huR := hu_caseB (spec := specL) [(.L0, 0)] [(.L1, 1), (.L0, 0), (.L1, 4)] .LW (dw' + 1) dw' tail rfl rfl (by decide)
            refine scp_flip_AC (by decide) (hu_pushL1n 1 L) huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) ?_ ?_
            · intro _
              simp only [bitLen_pushL1n, stackRecordBitLen, recLenR_R0, recLenR_RW, recLenR_R1]; omega
            · simp only [eval323, encCounterHalf, evalRecR_R0, evalRecR_RW, list_pow_one]
              rw [list_pow_succ_left ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) (dw' + 1), append_assoc_lb]
              exact dir_A_000 (encCounterHalf specR L)
                (([1, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (dw' + 1)) +> encCounterHalf specL tail)
      · cases dw with
        | zero =>
            simp only [eval323, decTok, encL_pushL1n, encR_pushR110, encR_pushR1n, encCounterHalf, evalRecR_R0, evalRecR_RW, list_pow_one]
            exact step_A_000 (encCounterHalf specR L) (([1, 1, 1, 1, 1] : List (Fin 2)) +> encCounterHalf specL tail)
        | succ dw' =>
            simp only [eval323, decTok, encL_pushL1n, encR_pushR110, encR_pushR1n, encCounterHalf, evalRecR_R0, evalRecR_RW, list_pow_one]
            rw [list_pow_succ_left ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) (dw' + 1), append_assoc_lb]
            exact step_A_000 (encCounterHalf specR L)
              (([1, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (dw' + 1)) +> encCounterHalf specL tail)
  | (.L0, 1) :: [] => simp [validR] at hvR
  | (.L0, 1) :: (.L0, _) :: _ => simp [validR] at hvR
  | (.L0, 1) :: (.L1, d1) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      have hd1_lt : d1 < 4 := by
        simp only [validR, List.isEmpty_cons, Bool.not_false, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hvR
        rcases hvR.1 with h0 | hm; cases h0; exact hm
      let r2 : List (TokL × ℕ) := decTok .L1 d1 tail
      have hvr2 : validR r2 = true := by
        cases d1 with
        | zero => exact validR_tail (validR_tail hvR)
        | succ _ => exact validR_dec_R1 (validR_tail hvR)
      refine ⟨?_, 5, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 2 hvL, hvr2⟩, ?_⟩
        have hlt := lKey_lt_32 L
        rw [rootDFA, lKey_pushL1n_2]
        refine dfaAcc_transfer_m (R₁ := (.L0, 1) :: (.L1, d1) :: tail) (rootADir_lt ⟨_, hlt⟩)
          (rootADir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩)
          [0, 0, 1] [] (le_A_001 ⟨_, hlt⟩) (encListR r2) ?_ ?_ ?_
        · cases d1 with
          | zero => simp [r2, encCounterHalf, evalRecR_R0, evalRecR_R1, list_pow_one, encCounterHalf_eq_encListR] <;> rfl
          | succ d1' =>
              simp only [r2, decTok, encCounterHalf, evalRecR_R0, evalRecR_R1, encCounterHalf_eq_encListR, encListR]
              rw [list_pow_succ_left ([1] : List (Fin 2)) (d1' + 1)]
              simp only [append_assoc_lb]; rfl
        · simp [r2, encCounterHalf_eq_encListR]
        · simpa [rootDFA] using hacc
      · cases d1 with
        | zero =>
            refine scp_same_AR (by decide) (hu_pushL1n 2 L)
              (huR_A0 [(.L0, 1), (.L1, 0)] [] tail rfl rfl)
              (by simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega)
              (by simp only [stackRecordBitLen]; omega)
              (by rw [bitLen_pushL1n]; omega)
        | succ d1' =>
            refine scp_same_AR (by decide) (hu_pushL1n 2 L)
              (huR_A0 [(.L0, 1), (.L1, d1' + 1)] [(.L1, d1')] tail rfl rfl)
              (by simp only [stackRecordBitLen, recLenR_R0, recLenR_R1]; omega)
              (by simp only [stackRecordBitLen, recLenR_R1]; omega)
              (by rw [bitLen_pushL1n]; omega)
      · cases d1 with
        | zero =>
            simp only [eval323, decTok, encL_pushL1n, encCounterHalf, evalRecR_R0, evalRecR_R1]
            exact step_A_001 (encCounterHalf specR L) (encCounterHalf specL tail)
        | succ d1' =>
            simp only [eval323, decTok, encL_pushL1n, encCounterHalf, evalRecR_R0, evalRecR_R1]
            rw [list_pow_succ_left ([1] : List (Fin 2)) (d1' + 1), append_assoc_lb]
            exact step_A_001 (encCounterHalf specR L) ((([1] : List (Fin 2)) ^ (d1' + 1)) +> encCounterHalf specL tail)
  | (.L0, 1) :: (.LW, dw) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 7, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 1 hvL, by simpa [validR] using validR_tail hvR⟩, ?_⟩
        have hlt := lKey_lt_32 L
        rw [rootDFA, lKey_pushL1n_1]
        refine dfaAcc_transfer_m (R₁ := (.L0, 1) :: (.LW, dw) :: tail) (rootADir_lt ⟨_, hlt⟩)
          (rootCDir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩)
          [0, 0, 0] [1, 1, 0] (le_A_000 ⟨_, hlt⟩)
          ([0, 1, 1, 1, 1, 1] ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ dw ++ encListR tail)) ?_ ?_ ?_
        · simp only [encCounterHalf, evalRecR_R0, evalRecR_RW, encCounterHalf_eq_encListR]
          rw [list_pow_succ_left ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) dw]
          simp only [append_assoc_lb]; rfl
        · simp only [encCounterHalf, evalRecR_R1, evalRecR_RW, encCounterHalf_eq_encListR]
          rw [list_pow_succ_left ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) dw]
          simp only [append_assoc_lb]; rfl
        · simpa [rootDFA] using hacc
      · refine scp_flip_AC (by decide) (hu_pushL1n 1 L)
          (huR_A0 [(.L0, 1)] [(.L1, 1)] ((.LW, dw) :: tail) rfl rfl)
          (by simp only [stackRecordBitLen, recLenR_R0]; omega)
          (by simp only [stackRecordBitLen, recLenR_R1]; omega) (fun hf => by cases hf) ?_
        simp only [eval323, encCounterHalf, evalRecR_R0, evalRecR_RW]
        rw [list_pow_succ_left ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) dw, append_assoc_lb]
        exact dir_A_000 (encCounterHalf specR L)
          (([0, 1, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ dw) +> encCounterHalf specL tail)
      · simp only [eval323, encL_pushL1n, encCounterHalf, evalRecR_R0, evalRecR_R1, evalRecR_RW]
        rw [list_pow_succ_left ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) dw, append_assoc_lb]
        exact step_A_000 (encCounterHalf specR L)
          (([0, 1, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ dw) +> encCounterHalf specL tail)
  | (.L0, d + 2) :: rest =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      have hne_rest : rest ≠ [] := by intro h; subst h; simp [validR] at hvR
      let r2 : List (TokL × ℕ) := decTok .L0 d rest
      have hvr2 : validR r2 = true := by
        cases d with
        | zero => exact validR_tail hvR
        | succ d' => exact validR_dec_R0 (validR_dec_R0 (validR_dec_R0 hvR))
      refine ⟨?_, 7, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 1 hvL, validR_pushR110 hvr2⟩, ?_⟩
        have hlt := lKey_lt_32 L
        rw [rootDFA, lKey_pushL1n_1]
        refine dfaAcc_transfer_m (R₁ := (.L0, d + 2) :: rest) (rootADir_lt ⟨_, hlt⟩)
          (rootCDir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩)
          [0, 0, 0] [1, 1, 0] (le_A_000 ⟨_, hlt⟩) (encListR r2) ?_ ?_ ?_
        · cases d with
          | zero => simp [r2, encCounterHalf, evalRecR_R0, encCounterHalf_eq_encListR] <;> rfl
          | succ d' =>
              simp only [r2, decTok, encCounterHalf, evalRecR_R0, encCounterHalf_eq_encListR, encListR]
              rw [show ([0] : List (Fin 2)) ^ (d' + 1 + 2 + 1) = [0, 0, 0] ++ ([0] : List (Fin 2)) ^ (d' + 1) by
                have hk : ([0] : List (Fin 2)) ^ 3 = [0, 0, 0] := rfl
                have := list_pow_add ([0] : List (Fin 2)) 3 (d' + 1)
                rw [hk, show 3 + (d' + 1) = d' + 1 + 2 + 1 by omega] at this; exact this]
              simp only [append_assoc_lb]
        · rw [encR_pushR110, encCounterHalf_eq_encListR]
        · simpa [rootDFA] using hacc
      · match d with
        | 0 =>
            obtain ⟨rd', wr', p', hu', hrd', hwr', _⟩ := hu_pushR110 rest
            have hp := hu_prepend [(.L0, 2)] [] hu'
            have hp' : CounterHalfUpdate specL ((.L0, 2) :: rest) (pushR110 rest) (3 + rd') wr' p' := by
              simpa [stackRecordBitLen, recLenR_R0] using hp
            refine scp_flip_AC (by decide) (hu_pushL1n 1 L) hp' (by omega) (by omega) ?_ ?_
            · intro _
              simp only [decTok, bitLen_pushL1n, bitLen_pushR110_ne hne_rest, stackRecordBitLen, recLenR_R0]; omega
            · simp only [eval323, encCounterHalf, evalRecR_R0]
              exact dir_A_000 (encCounterHalf specR L) (encCounterHalf specL rest)
        | 1 =>
            have hpush : pushR110 ((.L0, 0) :: rest) = (.L1, 1) :: (.L0, 1) :: rest := by
              cases rest with
              | nil => exact absurd rfl hne_rest
              | cons g gs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L0 => simp [validR] at hvR
                  | LW => rfl
                  | L1 =>
                      simp only [validR, List.isEmpty_cons, Bool.not_false, Bool.true_and,
                        Bool.and_eq_true, decide_eq_true_eq] at hvR
                      have hm : dg < 4 := by rcases hvR.1 with h0 | hlt; cases h0; exact hlt
                      match dg with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
            dsimp only [decTok]; rw [hpush]
            refine scp_flip_AC (by decide) (hu_pushL1n 1 L)
              (huR_A0 [(.L0, 3)] [(.L1, 1), (.L0, 1)] rest rfl rfl)
              (by simp only [stackRecordBitLen, recLenR_R0]; omega)
              (by simp only [stackRecordBitLen, recLenR_R1, recLenR_R0]; omega) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecR_R0]
            exact dir_A_000 (encCounterHalf specR L) ((0 : Fin 2) >> encCounterHalf specL rest)
        | d' + 2 =>
            have hpush : pushR110 ((.L0, d' + 1) :: rest) = (.L1, 1) :: (.L0, d' + 2) :: rest := rfl
            dsimp only [decTok]; rw [hpush]
            have huR := hu_caseB (spec := specL) [] [(.L1, 1)] .L0 (d' + 4) (d' + 2) rest rfl rfl (by decide)
            refine scp_flip_AC (by decide) (hu_pushL1n 1 L) huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) ?_ ?_
            · intro _
              simp only [bitLen_pushL1n, stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
            · simp only [eval323, encCounterHalf, evalRecR_R0]
              rw [show ([0] : List (Fin 2)) ^ (d' + 2 + 2 + 1) = [0, 0, 0] ++ ([0] : List (Fin 2)) ^ (d' + 2) by
                have hk : ([0] : List (Fin 2)) ^ 3 = [0, 0, 0] := rfl
                have := list_pow_add ([0] : List (Fin 2)) 3 (d' + 2)
                rw [hk, show 3 + (d' + 2) = d' + 2 + 2 + 1 by omega] at this; exact this, append_assoc_lb]
              exact dir_A_000 (encCounterHalf specR L) ((([0] : List (Fin 2)) ^ (d' + 2)) +> encCounterHalf specL rest)
      · cases d with
        | zero =>
            simp only [eval323, decTok, encL_pushL1n, encR_pushR110, encCounterHalf, evalRecR_R0]
            exact step_A_000 (encCounterHalf specR L) (encCounterHalf specL rest)
        | succ d' =>
            simp only [eval323, decTok, encL_pushL1n, encR_pushR110, encCounterHalf, evalRecR_R0]
            rw [show ([0] : List (Fin 2)) ^ (d' + 1 + 2 + 1) = [0, 0, 0] ++ ([0] : List (Fin 2)) ^ (d' + 1) by
              have hk : ([0] : List (Fin 2)) ^ 3 = [0, 0, 0] := rfl
              have := list_pow_add ([0] : List (Fin 2)) 3 (d' + 1)
              rw [hk, show 3 + (d' + 1) = d' + 1 + 2 + 1 by omega] at this; exact this, append_assoc_lb]
            exact step_A_000 (encCounterHalf specR L) ((([0] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specL rest)

set_option maxHeartbeats 1600000 in
-- Large multi-branch case split over left-stack token prefixes.
private theorem step_sound_mCL (L : List (TokR × ℕ)) (R : List (TokL × ℕ))
    (s' : GLCState ListCounterMode TokR TokL)
    (hv : validState323 ⟨.mAR, L, R⟩ = true)
    (hstep : stepMacro323 ⟨.mAR, L, R⟩ = some s') :
    validState323 s' = true ∧
    ∃ k_step,
      StrictCounterProgress tm323 specR specL eval323
        modeIsRight323 modePfxL323 modePfxR323 ⟨.mAR, L, R⟩ s' k_step ∧
      multiStep tm323 (eval323 ⟨.mAR, L, R⟩) k_step = some (eval323 s') := by
  simp only [validState323, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, hvR⟩, hacc⟩
  match L with
  | [] =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      have hRne : R ≠ [] := R_ne_nil_of_zero_L (by decide) hacc
      refine ⟨?_, 6, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨rfl, validR_pushR0 hvR⟩, ?_⟩
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨0, by decide⟩) (rootADir_lt ⟨0, by decide⟩)
          [] [0] (by decide) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushR0, encCounterHalf_eq_encListR]; rfl
        · simpa [rootDFA, lKey] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR0 R
        refine scp_flip_CA (by decide) (hu_id specR []) huR (by omega) (by omega)
          (fun _ => by rw [bitLen_pushR0_ne hRne]; omega) (fun hf => by cases hf) ?_
        have h0 : (default : ListBlank (Fin 2)) = ([0, 0, 0] : List (Fin 2)) +> default := by
          simp [ListBlank.append, zero_cons_default_lb]
        simp only [eval323, encCounterHalf]
        rw [h0]; exact dir_C_000 default (encCounterHalf specL R)
      · have h0 : (default : ListBlank (Fin 2)) = ([0, 0, 0] : List (Fin 2)) +> default := by
          simp [ListBlank.append, zero_cons_default_lb]
        simp only [eval323, encCounterHalf, encR_pushR0]
        conv_lhs => rw [show (default : ListBlank (Fin 2)) = ([0, 0, 0] : List (Fin 2)) +> default from h0]
        exact step_C_000 default (encCounterHalf specL R)
  | (.RV, d) :: rest =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 7 * (d + 1), ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_tail hvL, validR_pushRFromLV d hvR⟩, ?_⟩
        have hlt := lKey_lt_32 rest
        have hle : dfaLe (rootCDir 18)
            (runBits (rootCDir (lKey rest))
              ([1, 1, 1, 1] ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d) ++ [0, 0, 1])) = true := by
          cases d with
          | zero =>
              have h0 : ([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 0 = [] := rfl
              rw [h0, List.append_nil, runBits_append]
              exact le_C_LV0 ⟨_, hlt⟩
          | succ d' =>
              have hq1 := runBits_lt (rootCDir_lt ⟨_, hlt⟩) [1, 1, 1, 1]
              rw [List.append_assoc, runBits_append, runBits_append, runBits_powW _ hq1 d']
              cases d' with
              | zero => exact le_C_LV1 ⟨_, hlt⟩
              | succ _ => exact le_C_LV2 ⟨_, hlt⟩
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨18, by decide⟩) (rootCDir_lt ⟨_, hlt⟩)
          [] ([1, 1, 1, 1] ++ (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d) ++ [0, 0, 1]) hle (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushRFromLV, encCounterHalf_eq_encListR, append_assoc_lb, append_assoc_lb]
        · simpa [rootDFA, lKey] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_pushRFromLV d R
        refine scp_same_CL (by omega)
          (huL_A0 [(.RV, d)] [] rest rfl rfl)
          huR
          (by simp only [stackRecordBitLen, recLenL_LV]; omega)
          (by simp only [stackRecordBitLen]; omega)
          (by rw [bitLen_pushRFromLV]; omega)
      · simp only [eval323, encCounterHalf, evalRecL_LV, encR_pushRFromLV]
        exact step_C_LV d (encCounterHalf specR rest) (encCounterHalf specL R)
  | (.R1, 0) :: [] =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 3, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨rfl, hvR⟩, ?_⟩
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨lKey [(.R1, 0)], by decide⟩) (rootADir_lt ⟨0, by decide⟩)
          [] [] (by decide) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · simp [encCounterHalf_eq_encListR]
        · simpa [rootDFA] using hacc
      · refine scp_flip_CA (by decide) (huL_A0 [(.R1, 0)] [] [] rfl rfl) (hu_id specL R)
          (by simp only [stackRecordBitLen, recLenL_L1]; omega)
          (by simp only [stackRecordBitLen]; omega) (fun hf => by cases hf) (fun hf => by cases hf) ?_
        have h0 : encCounterHalf specR [(.R1, 0)] = ([1, 0] : List (Fin 2)) +> default := by
          simp [encCounterHalf, evalRecL_L1, list_pow_one, ListBlank.append, zero_cons_default_lb]
        simp only [eval323, h0]; exact dir_C_10 default (encCounterHalf specL R)
      · have h0 : encCounterHalf specR [(.R1, 0)] = ([1, 0] : List (Fin 2)) +> default := by
          simp [encCounterHalf, evalRecL_L1, list_pow_one, ListBlank.append, zero_cons_default_lb]
        simp only [eval323, encCounterHalf]
        change multiStep tm323 (encCounterHalf specR [(.R1, 0)] <{{2}} encCounterHalf specL R) 3 = _
        rw [h0]; exact step_C_10 default (encCounterHalf specL R)
  | (.R1, 0) :: (.R1, _) :: _ => simp [validL] at hvL
  | (.R1, 0) :: (.R0, d0) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .R0 d0 tail
      have hvtl : validL tl = true := by
        cases d0 with
        | zero => exact validL_tail (validL_tail hvL)
        | succ _ => exact validL_dec_L0 (validL_tail hvL)
      refine ⟨?_, 3, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨hvtl, hvR⟩, ?_⟩
        have hlt := lKey_lt_32 tl
        have hl : lKey ((.R1, 0) :: (.R0, d0) :: tail) = keyPush1 (keyPush0 (lKey tl)) := by
          rw [lKey_cons_L1 0]; dsimp only [decTok]; rw [lKey_cons_L0 d0]
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, hlt⟩⟩⟩)
          (rootADir_lt ⟨_, hlt⟩) [] [] (le_C_10 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · simp [encCounterHalf_eq_encListR]
        · simpa [rootDFA, hl] using hacc
      · cases d0 with
        | zero =>
            refine scp_flip_CA (by decide) (huL_A0 [(.R1, 0), (.R0, 0)] [] tail rfl rfl) (hu_id specL R)
              (by simp only [stackRecordBitLen, recLenL_L1, recLenL_L0]; omega)
              (by simp only [stackRecordBitLen]; omega) (fun hf => by cases hf) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L1, evalRecL_L0, list_pow_one]
            exact dir_C_10 (encCounterHalf specR tail) (encCounterHalf specL R)
        | succ d0' =>
            have huL := hu_caseB (spec := specR) [(.R1, 0)] [] .R0 (d0' + 1) d0' tail rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL (hu_id specL R) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (fun hf => by cases hf) ?_ ?_
            · intro _; simp only [decTok, stackRecordBitLen, recLenL_L1, recLenL_L0]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L1, evalRecL_L0, list_pow_one]
              rw [list_pow_succ_left ([0] : List (Fin 2)) (d0' + 1), append_assoc_lb]
              exact dir_C_10 ((([0] : List (Fin 2)) ^ (d0' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      · cases d0 with
        | zero =>
            simp only [eval323, decTok, encCounterHalf, evalRecL_L1, evalRecL_L0, list_pow_one]
            exact step_C_10 (encCounterHalf specR tail) (encCounterHalf specL R)
        | succ d0' =>
            simp only [eval323, decTok, encCounterHalf, evalRecL_L1, evalRecL_L0, list_pow_one]
            rw [list_pow_succ_left ([0] : List (Fin 2)) (d0' + 1), append_assoc_lb]
            exact step_C_10 ((([0] : List (Fin 2)) ^ (d0' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
  | (.R1, 0) :: (.R01, d01) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .R01 d01 tail
      have hvtl : validL tl = true := by
        cases d01 with
        | zero => exact validL_tail (validL_tail hvL)
        | succ _ => exact validL_dec_L01 (validL_tail hvL)
      refine ⟨?_, 3, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 0 hvtl, hvR⟩, ?_⟩
        have hlt := lKey_lt_32 tl
        have hl : lKey ((.R1, 0) :: (.R01, d01) :: tail) = keyPush1 (keyPush0 (keyPush1 (lKey tl))) := by
          rw [lKey_cons_L1 0]; dsimp only [decTok]; rw [lKey_cons_L01 d01]
        have hlt1 := keyPush1_lt ⟨_, hlt⟩
        rw [rootDFA, lKey_pushL1n_0]
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, hlt1⟩⟩⟩)
          (rootADir_lt ⟨_, hlt1⟩) [] [] (le_C_10 ⟨_, hlt1⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · simp [encCounterHalf_eq_encListR]
        · simpa [rootDFA, hl] using hacc
      · cases d01 with
        | zero =>
            have huL := hu_prepend [(.R1, 0), (.R01, 0)] [] (hu_pushL1n 0 tail)
            have huL' : CounterHalfUpdate specR ((.R1, 0) :: (.R01, 0) :: tail) (pushL1n 0 tail) 3 1 false := by
              simpa [stackRecordBitLen, recLenL_L1, recLenL_L01] using huL
            refine scp_flip_CA (by decide) huL' (hu_id specL R) (by omega) (by omega)
              (fun hf => by cases hf) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L1, evalRecL_L01, list_pow_one]
            exact dir_C_10 ((1 : Fin 2) >> encCounterHalf specR tail) (encCounterHalf specL R)
        | succ d01' =>
            have hpush : pushL1n 0 ((.R01, d01') :: tail) = (.R1, 0) :: (.R01, d01') :: tail := rfl
            dsimp only [decTok]; rw [hpush]
            have huL := hu_caseB (spec := specR) [(.R1, 0)] [(.R1, 0)] .R01 (d01' + 1) d01' tail rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL (hu_id specL R) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (fun hf => by cases hf) ?_ ?_
            · intro _; simp only [decTok, stackRecordBitLen, recLenL_L1, recLenL_L01]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L1, evalRecL_L01, list_pow_one]
              rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d01' + 1), append_assoc_lb]
              exact dir_C_10 ((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ (d01' + 1)) +> encCounterHalf specR tail)
                (encCounterHalf specL R)
      · cases d01 with
        | zero =>
            simp only [eval323, decTok, encL_pushL1n, encCounterHalf, evalRecL_L1, evalRecL_L01, list_pow_one]
            exact step_C_10 ((1 : Fin 2) >> encCounterHalf specR tail) (encCounterHalf specL R)
        | succ d01' =>
            simp only [eval323, decTok, encL_pushL1n, encCounterHalf, evalRecL_L1, evalRecL_L01, list_pow_one]
            rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d01' + 1), append_assoc_lb]
            exact step_C_10 ((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ (d01' + 1)) +> encCounterHalf specR tail)
              (encCounterHalf specL R)
  | (.R1, 0) :: (.RV, dv) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .RV dv tail
      have hvtl : validL tl = true := by
        cases dv with
        | zero => exact validL_tail (validL_tail hvL)
        | succ _ => exact validL_dec_LV (validL_tail hvL)
      refine ⟨?_, 3, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL_101111 hvtl, hvR⟩, ?_⟩
        have hlt := lKey_lt_32 tl
        have hkey1 : keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1 (lKey tl)))))) < 32 :=
          keyPush1_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩⟩⟩
        have hl : lKey ((.R1, 0) :: (.RV, dv) :: tail) =
            keyPush1 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1 (lKey tl)))))))) := by
          rw [lKey_cons_L1 0]; dsimp only [decTok]; rw [lKey_cons_LV dv]
        rw [rootDFA, lKey_pushL_101111]
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, hkey1⟩⟩⟩)
          (rootADir_lt ⟨_, hkey1⟩) [] [] (le_C_10 ⟨_, hkey1⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · simp [encCounterHalf_eq_encListR]
        · simpa [rootDFA, hl] using hacc
      · cases dv with
        | zero =>
            have huL := hu_prepend [(.R1, 0), (.RV, 0)] [] (hu_pushL_101111 tail)
            have huL' : CounterHalfUpdate specR ((.R1, 0) :: (.RV, 0) :: tail) (pushL_101111 tail) 8 6 false := by
              simpa [stackRecordBitLen, recLenL_L1, recLenL_LV] using huL
            refine scp_flip_CA (by decide) huL' (hu_id specL R) (by omega) (by omega)
              (fun hf => by cases hf) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L1, evalRecL_LV, list_pow_one]
            exact dir_C_10 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> encCounterHalf specR tail) (encCounterHalf specL R)
        | succ dv' =>
            have hpush : pushL_101111 ((.RV, dv') :: tail) = (.R1, 0) :: (.R01, 0) :: (.R1, 2) :: (.RV, dv') :: tail := rfl
            dsimp only [decTok]; rw [hpush]
            have huL := hu_caseB (spec := specR) [(.R1, 0)] [(.R1, 0), (.R01, 0), (.R1, 2)] .RV (dv' + 1) dv' tail rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL (hu_id specL R) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (fun hf => by cases hf) ?_ ?_
            · intro _; simp only [decTok, stackRecordBitLen, recLenL_L1, recLenL_L01, recLenL_LV]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L1, evalRecL_LV, list_pow_one]
              rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (dv' + 1), append_assoc_lb]
              exact dir_C_10 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (dv' + 1)) +> encCounterHalf specR tail)
                (encCounterHalf specL R)
      · cases dv with
        | zero =>
            simp only [eval323, decTok, encL_pushL_101111, encCounterHalf, evalRecL_L1, evalRecL_LV, list_pow_one]
            exact step_C_10 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> encCounterHalf specR tail) (encCounterHalf specL R)
        | succ dv' =>
            simp only [eval323, decTok, encL_pushL_101111, encCounterHalf, evalRecL_L1, evalRecL_LV, list_pow_one]
            rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (dv' + 1), append_assoc_lb]
            exact step_C_10 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (dv' + 1)) +> encCounterHalf specR tail)
              (encCounterHalf specL R)
  | (.R1, d + 1) :: rest =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      set k := (d + 2) / 2 with hk_def
      have hk_pos : 1 ≤ k := by omega
      have h2km : 2 * k - 1 + 1 = 2 * k := by omega
      have hsplit : ([1] : List (Fin 2)) ^ (d + 2) =
          (([1, 1] : List (Fin 2)) ^ k) ++ (if (d + 2) % 2 = 0 then [] else [1]) := list_pow_one_split (d + 2)
      have hpow1 : ([1] : List (Fin 2)) ^ (2 * k) = ([1, 1] : List (Fin 2)) ^ k := by
        have hs := list_pow_one_split (2 * k)
        simpa [show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega] using hs
      refine ⟨?_, 2 * k, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        have hvnL : validL (if (d + 2) % 2 == 0 then rest else (.R1, 0) :: rest) = true := by
          by_cases he : (d + 2) % 2 = 0
          · simp [he, validL_tail hvL]
          · simp only [beq_iff_eq, he, ↓reduceIte]
            simp only [validL] at hvL ⊢; exact hvL
        refine ⟨⟨hvnL, validR_pushR1n (2 * k - 1) hvR⟩, ?_⟩
        simp only [rootDFA] at hacc ⊢
        have hq1 : rootCDir (lKey ((.R1, d + 1) :: rest)) < 41 :=
          rootCDir_lt ⟨lKey ((.R1, d + 1) :: rest), lKey_lt_32 ((.R1, d + 1) :: rest)⟩
        have hq2 : rootCDir (lKey (if (d + 2) % 2 == 0 then rest else (.R1, 0) :: rest)) < 41 :=
          rootCDir_lt ⟨_, lKey_lt_32 (if (d + 2) % 2 == 0 then rest else (.R1, 0) :: rest)⟩
        rw [runRDFA_eq_runBits hq1] at hacc
        rw [runRDFA_eq_runBits hq2]
        rw [lKey_eq_lKeyBits] at hacc ⊢
        have hacc' : dfaAcc (runBits (rootCDir (lKeyBits ((([1, 1] : List (Fin 2)) ^ k) ++
            encListL (if (d + 2) % 2 == 0 then rest else (.R1, 0) :: rest)))) (encListR R)) = true := by
          by_cases he : (d + 2) % 2 = 0
          · simp only [beq_iff_eq, he, ↓reduceIte]
            simp only [encListL, evalRecL_L1, hsplit, he, ↓reduceIte, List.nil_append, List.append_assoc] at hacc
            exact hacc
          · simp only [beq_iff_eq, he, ↓reduceIte]
            simp only [encListL, evalRecL_L1, hsplit, he, ↓reduceIte, List.append_assoc] at hacc
            simpa [encListL, evalRecL_L1, list_pow_one] using hacc
        have hstep_res := dfaAcc_C_L1_sweep k _ (encListR R) hacc'
        have hReq : encListR (pushR1n (2 * k - 1) R) +> (default : ListBlank (Fin 2)) =
            ((([1, 1] : List (Fin 2)) ^ k) ++ encListR R) +> default := by
          rw [← encCounterHalf_eq_encListR, encR_pushR1n, h2km, hpow1, encCounterHalf_eq_encListR, append_assoc_lb]
        rw [dfaAcc_eq_of_lb_eq (rootCDir_lt ⟨_, lKeyBits_lt_32 _⟩) hReq]
        exact hstep_res
      · by_cases he : (d + 2) % 2 = 0
        · simp only [beq_iff_eq, he, ↓reduceIte]
          have h2k : d + 2 = 2 * k := by omega
          refine scp_same_CL (by omega)
            (huL_A0 [(.R1, d + 1)] [] rest rfl rfl)
            (hu_pushR1n (2 * k - 1) R)
            (by simp only [stackRecordBitLen, recLenL_L1]; omega)
            (by simp only [stackRecordBitLen]; omega)
            (by rw [bitLen_pushR1n]; omega)
        · simp only [beq_iff_eq, he, ↓reduceIte]
          have h2k : d + 2 = 2 * k + 1 := by omega
          refine scp_same_CL (by omega)
            (huL_A0 [(.R1, d + 1)] [(.R1, 0)] rest rfl rfl)
            (hu_pushR1n (2 * k - 1) R)
            (by simp only [stackRecordBitLen, recLenL_L1]; omega)
            (by simp only [stackRecordBitLen, recLenL_L1]; omega)
            (by rw [bitLen_pushR1n]; omega)
      · simp only [eval323, encR_pushR1n, h2km, hpow1, encCounterHalf, evalRecL_L1]
        rw [hsplit, append_assoc_lb]
        by_cases he : (d + 2) % 2 = 0
        · simp only [beq_iff_eq, he, ↓reduceIte, if_true, ListBlank.append]
          exact step_C_L1_sweep k (encCounterHalf specR rest) (encCounterHalf specL R)
        · simp only [beq_iff_eq, he, ↓reduceIte, if_false]
          simpa [encCounterHalf, evalRecL_L1, list_pow_one] using
            step_C_L1_sweep k ((1 : Fin 2) >> encCounterHalf specR rest) (encCounterHalf specL R)
  | (.R01, d + 2) :: rest =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .R01 d rest
      have hvtl : validL tl = true := by
        cases d with
        | zero => exact validL_tail hvL
        | succ _ => exact validL_dec_L01 (validL_dec_L01 (validL_dec_L01 hvL))
      refine ⟨?_, 11, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 3 hvtl, hvR⟩, ?_⟩
        have hlt := lKey_lt_32 tl
        rw [rootDFA, lKey_pushL1n_3]
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨18, by decide⟩)
          (rootADir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩⟩)
          [] [] (le_C_L01_ge2 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · simp [encCounterHalf_eq_encListR]
        · simpa [rootDFA, lKey, keyPush01n] using hacc
      · cases d with
        | zero =>
            have huL := hu_prepend [(.R01, 2)] [] (hu_pushL1n 3 rest)
            have huL' : CounterHalfUpdate specR ((.R01, 2) :: rest) (pushL1n 3 rest) 6 4 false := by
              simpa [stackRecordBitLen, recLenL_L01] using huL
            refine scp_flip_CA (by decide) huL' (hu_id specL R) (by omega) (by omega)
              (fun hf => by cases hf) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L01]
            exact dir_C_010101 (encCounterHalf specR rest) (encCounterHalf specL R)
        | succ d' =>
            have hpush : pushL1n 3 ((.R01, d') :: rest) = (.R1, 3) :: (.R01, d') :: rest := rfl
            dsimp only [decTok]; rw [hpush]
            have huL := hu_caseB (spec := specR) [] [(.R1, 3)] .R01 (d' + 3) d' rest rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL (hu_id specL R) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (fun hf => by cases hf) ?_ ?_
            · intro _; simp only [decTok, stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L01]
              rw [show ([0, 1] : List (Fin 2)) ^ (d' + 1 + 2 + 1) = [0, 1, 0, 1, 0, 1] ++ ([0, 1] : List (Fin 2)) ^ (d' + 1) by
                have hk : ([0, 1] : List (Fin 2)) ^ 3 = [0, 1, 0, 1, 0, 1] := rfl
                have := list_pow_add ([0, 1] : List (Fin 2)) 3 (d' + 1)
                rw [hk, show 3 + (d' + 1) = d' + 1 + 2 + 1 by omega] at this; exact this, append_assoc_lb]
              exact dir_C_010101 ((([0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR rest) (encCounterHalf specL R)
      · cases d with
        | zero =>
            simp only [eval323, decTok, encL_pushL1n, encCounterHalf, evalRecL_L01]
            exact step_C_010101 (encCounterHalf specR rest) (encCounterHalf specL R)
        | succ d' =>
            simp only [eval323, decTok, encL_pushL1n, encCounterHalf, evalRecL_L01]
            rw [show ([0, 1] : List (Fin 2)) ^ (d' + 1 + 2 + 1) = [0, 1, 0, 1, 0, 1] ++ ([0, 1] : List (Fin 2)) ^ (d' + 1) by
              have hk : ([0, 1] : List (Fin 2)) ^ 3 = [0, 1, 0, 1, 0, 1] := rfl
              have := list_pow_add ([0, 1] : List (Fin 2)) 3 (d' + 1)
              rw [hk, show 3 + (d' + 1) = d' + 1 + 2 + 1 by omega] at this; exact this, append_assoc_lb]
            exact step_C_010101 ((([0, 1] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR rest) (encCounterHalf specL R)
  | (.R01, 1) :: rest =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 3, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 0 (validL_tail hvL), validR_pushR001 hvR⟩, ?_⟩
        have hlt := lKey_lt_32 rest
        have hlt1 := keyPush1_lt ⟨_, hlt⟩
        have hl : lKey ((.R01, 1) :: rest) = keyPush0 (keyPush1 (keyPush0 (keyPush1 (lKey rest)))) := rfl
        rw [rootDFA, lKey_pushL1n_0]
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, hlt1⟩⟩⟩⟩)
          (rootCDir_lt ⟨_, hlt1⟩) [] [0, 0, 1] (le_C_010 ⟨_, hlt1⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushR001, encCounterHalf_eq_encListR]
        · simpa [rootDFA, hl] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_pushR001 R
        have huL := hu_prepend [(.R01, 1)] [] (hu_pushL1n 0 rest)
        have huL' : CounterHalfUpdate specR ((.R01, 1) :: rest) (pushL1n 0 rest) 4 1 false := by
          simpa [stackRecordBitLen, recLenL_L01] using huL
        refine scp_same_CL (by decide) huL' huR (by omega) (by omega)
          (by rw [bitLen_pushR001]; omega)
      · simp only [eval323, encL_pushL1n, encR_pushR001, encCounterHalf, evalRecL_L01]
        exact step_C_010 ((1 : Fin 2) >> encCounterHalf specR rest) (encCounterHalf specL R)
  | (.R01, 0) :: [] =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      refine ⟨?_, 3, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨rfl, validR_pushR001 hvR⟩, ?_⟩
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨lKey [(.R01, 0)], by decide⟩) (rootCDir_lt ⟨0, by decide⟩)
          [] [0, 0, 1] (by decide) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushR001, encCounterHalf_eq_encListR]
        · simpa [rootDFA] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_pushR001 R
        refine scp_same_CL (by decide) (huL_A0 [(.R01, 0)] [] [] rfl rfl) huR
          (by simp only [stackRecordBitLen, recLenL_L01]; omega)
          (by simp only [stackRecordBitLen]; omega)
          (by rw [bitLen_pushR001]; omega)
      · have h0 : encCounterHalf specR [(.R01, 0)] = ([0, 1, 0] : List (Fin 2)) +> default := by
          simp [encCounterHalf, evalRecL_L01, list_pow_one, ListBlank.append, zero_cons_default_lb]
        simp only [eval323, encR_pushR001, encCounterHalf]
        change multiStep tm323 (encCounterHalf specR [(.R01, 0)] <{{2}} encCounterHalf specL R) 3 = _
        rw [h0]; exact step_C_010 default (encCounterHalf specL R)
  | (.R01, 0) :: (.R01, _) :: _ => simp [validL] at hvL
  | (.R01, 0) :: (.R1, d1) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let l2 : List (TokR × ℕ) := decTok .R1 d1 tail
      have hvl2 : validL l2 = true := by
        cases d1 with
        | zero => exact validL_tail (validL_tail hvL)
        | succ _ => exact validL_dec_L1 (validL_tail hvL)
      refine ⟨?_, 5, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL0 hvl2, hvR⟩, ?_⟩
        have hlt := lKey_lt_32 l2
        have hl : lKey ((.R01, 0) :: (.R1, d1) :: tail) = keyPush0 (keyPush1 (keyPush1 (lKey l2))) := by
          rw [lKey_cons_L01 0]; dsimp only [decTok]; rw [lKey_cons_L1 d1]
        rw [rootDFA, lKey_pushL0]
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩)
          (rootADir_lt ⟨_, keyPush0_lt ⟨_, hlt⟩⟩) [] [] (le_C_011 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · simp [encCounterHalf_eq_encListR]
        · simpa [rootDFA, hl] using hacc
      · match d1 with
        | 0 =>
            have hnotL1 : ∀ m r, tail ≠ (.R1, m) :: r := by
              intro m r h; subst h; simp [validL] at hvL
            have huL : ∃ rd wr, CounterHalfUpdate specR ((.R01, 0) :: (.R1, 0) :: tail) (pushL0 tail) rd wr false ∧
                rd ≤ 3 ∧ wr ≤ 1 := by
              cases tail with
              | nil => exact ⟨3, 0, huL_A [(.R01, 0), (.R1, 0)] [] [] rfl rfl (by decide) rfl, by omega, by omega⟩
              | cons g gs =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R1 => exact absurd rfl (hnotL1 dg gs)
                  | R0 =>
                      have h := hu_caseB (spec := specR) [(.R01, 0), (.R1, 0)] [] .R0 dg (dg + 1) gs rfl rfl (by decide)
                      exact ⟨3, 1, hu_eq h (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0]; simp only [specR, List.length_cons, List.length_nil]; try omega) (by simp; try omega), by omega, by omega⟩
                  | RV | R01 =>
                      exact ⟨3, 1, huL_A [(.R01, 0), (.R1, 0)] [(.R0, 0)] _ rfl rfl (by decide) (by decide),
                        by omega, by omega⟩
            obtain ⟨rdL, wrL, hL', hrdL, hwrL⟩ := huL
            refine scp_flip_CA (by decide) hL' (hu_id specL R) (by omega) (by omega)
              (fun hf => by cases hf) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L01, evalRecL_L1, list_pow_one]
            exact dir_C_011 (encCounterHalf specR tail) (encCounterHalf specL R)
        | 1 =>
            obtain ⟨rd', wr', p', hu', hrd', hwr'⟩ := hu_pushL01 0 tail
            have hp := hu_prepend [(.R01, 0), (.R1, 1)] [] hu'
            have hp' : CounterHalfUpdate specR ((.R01, 0) :: (.R1, 1) :: tail) (pushL01 0 tail) (4 + rd') wr' p' := by
              simpa [stackRecordBitLen, recLenL_L01, recLenL_L1] using hp
            refine scp_flip_CA (by decide) hp' (hu_id specL R) (by omega) (by omega) (fun hf => by cases hf) ?_ ?_
            · intro _; simp only [decTok, pushL0, bitLen_pushL01, stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L01, evalRecL_L1, list_pow_one]
              exact dir_C_011 ((1 : Fin 2) >> encCounterHalf specR tail) (encCounterHalf specL R)
        | d1' + 2 =>
            have hpush : pushL0 ((.R1, d1' + 1) :: tail) = (.R01, 0) :: (.R1, d1') :: tail := by
              simp [pushL0, pushL01]
            dsimp only [decTok]; rw [hpush]
            have huL := hu_caseB (spec := specR) [(.R01, 0)] [(.R01, 0)] .R1 (d1' + 2) d1' tail rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL (hu_id specL R) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (fun hf => by cases hf) ?_ ?_
            · intro _; simp only [decTok, stackRecordBitLen, recLenL_L01, recLenL_L1]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L01, evalRecL_L1, list_pow_one]
              rw [list_pow_succ_left ([1] : List (Fin 2)) (d1' + 2), append_assoc_lb]
              exact dir_C_011 ((([1] : List (Fin 2)) ^ (d1' + 2)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      · cases d1 with
        | zero =>
            simp only [eval323, decTok, encL_pushL0, encCounterHalf, evalRecL_L01, evalRecL_L1, list_pow_one]
            exact step_C_011 (encCounterHalf specR tail) (encCounterHalf specL R)
        | succ d1' =>
            simp only [eval323, decTok, encL_pushL0, encCounterHalf, evalRecL_L01, evalRecL_L1, list_pow_one]
            rw [list_pow_succ_left ([1] : List (Fin 2)) (d1' + 1), append_assoc_lb]
            exact step_C_011 ((([1] : List (Fin 2)) ^ (d1' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
  | (.R01, 0) :: (.RV, dv) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .RV dv tail
      have hvtl : validL tl = true := by
        cases dv with
        | zero => exact validL_tail (validL_tail hvL)
        | succ _ => exact validL_dec_LV (validL_tail hvL)
      refine ⟨?_, 6, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 3 hvtl, validR_pushR001 hvR⟩, ?_⟩
        have hlt := lKey_lt_32 tl
        rw [rootDFA, lKey_pushL1n_3]
        refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨18, by decide⟩)
          (rootADir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩⟩)
          [] [0, 0, 1] (le_C_L01_LV ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushR001, encCounterHalf_eq_encListR]
        · simpa [rootDFA, lKey, keyPush01n, keyPush0, keyPush1] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_pushR001 R
        cases dv with
        | zero =>
            have huL := hu_prepend [(.R01, 0), (.RV, 0)] [] (hu_pushL1n 3 tail)
            have huL' : CounterHalfUpdate specR ((.R01, 0) :: (.RV, 0) :: tail) (pushL1n 3 tail) 9 4 false := by
              simpa [stackRecordBitLen, recLenL_L01, recLenL_LV] using huL
            refine scp_flip_CA (by decide) huL' huR (by omega) (by omega)
              (fun _ => by rw [bitLen_pushR001]; omega) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L01, evalRecL_LV, list_pow_one]
            exact dir_C_01_LV (encCounterHalf specR tail) (encCounterHalf specL R)
        | succ dv' =>
            have hpush : pushL1n 3 ((.RV, dv') :: tail) = (.R1, 3) :: (.RV, dv') :: tail := rfl
            dsimp only [decTok]; rw [hpush]
            have huL := hu_caseB (spec := specR) [(.R01, 0)] [(.R1, 3)] .RV (dv' + 1) dv' tail rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega)
              (fun _ => by rw [bitLen_pushR001]; omega) ?_ ?_
            · intro _; simp only [decTok, bitLen_pushR001, stackRecordBitLen, recLenL_L01, recLenL_LV, recLenL_L1]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L01, evalRecL_LV, list_pow_one]
              rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (dv' + 1), append_assoc_lb]
              exact dir_C_01_LV ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (dv' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      · cases dv with
        | zero =>
            simp only [eval323, decTok, encL_pushL1n, encR_pushR001, encCounterHalf, evalRecL_L01, evalRecL_LV, list_pow_one]
            exact step_C_01_LV (encCounterHalf specR tail) (encCounterHalf specL R)
        | succ dv' =>
            simp only [eval323, decTok, encL_pushL1n, encR_pushR001, encCounterHalf, evalRecL_L01, evalRecL_LV, list_pow_one]
            rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (dv' + 1), append_assoc_lb]
            exact step_C_01_LV ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (dv' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
  | (.R01, 0) :: (.R0, d0) :: tail =>
      match d0 with
      | 0 =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          refine ⟨?_, 3, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨validL_tail (validL_tail hvL), validR_pushR001 hvR⟩, ?_⟩
            have hlt := lKey_lt_32 tail
            have hl : lKey ((.R01, 0) :: (.R0, 0) :: tail) = keyPush0 (keyPush1 (keyPush0 (lKey tail))) := rfl
            refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, hlt⟩⟩⟩⟩)
              (rootCDir_lt ⟨_, hlt⟩) [] [0, 0, 1] (le_C_010 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
            · simp [encCounterHalf_eq_encListR]
            · rw [encR_pushR001, encCounterHalf_eq_encListR]
            · simpa [rootDFA, hl] using hacc
          · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_pushR001 R
            refine scp_same_CL (by decide) (huL_A0 [(.R01, 0), (.R0, 0)] [] tail rfl rfl) huR
              (by simp only [stackRecordBitLen, recLenL_L01, recLenL_L0]; omega)
              (by simp only [stackRecordBitLen]; omega)
              (by rw [bitLen_pushR001]; omega)
          · simp only [eval323, encR_pushR001, encCounterHalf, evalRecL_L01, evalRecL_L0, list_pow_one]
            exact step_C_010 (encCounterHalf specR tail) (encCounterHalf specL R)
      | 1 =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          refine ⟨?_, 3, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨validL_dec_L0 (validL_tail hvL), validR_pushR001 hvR⟩, ?_⟩
            have hlt := lKey_lt_32 ((.R0, 0) :: tail)
            have hl : lKey ((.R01, 0) :: (.R0, 1) :: tail) = keyPush0 (keyPush1 (keyPush0 (lKey ((.R0, 0) :: tail)))) := rfl
            refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, hlt⟩⟩⟩⟩)
              (rootCDir_lt ⟨_, hlt⟩) [] [0, 0, 1] (le_C_010 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
            · simp [encCounterHalf_eq_encListR]
            · rw [encR_pushR001, encCounterHalf_eq_encListR]
            · simpa [rootDFA, hl] using hacc
          · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_pushR001 R
            refine scp_same_CL (by decide) (huL_A0 [(.R01, 0), (.R0, 1)] [(.R0, 0)] tail rfl rfl) huR
              (by simp only [stackRecordBitLen, recLenL_L01, recLenL_L0]; omega)
              (by simp only [stackRecordBitLen, recLenL_L0]; omega)
              (by rw [bitLen_pushR001]; omega)
          · simp only [eval323, encR_pushR001, encCounterHalf, evalRecL_L01, evalRecL_L0, list_pow_one]
            exact step_C_010 ((0 : Fin 2) >> encCounterHalf specR tail) (encCounterHalf specL R)
      | 2 =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          refine ⟨?_, 3, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨validL_dec_L0 (validL_tail hvL), validR_pushR001 hvR⟩, ?_⟩
            have hlt := lKey_lt_32 ((.R0, 1) :: tail)
            have hl : lKey ((.R01, 0) :: (.R0, 2) :: tail) = keyPush0 (keyPush1 (keyPush0 (lKey ((.R0, 1) :: tail)))) := rfl
            refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, hlt⟩⟩⟩⟩)
              (rootCDir_lt ⟨_, hlt⟩) [] [0, 0, 1] (le_C_010 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
            · simp [encCounterHalf_eq_encListR]
            · rw [encR_pushR001, encCounterHalf_eq_encListR]
            · simpa [rootDFA, hl] using hacc
          · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_pushR001 R
            refine scp_same_CL (by decide) (huL_A0 [(.R01, 0), (.R0, 2)] [(.R0, 1)] tail rfl rfl) huR
              (by simp only [stackRecordBitLen, recLenL_L01, recLenL_L0]; omega)
              (by simp only [stackRecordBitLen, recLenL_L0]; omega)
              (by rw [bitLen_pushR001]; omega)
          · simp only [eval323, encR_pushR001, encCounterHalf, evalRecL_L01, evalRecL_L0, list_pow_one]
            exact step_C_010 (([0, 0] : List (Fin 2)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      | d0' + 3 =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          let tl : List (TokR × ℕ) := decTok .R0 d0' tail
          have hvtl : validL tl = true := by
            cases d0' with
            | zero => exact validL_tail (validL_tail hvL)
            | succ _ => exact validL_dec_L0 (validL_dec_L0 (validL_dec_L0 (validL_dec_L0 (validL_tail hvL))))
          refine ⟨?_, 9, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨hvtl, validR_pushR0001 hvR⟩, ?_⟩
            have hlt := lKey_lt_32 tl
            have hl : lKey ((.R01, 0) :: (.R0, d0' + 3) :: tail) =
                keyPush0 (keyPush1 (keyPush0 (keyPush0 (keyPush0 (keyPush0 (lKey tl)))))) := by
              rw [lKey_cons_L01 0]; dsimp only [decTok]; rw [lKey_cons_L0 (d0' + 3)]; dsimp only [decTok]; rw [lKey_cons_L0 (d0' + 2)]; dsimp only [decTok]; rw [lKey_cons_L0 (d0' + 1)]; dsimp only [decTok]; rw [lKey_cons_L0 d0']
            refine dfaAcc_transfer_m (R₁ := R)
              (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, hlt⟩⟩⟩⟩⟩⟩⟩)
              (rootADir_lt ⟨_, hlt⟩) [] [0, 0, 0, 1] (le_C_L01_L0_ge3 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
            · simp [encCounterHalf_eq_encListR]
            · rw [encR_pushR0001, encCounterHalf_eq_encListR]
            · simpa [rootDFA, hl] using hacc
          · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_pushR0001 R
            cases d0' with
            | zero =>
                refine scp_flip_CA (by decide) (huL_A0 [(.R01, 0), (.R0, 3)] [] tail rfl rfl) huR
                  (by simp only [stackRecordBitLen, recLenL_L01, recLenL_L0]; omega)
                  (by simp only [stackRecordBitLen]; omega) (fun _ => by rw [bitLen_pushR0001]; omega) (fun hf => by cases hf) ?_
                simp only [eval323, encCounterHalf, evalRecL_L01, evalRecL_L0, list_pow_one]
                exact dir_C_010000 (encCounterHalf specR tail) (encCounterHalf specL R)
            | succ d0'' =>
                have huL := hu_caseB (spec := specR) [(.R01, 0)] [] .R0 (d0'' + 4) d0'' tail rfl rfl (by decide)
                refine scp_flip_CA (by decide) huL huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega)
                  (fun _ => by rw [bitLen_pushR0001]; omega) ?_ ?_
                · intro _; simp only [decTok, bitLen_pushR0001, stackRecordBitLen, recLenL_L01, recLenL_L0]; omega
                · simp only [eval323, encCounterHalf, evalRecL_L01, evalRecL_L0, list_pow_one]
                  rw [show ([0] : List (Fin 2)) ^ (d0'' + 1 + 3 + 1) = [0, 0, 0, 0] ++ ([0] : List (Fin 2)) ^ (d0'' + 1) by
                    have hk : ([0] : List (Fin 2)) ^ 4 = [0, 0, 0, 0] := rfl
                    have := list_pow_add ([0] : List (Fin 2)) 4 (d0'' + 1)
                    rw [hk, show 4 + (d0'' + 1) = d0'' + 1 + 3 + 1 by omega] at this; exact this, append_assoc_lb]
                  exact dir_C_010000 ((([0] : List (Fin 2)) ^ (d0'' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
          · cases d0' with
            | zero =>
                simp only [eval323, decTok, encR_pushR0001, encCounterHalf, evalRecL_L01, evalRecL_L0, list_pow_one]
                exact step_C_010000 (encCounterHalf specR tail) (encCounterHalf specL R)
            | succ d0'' =>
                simp only [eval323, decTok, encR_pushR0001, encCounterHalf, evalRecL_L01, evalRecL_L0, list_pow_one]
                rw [show ([0] : List (Fin 2)) ^ (d0'' + 1 + 3 + 1) = [0, 0, 0, 0] ++ ([0] : List (Fin 2)) ^ (d0'' + 1) by
                  have hk : ([0] : List (Fin 2)) ^ 4 = [0, 0, 0, 0] := rfl
                  have := list_pow_add ([0] : List (Fin 2)) 4 (d0'' + 1)
                  rw [hk, show 4 + (d0'' + 1) = d0'' + 1 + 3 + 1 by omega] at this; exact this, append_assoc_lb]
                exact step_C_010000 ((([0] : List (Fin 2)) ^ (d0'' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
  | (.R0, d + 2) :: rest =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .R0 d rest
      have hvtl : validL tl = true := by
        cases d with
        | zero => exact validL_tail hvL
        | succ _ => exact validL_dec_L0 (validL_dec_L0 (validL_dec_L0 hvL))
      have hl0 : lKey ((.R0, d + 2) :: rest) = keyPush0 (keyPush0 (keyPush0 (lKey tl))) := by
        rw [lKey_cons_L0 (d + 2)]; dsimp only [decTok]; rw [lKey_cons_L0 (d + 1)]; dsimp only [decTok]; rw [lKey_cons_L0 d]
      have hlt := lKey_lt_32 tl
      have hRne : R ≠ [] := R_ne_nil_of_zero_L
        (by rw [hl0]; exact rootCDir_zero_rejects ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, hlt⟩⟩⟩) hacc
      refine ⟨?_, 6, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨hvtl, validR_pushR0 hvR⟩, ?_⟩
        refine dfaAcc_transfer_m (R₁ := R)
          (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, hlt⟩⟩⟩⟩)
          (rootADir_lt ⟨_, hlt⟩) [] [0] (le_C_000 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushR0, encCounterHalf_eq_encListR] <;> rfl
        · simpa [rootDFA, hl0] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR0 R
        cases d with
        | zero =>
            refine scp_flip_CA (by decide) (huL_A0 [(.R0, 2)] [] rest rfl rfl) huR
              (by simp only [stackRecordBitLen, recLenL_L0]; omega)
              (by simp only [stackRecordBitLen]; omega) (fun _ => by rw [bitLen_pushR0_ne hRne]; omega) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L0]
            exact dir_C_000 (encCounterHalf specR rest) (encCounterHalf specL R)
        | succ d' =>
            have huL := hu_caseB (spec := specR) [] [] .R0 (d' + 3) d' rest rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega)
              (fun _ => by rw [bitLen_pushR0_ne hRne]; omega) ?_ ?_
            · intro _; simp only [decTok, bitLen_pushR0_ne hRne, stackRecordBitLen, recLenL_L0]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L0]
              rw [show ([0] : List (Fin 2)) ^ (d' + 1 + 2 + 1) = [0, 0, 0] ++ ([0] : List (Fin 2)) ^ (d' + 1) by
                have hk : ([0] : List (Fin 2)) ^ 3 = [0, 0, 0] := rfl
                have := list_pow_add ([0] : List (Fin 2)) 3 (d' + 1)
                rw [hk, show 3 + (d' + 1) = d' + 1 + 2 + 1 by omega] at this; exact this, append_assoc_lb]
              exact dir_C_000 ((([0] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR rest) (encCounterHalf specL R)
      · cases d with
        | zero =>
            simp only [eval323, decTok, encR_pushR0, encCounterHalf, evalRecL_L0]
            exact step_C_000 (encCounterHalf specR rest) (encCounterHalf specL R)
        | succ d' =>
            simp only [eval323, decTok, encR_pushR0, encCounterHalf, evalRecL_L0]
            rw [show ([0] : List (Fin 2)) ^ (d' + 1 + 2 + 1) = [0, 0, 0] ++ ([0] : List (Fin 2)) ^ (d' + 1) by
              have hk : ([0] : List (Fin 2)) ^ 3 = [0, 0, 0] := rfl
              have := list_pow_add ([0] : List (Fin 2)) 3 (d' + 1)
              rw [hk, show 3 + (d' + 1) = d' + 1 + 2 + 1 by omega] at this; exact this, append_assoc_lb]
            exact step_C_000 ((([0] : List (Fin 2)) ^ (d' + 1)) +> encCounterHalf specR rest) (encCounterHalf specL R)
  | (.R0, 1) :: [] => simp [validL] at hvL
  | (.R0, 1) :: (.R0, _) :: _ => simp [validL] at hvL
  | (.R0, 1) :: (.R1, _) :: _ => simp [validL] at hvL
  | (.R0, 1) :: (.R01, d01) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .R01 d01 tail
      have hvtl : validL tl = true := by
        cases d01 with
        | zero => exact validL_tail (validL_tail hvL)
        | succ _ => exact validL_dec_L01 (validL_tail hvL)
      have hlt := lKey_lt_32 tl
      have hlt1 := keyPush1_lt ⟨_, hlt⟩
      have hl : lKey ((.R0, 1) :: (.R01, d01) :: tail) =
          keyPush0 (keyPush0 (keyPush0 (keyPush1 (lKey tl)))) := by
        rw [lKey_cons_L0 1]; dsimp only [decTok]; rw [lKey_cons_L0 0]; dsimp only [decTok]; rw [lKey_cons_L01 d01]
      have hRne : R ≠ [] := R_ne_nil_of_zero_L
        (by rw [hl]; exact rootCDir_zero_rejects ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, hlt1⟩⟩⟩) hacc
      refine ⟨?_, 6, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL1n 0 hvtl, validR_pushR0 hvR⟩, ?_⟩
        rw [rootDFA, lKey_pushL1n_0]
        refine dfaAcc_transfer_m (R₁ := R)
          (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, hlt1⟩⟩⟩⟩)
          (rootADir_lt ⟨_, hlt1⟩) [] [0] (le_C_000 ⟨_, hlt1⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushR0, encCounterHalf_eq_encListR] <;> rfl
        · simpa [rootDFA, hl] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR0 R
        cases d01 with
        | zero =>
            have huL := hu_prepend [(.R0, 1), (.R01, 0)] [] (hu_pushL1n 0 tail)
            have huL' : CounterHalfUpdate specR ((.R0, 1) :: (.R01, 0) :: tail) (pushL1n 0 tail) 4 1 false := by
              simpa [stackRecordBitLen, recLenL_L0, recLenL_L01] using huL
            refine scp_flip_CA (by decide) huL' huR (by omega) (by omega)
              (fun _ => by rw [bitLen_pushR0_ne hRne]; omega) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
            exact dir_C_000 ((1 : Fin 2) >> encCounterHalf specR tail) (encCounterHalf specL R)
        | succ d01' =>
            have hpush : pushL1n 0 ((.R01, d01') :: tail) = (.R1, 0) :: (.R01, d01') :: tail := rfl
            dsimp only [decTok]; rw [hpush]
            have huL := hu_caseB (spec := specR) [(.R0, 1)] [(.R1, 0)] .R01 (d01' + 1) d01' tail rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega)
              (fun _ => by rw [bitLen_pushR0_ne hRne]; omega) ?_ ?_
            · intro _; simp only [decTok, bitLen_pushR0_ne hRne, stackRecordBitLen, recLenL_L0, recLenL_L01, recLenL_L1]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L0, evalRecL_L01]
              rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d01' + 1), append_assoc_lb]
              exact dir_C_000 ((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ (d01' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      · cases d01 with
        | zero =>
            simp only [eval323, decTok, encL_pushL1n, encR_pushR0, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
            exact step_C_000 ((1 : Fin 2) >> encCounterHalf specR tail) (encCounterHalf specL R)
        | succ d01' =>
            simp only [eval323, decTok, encL_pushL1n, encR_pushR0, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
            rw [list_pow_succ_left ([0, 1] : List (Fin 2)) (d01' + 1), append_assoc_lb]
            exact step_C_000 ((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ (d01' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
  | (.R0, 1) :: (.RV, dv) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .RV dv tail
      have hvtl : validL tl = true := by
        cases dv with
        | zero => exact validL_tail (validL_tail hvL)
        | succ _ => exact validL_dec_LV (validL_tail hvL)
      have hlt := lKey_lt_32 tl
      have hkey1 : keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1 (lKey tl)))))) < 32 :=
        keyPush1_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩⟩⟩
      have hl : lKey ((.R0, 1) :: (.RV, dv) :: tail) =
          keyPush0 (keyPush0 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1 (lKey tl))))))))) := by
        rw [lKey_cons_L0 1]; dsimp only [decTok]; rw [lKey_cons_L0 0]; dsimp only [decTok]; rw [lKey_cons_LV dv]
      have hRne : R ≠ [] := R_ne_nil_of_zero_L
        (by rw [hl]; exact rootCDir_zero_rejects ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, hkey1⟩⟩⟩) hacc
      refine ⟨?_, 6, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL_101111 hvtl, validR_pushR0 hvR⟩, ?_⟩
        rw [rootDFA, lKey_pushL_101111]
        refine dfaAcc_transfer_m (R₁ := R)
          (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, hkey1⟩⟩⟩⟩)
          (rootADir_lt ⟨_, hkey1⟩) [] [0] (le_C_000 ⟨_, hkey1⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushR0, encCounterHalf_eq_encListR] <;> rfl
        · simpa [rootDFA, hl] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR0 R
        cases dv with
        | zero =>
            have huL := hu_prepend [(.R0, 1), (.RV, 0)] [] (hu_pushL_101111 tail)
            have huL' : CounterHalfUpdate specR ((.R0, 1) :: (.RV, 0) :: tail) (pushL_101111 tail) 9 6 false := by
              simpa [stackRecordBitLen, recLenL_L0, recLenL_LV] using huL
            refine scp_flip_CA (by decide) huL' huR (by omega) (by omega)
              (fun _ => by rw [bitLen_pushR0_ne hRne]; omega) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L0, evalRecL_LV, list_pow_one]
            exact dir_C_000 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> encCounterHalf specR tail) (encCounterHalf specL R)
        | succ dv' =>
            have hpush : pushL_101111 ((.RV, dv') :: tail) = (.R1, 0) :: (.R01, 0) :: (.R1, 2) :: (.RV, dv') :: tail := rfl
            dsimp only [decTok]; rw [hpush]
            have huL := hu_caseB (spec := specR) [(.R0, 1)] [(.R1, 0), (.R01, 0), (.R1, 2)] .RV (dv' + 1) dv' tail rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega)
              (fun _ => by rw [bitLen_pushR0_ne hRne]; omega) ?_ ?_
            · intro _; simp only [decTok, bitLen_pushR0_ne hRne, stackRecordBitLen, recLenL_L0, recLenL_LV, recLenL_L1, recLenL_L01]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L0, evalRecL_LV]
              rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (dv' + 1), append_assoc_lb]
              exact dir_C_000 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (dv' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      · cases dv with
        | zero =>
            simp only [eval323, decTok, encL_pushL_101111, encR_pushR0, encCounterHalf, evalRecL_L0, evalRecL_LV, list_pow_one]
            exact step_C_000 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> encCounterHalf specR tail) (encCounterHalf specL R)
        | succ dv' =>
            simp only [eval323, decTok, encL_pushL_101111, encR_pushR0, encCounterHalf, evalRecL_L0, evalRecL_LV, list_pow_one]
            rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (dv' + 1), append_assoc_lb]
            exact step_C_000 (([1, 0, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (dv' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
  | (.R0, 0) :: [] => simp [validL] at hvL
  | (.R0, 0) :: (.R0, _) :: _ => simp [validL] at hvL
  | (.R0, 0) :: (.R1, _) :: _ => simp [validL] at hvL
  | (.R0, 0) :: (.RV, dv) :: tail =>
      simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
      let tl : List (TokR × ℕ) := decTok .RV dv tail
      have hvtl : validL tl = true := by
        cases dv with
        | zero => exact validL_tail (validL_tail hvL)
        | succ _ => exact validL_dec_LV (validL_tail hvL)
      have hlt := lKey_lt_32 tl
      have hl : lKey ((.R0, 0) :: (.RV, dv) :: tail) =
          keyPush0 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush1 (keyPush1 (keyPush1 (lKey tl)))))))) := by
        rw [lKey_cons_L0 0]; dsimp only [decTok]; rw [lKey_cons_LV dv]
      have hRne : R ≠ [] := R_ne_nil_of_zero_L
        (by rw [hl]; exact rootCDir_zero_rejects ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩⟩⟩⟩⟩) hacc
      refine ⟨?_, 10, ?_, ?_⟩
      · simp only [validState323, Bool.and_eq_true]
        refine ⟨⟨validL_pushL_011 hvtl, validR_pushR110 hvR⟩, ?_⟩
        rw [rootDFA, lKey_pushL_011]
        refine dfaAcc_transfer_m (R₁ := R)
          (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩⟩⟩⟩⟩⟩)
          (rootADir_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩)
          [] [1, 1, 0] (le_C_L0_LV ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
        · simp [encCounterHalf_eq_encListR]
        · rw [encR_pushR110, encCounterHalf_eq_encListR]
        · simpa [rootDFA, hl] using hacc
      · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR110 R
        cases dv with
        | zero =>
            have huL := hu_prepend [(.R0, 0), (.RV, 0)] [] (hu_pushL_011 tail)
            have huL' : CounterHalfUpdate specR ((.R0, 0) :: (.RV, 0) :: tail) (pushL_011 tail) 8 3 false := by
              simpa [stackRecordBitLen, recLenL_L0, recLenL_LV] using huL
            refine scp_flip_CA (by decide) huL' huR (by omega) (by omega)
              (fun _ => by rw [bitLen_pushR110_ne hRne]; omega) (fun hf => by cases hf) ?_
            simp only [eval323, encCounterHalf, evalRecL_L0, evalRecL_LV, list_pow_one]
            exact dir_C_0_LV (encCounterHalf specR tail) (encCounterHalf specL R)
        | succ dv' =>
            have hpush : pushL_011 ((.RV, dv') :: tail) = (.R01, 0) :: (.R1, 0) :: (.RV, dv') :: tail := rfl
            dsimp only [decTok]; rw [hpush]
            have huL := hu_caseB (spec := specR) [(.R0, 0)] [(.R01, 0), (.R1, 0)] .RV (dv' + 1) dv' tail rfl rfl (by decide)
            refine scp_flip_CA (by decide) huL huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega)
              (fun _ => by rw [bitLen_pushR110_ne hRne]; omega) ?_ ?_
            · intro _; simp only [decTok, bitLen_pushR110_ne hRne, stackRecordBitLen, recLenL_L0, recLenL_LV, recLenL_L01, recLenL_L1]; omega
            · simp only [eval323, encCounterHalf, evalRecL_L0, evalRecL_LV, list_pow_one]
              rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (dv' + 1), append_assoc_lb]
              exact dir_C_0_LV ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (dv' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      · cases dv with
        | zero =>
            simp only [eval323, decTok, encL_pushL_011, encR_pushR110, encCounterHalf, evalRecL_L0, evalRecL_LV, list_pow_one]
            exact step_C_0_LV (encCounterHalf specR tail) (encCounterHalf specL R)
        | succ dv' =>
            simp only [eval323, decTok, encL_pushL_011, encR_pushR110, encCounterHalf, evalRecL_L0, evalRecL_LV, list_pow_one]
            rw [list_pow_succ_left ([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) (dv' + 1), append_assoc_lb]
            exact step_C_0_LV ((([0, 1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (dv' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
  | (.R0, 0) :: (.R01, d01) :: tail =>
      have hRne : R ≠ [] := R_ne_nil_of_zero_L
        (by rw [lKey_cons_L0 0]; dsimp only [decTok]; exact rootCDir_zero_rejects ⟨lKey ((.R01, d01) :: tail), lKey_lt_32 ((.R01, d01) :: tail)⟩) hacc
      match d01 with
      | 0 =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          refine ⟨?_, 5, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨validL_tail (validL_tail hvL), validR_pushR110 hvR⟩, ?_⟩
            have hlt := lKey_lt_32 tail
            have hl : lKey ((.R0, 0) :: (.R01, 0) :: tail) = keyPush0 (keyPush0 (keyPush1 (lKey tail))) := rfl
            refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩)
              (rootCDir_lt ⟨_, hlt⟩) [] [1, 1, 0] (le_C_001 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
            · simp [encCounterHalf_eq_encListR]
            · rw [encR_pushR110, encCounterHalf_eq_encListR]
            · simpa [rootDFA, hl] using hacc
          · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR110 R
            refine scp_same_CL (by decide) (huL_A0 [(.R0, 0), (.R01, 0)] [] tail rfl rfl) huR
              (by simp only [stackRecordBitLen, recLenL_L0, recLenL_L01]; omega)
              (by simp only [stackRecordBitLen]; omega)
              (by rw [bitLen_pushR110_ne hRne]; omega)
          · simp only [eval323, encR_pushR110, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
            exact step_C_001 (encCounterHalf specR tail) (encCounterHalf specL R)
      | 1 =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          refine ⟨?_, 5, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨validL_dec_L01 (validL_tail hvL), validR_pushR110 hvR⟩, ?_⟩
            have hlt := lKey_lt_32 ((.R01, 0) :: tail)
            have hl : lKey ((.R0, 0) :: (.R01, 1) :: tail) = keyPush0 (keyPush0 (keyPush1 (lKey ((.R01, 0) :: tail)))) := rfl
            refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩)
              (rootCDir_lt ⟨_, hlt⟩) [] [1, 1, 0] (le_C_001 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
            · simp [encCounterHalf_eq_encListR]
            · rw [encR_pushR110, encCounterHalf_eq_encListR]
            · simpa [rootDFA, hl] using hacc
          · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR110 R
            refine scp_same_CL (by decide) (huL_A0 [(.R0, 0), (.R01, 1)] [(.R01, 0)] tail rfl rfl) huR
              (by simp only [stackRecordBitLen, recLenL_L0, recLenL_L01]; omega)
              (by simp only [stackRecordBitLen, recLenL_L01]; omega)
              (by rw [bitLen_pushR110_ne hRne]; omega)
          · simp only [eval323, encR_pushR110, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
            exact step_C_001 (([0, 1] : List (Fin 2)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      | 2 =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          refine ⟨?_, 5, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨validL_dec_L01 (validL_tail hvL), validR_pushR110 hvR⟩, ?_⟩
            have hlt := lKey_lt_32 ((.R01, 1) :: tail)
            have hl : lKey ((.R0, 0) :: (.R01, 2) :: tail) = keyPush0 (keyPush0 (keyPush1 (lKey ((.R01, 1) :: tail)))) := by
              rw [lKey_cons_L0 0]; dsimp only [decTok]; rw [lKey_cons_L01 2] <;> rfl
            refine dfaAcc_transfer_m (R₁ := R) (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩)
              (rootCDir_lt ⟨_, hlt⟩) [] [1, 1, 0] (le_C_001 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
            · simp [encCounterHalf_eq_encListR]
            · rw [encR_pushR110, encCounterHalf_eq_encListR]
            · simpa [rootDFA, hl] using hacc
          · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR110 R
            refine scp_same_CL (by decide) (huL_A0 [(.R0, 0), (.R01, 2)] [(.R01, 1)] tail rfl rfl) huR
              (by simp only [stackRecordBitLen, recLenL_L0, recLenL_L01]; omega)
              (by simp only [stackRecordBitLen, recLenL_L01]; omega)
              (by rw [bitLen_pushR110_ne hRne]; omega)
          · simp only [eval323, encR_pushR110, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
            exact step_C_001 (([0, 1, 0, 1] : List (Fin 2)) +> encCounterHalf specR tail) (encCounterHalf specL R)
      | d01' + 3 =>
          simp only [stepMacro323, Option.some.injEq] at hstep; subst hstep
          let tl : List (TokR × ℕ) := decTok .R01 d01' tail
          have hvtl : validL tl = true := by
            cases d01' with
            | zero => exact validL_tail (validL_tail hvL)
            | succ _ => exact validL_dec_L01 (validL_dec_L01 (validL_dec_L01 (validL_dec_L01 (validL_tail hvL))))
          refine ⟨?_, 16, ?_, ?_⟩
          · simp only [validState323, Bool.and_eq_true]
            refine ⟨⟨validL_pushL1n 3 hvtl, validR_pushR110 hvR⟩, ?_⟩
            have hlt := lKey_lt_32 tl
            have hl : lKey ((.R0, 0) :: (.R01, d01' + 3) :: tail) =
                keyPush0 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (keyPush0 (keyPush1 (lKey tl))))))))) := by
              rw [lKey_cons_L0 0]; dsimp only [decTok]; rw [lKey_cons_L01 (d01' + 3)]; dsimp only [decTok]; rw [lKey_cons_L01 (d01' + 2)]; dsimp only [decTok]; rw [lKey_cons_L01 (d01' + 1)]; dsimp only [decTok]; rw [lKey_cons_L01 d01']
            rw [rootDFA, lKey_pushL1n_3]
            refine dfaAcc_transfer_m (R₁ := R)
              (rootCDir_lt ⟨_, keyPush0_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, keyPush0_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
              (rootADir_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, keyPush1_lt ⟨_, hlt⟩⟩⟩⟩⟩)
              [] [1, 1, 0] (le_C_L0_L01_ge3 ⟨_, hlt⟩) (encListR R) ?_ ?_ ?_
            · simp [encCounterHalf_eq_encListR]
            · rw [encR_pushR110, encCounterHalf_eq_encListR]
            · simpa [rootDFA, hl] using hacc
          · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, _⟩ := hu_pushR110 R
            cases d01' with
            | zero =>
                have huL := hu_prepend [(.R0, 0), (.R01, 3)] [] (hu_pushL1n 3 tail)
                have huL' : CounterHalfUpdate specR ((.R0, 0) :: (.R01, 3) :: tail) (pushL1n 3 tail) 9 4 false := by
                  simpa [stackRecordBitLen, recLenL_L0, recLenL_L01] using huL
                refine scp_flip_CA (by decide) huL' huR (by omega) (by omega)
                  (fun _ => by rw [bitLen_pushR110_ne hRne]; omega) (fun hf => by cases hf) ?_
                simp only [eval323, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
                exact dir_C_0_01010101 (encCounterHalf specR tail) (encCounterHalf specL R)
            | succ d01'' =>
                have hpush : pushL1n 3 ((.R01, d01'') :: tail) = (.R1, 3) :: (.R01, d01'') :: tail := rfl
                dsimp only [decTok]; rw [hpush]
                have huL := hu_caseB (spec := specR) [(.R0, 0)] [(.R1, 3)] .R01 (d01'' + 4) d01'' tail rfl rfl (by decide)
                refine scp_flip_CA (by decide) huL huR (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega) (by simp only [stackRecordBitLen, recLenL_LV, recLenL_L01, recLenL_L1, recLenL_L0, recLenR_RW, recLenR_R1, recLenR_R0]; simp only [specR, specL, List.length_cons, List.length_nil]; try omega)
                  (fun _ => by rw [bitLen_pushR110_ne hRne]; omega) ?_ ?_
                · intro _; simp only [decTok, bitLen_pushR110_ne hRne, stackRecordBitLen, recLenL_L0, recLenL_L01, recLenL_L1]; omega
                · simp only [eval323, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
                  rw [show ([0, 1] : List (Fin 2)) ^ (d01'' + 1 + 3 + 1) = [0, 1, 0, 1, 0, 1, 0, 1] ++ ([0, 1] : List (Fin 2)) ^ (d01'' + 1) by
                    have hk : ([0, 1] : List (Fin 2)) ^ 4 = [0, 1, 0, 1, 0, 1, 0, 1] := rfl
                    have := list_pow_add ([0, 1] : List (Fin 2)) 4 (d01'' + 1)
                    rw [hk, show 4 + (d01'' + 1) = d01'' + 1 + 3 + 1 by omega] at this; exact this, append_assoc_lb]
                  exact dir_C_0_01010101 ((([0, 1] : List (Fin 2)) ^ (d01'' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)
          · cases d01' with
            | zero =>
                simp only [eval323, decTok, encL_pushL1n, encR_pushR110, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
                exact step_C_0_01010101 (encCounterHalf specR tail) (encCounterHalf specL R)
            | succ d01'' =>
                simp only [eval323, decTok, encL_pushL1n, encR_pushR110, encCounterHalf, evalRecL_L0, evalRecL_L01, list_pow_one]
                rw [show ([0, 1] : List (Fin 2)) ^ (d01'' + 1 + 3 + 1) = [0, 1, 0, 1, 0, 1, 0, 1] ++ ([0, 1] : List (Fin 2)) ^ (d01'' + 1) by
                  have hk : ([0, 1] : List (Fin 2)) ^ 4 = [0, 1, 0, 1, 0, 1, 0, 1] := rfl
                  have := list_pow_add ([0, 1] : List (Fin 2)) 4 (d01'' + 1)
                  rw [hk, show 4 + (d01'' + 1) = d01'' + 1 + 3 + 1 by omega] at this; exact this, append_assoc_lb]
                exact step_C_0_01010101 ((([0, 1] : List (Fin 2)) ^ (d01'' + 1)) +> encCounterHalf specR tail) (encCounterHalf specL R)

private theorem glc_step_sound_323 (s s' : GLCState ListCounterMode TokR TokL)
    (hv : validState323 s = true) (hstep : stepMacro323 s = some s') :
    validState323 s' = true ∧
    ∃ k_step,
      StrictCounterProgress tm323 specR specL eval323
        modeIsRight323 modePfxL323 modePfxR323 s s' k_step ∧
      multiStep tm323 (eval323 s) k_step = some (eval323 s') := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mBL => exact step_sound_mAR L R s' hv hstep
  | mAR => exact step_sound_mCL L R s' hv hstep

private theorem glc_halt_sound_323 (s : GLCState ListCounterMode TokR TokL)
    (hv : validState323 s = true) (hnone : stepMacro323 s = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep tm323 (eval323 s) k_halt = some cfg_h ∧
      (step tm323 cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  simp only [validState323, Bool.and_eq_true] at hv
  cases m with
  | mAR =>
      match L with
      | [] | (.RV, _) :: _ | (.R1, 0) :: [] | (.R1, 0) :: (.R0, _) :: _ | (.R1, 0) :: (.R01, _) :: _
      | (.R1, 0) :: (.RV, _) :: _ | (.R1, 0) :: (.R1, _) :: _ | (.R1, _ + 1) :: _
      | (.R01, _ + 2) :: _ | (.R01, 1) :: _ | (.R01, 0) :: [] | (.R01, 0) :: (.R1, _) :: _
      | (.R01, 0) :: (.RV, _) :: _ | (.R01, 0) :: (.R0, 0) :: _ | (.R01, 0) :: (.R0, 1) :: _
      | (.R01, 0) :: (.R0, 2) :: _ | (.R01, 0) :: (.R0, _ + 3) :: _ | (.R01, 0) :: (.R01, _) :: _
      | (.R0, _ + 2) :: _ | (.R0, 1) :: (.R01, _) :: _ | (.R0, 1) :: (.RV, _) :: _
      | (.R0, 0) :: (.RV, _) :: _ | (.R0, 0) :: (.R01, 0) :: _ | (.R0, 0) :: (.R01, 1) :: _
      | (.R0, 0) :: (.R01, 2) :: _ | (.R0, 0) :: (.R01, _ + 3) :: _ =>
          simp [stepMacro323] at hnone
      | (.R0, 1) :: [] | (.R0, 1) :: (.R0, _) :: _ | (.R0, 1) :: (.R1, _) :: _
      | (.R0, 0) :: [] | (.R0, 0) :: (.R0, _) :: _ | (.R0, 0) :: (.R1, _) :: _ =>
          simp [validL] at hv
  | mBL =>
      match R with
      | [] | (.LW, _) :: _ | (.L1, _ + 1) :: _
      | (.L0, 0) :: (.L1, 0) :: _ | (.L0, 0) :: (.LW, _) :: _
      | (.L0, 1) :: (.L1, _) :: _ | (.L0, 1) :: (.LW, _) :: _ | (.L0, _ + 2) :: _ =>
          simp [stepMacro323] at hnone
      | (.L0, 0) :: (.L1, _ + 1) :: _ =>
          cases L with
          | nil => simp [stepMacro323] at hnone
          | cons f _ => rcases f with ⟨tf, _⟩; cases tf <;> simp [stepMacro323] at hnone
      | (.L0, 0) :: [] | (.L0, 0) :: (.L0, _) :: _ | (.L0, 1) :: [] | (.L0, 1) :: (.L0, _) :: _ =>
          simp [validR] at hv
      | (.L1, 0) :: rest =>
          have hvR := hv.1.2
          have hhead0 : ∃ rtail : ListBlank (Fin 2), encCounterHalf specL rest = (0 : Fin 2) >> rtail := by
            cases rest with
            | nil => exact ⟨default, zero_cons_default_lb.symm⟩
            | cons g gs =>
                rcases g with ⟨tg, dg⟩
                cases tg with
                | L1 => simp [validR] at hvR
                | LW =>
                    exact ⟨([0, 1, 1, 1, 1, 1] : List (Fin 2)) +> (([0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ dg) +> encCounterHalf specL gs,
                      by simp only [encCounterHalf, evalRecR_RW, list_pow_succ_left, append_assoc_lb]; rfl⟩
                | L0 =>
                    exact ⟨(([0] : List (Fin 2)) ^ dg) +> encCounterHalf specL gs,
                      by simp only [encCounterHalf, evalRecR_R0, list_pow_succ_left, append_assoc_lb]; rfl⟩
          obtain ⟨rtail, hrt⟩ := hhead0
          obtain ⟨cfg_h, hms, hhalt⟩ := step_A_10_halt (encCounterHalf specR L) rtail
          refine ⟨3, cfg_h, by decide, ?_, hhalt⟩
          simp only [eval323, encCounterHalf, evalRecR_R1, list_pow_one, hrt]
          exact hms


-- ============================================================================
-- Section 7B: Native this machine System (`validState`, `stepMacro`, `sys`) & Exact Mirror Bridge
-- ============================================================================

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.R && validR s.L && dfaAcc (runRDFA (rootDFA s.mode s.R) s.L)

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  (stepMacro323 ⟨s.mode, s.R, s.L⟩).map (fun s' => ⟨s'.mode, s'.R, s'.L⟩)

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mBL, [(.L1, 1), (.L0, 0), (.L1, 1)], [(.R1, 0)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def modeIsRight : ListCounterMode → Bool
  | .mBL => false
  | .mAR => true

def modePfxL : ListCounterMode → List (Fin 2)
  | _ => []

def modePfxR : ListCounterMode → List (Fin 2)
  | .mBL => [1, 1]
  | .mAR => []

def evalListCounterCfg : GLCState ListCounterMode TokL TokR → Cfg (Fin 2) (Fin 6)
  | ⟨.mBL, L, R⟩ => encCounterHalf specL L <{{1}} (([1, 1] : List (Fin 2)) +> encCounterHalf specR R)
  | ⟨.mAR, L, R⟩ => encCounterHalf specL L {{0}}> encCounterHalf specR R

private def perm323 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 3
  | 4 => 4
  | 5 => 5

private theorem perm323_inj : ∀ q₁ q₂ : Fin 6, perm323 q₁ = perm323 q₂ → q₁ = q₂ := by
  decide

private def mirrorDir : Dir → Dir
  | .left => .right
  | .right => .left

private def mirrorTape (T : Tape (Fin 2)) : Tape (Fin 2) :=
  ⟨T.head, T.right, T.left⟩

private def mirrorCfg : Cfg (Fin 2) (Fin 6) → Cfg (Fin 2) (Fin 6)
  | ⟨q, T⟩ => ⟨q.map perm323, mirrorTape T⟩

private theorem mirrorCfg_inj {c₁ c₂ : Cfg (Fin 2) (Fin 6)}
    (h : mirrorCfg c₁ = mirrorCfg c₂) : c₁ = c₂ := by
  rcases c₁ with ⟨q₁, ⟨h₁, l₁, r₁⟩⟩
  rcases c₂ with ⟨q₂, ⟨h₂, l₂, r₂⟩⟩
  simp only [mirrorCfg, mirrorTape, Cfg.mk.injEq, Tape.mk.injEq] at h
  rcases h with ⟨hq, hh, hr, hl⟩
  subst hh; subst hl; subst hr
  congr 1
  cases q₁ with
  | none => cases q₂ <;> simp at hq ⊢
  | some a =>
      cases q₂ with
      | none => simp at hq
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at hq
          exact congrArg some (perm323_inj a b hq)

private theorem evalListCounterCfg_eq_mirror (m : ListCounterMode)
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalListCounterCfg ⟨m, L, R⟩ = mirrorCfg (eval323 ⟨m, R, L⟩) := by
  cases m <;> rfl

/-- Exact transition-table isomorphism linking `target_tm` and `tm323`. -/
private theorem table_iso_tm323 :
    ∀ (q : Fin 6) (b : Fin 2),
      target_tm (perm323 q) b =
        (tm323 q b).map (fun ⟨q', a⟩ =>
          (q'.map perm323, match a with | Stmt.write w d => Stmt.write w (mirrorDir d)))
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl
  | 2, 0 => rfl
  | 2, 1 => rfl
  | 3, 0 => rfl
  | 3, 1 => rfl
  | 4, 0 => rfl
  | 4, 1 => rfl
  | 5, 0 => rfl
  | 5, 1 => rfl

private theorem mirror_step (c : Cfg (Fin 2) (Fin 6)) :
    step target_tm (mirrorCfg c) = (step tm323 c).map mirrorCfg := by
  rcases c with ⟨q, ⟨hd, l, r⟩⟩
  cases q with
  | none => rfl
  | some q =>
      simp only [mirrorCfg, mirrorTape, Option.map_some, step]
      rw [table_iso_tm323 q hd]
      cases htr : tm323 q hd with
      | none => rfl
      | some p =>
          rcases p with ⟨q', a⟩
          cases a with
          | write w d => cases d <;> rfl

private theorem ms_succ_target (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_add_target {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ := by
  induction n generalizing c₃ with
  | zero =>
      simp only [multiStep, Function.iterate_zero_apply, Option.some.injEq] at h2
      subst h2; exact h1
  | succ n ih =>
      rw [ms_succ_target] at h2
      cases hm : multiStep target_tm c₂ n with
      | none => rw [hm] at h2; simp at h2
      | some cm =>
          rw [hm] at h2
          rw [show m + (n + 1) = (m + n) + 1 by omega, ms_succ_target, ih hm]
          exact h2

private theorem mirror_multiStep :
    ∀ (k : ℕ) (c c' : Cfg (Fin 2) (Fin 6)),
      multiStep tm323 c k = some c' →
      multiStep target_tm (mirrorCfg c) k = some (mirrorCfg c')
  | 0, c, c', h => by
      simp only [multiStep, Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; rfl
  | k + 1, c, c', h => by
      rw [ms_succ] at h
      cases hprev : multiStep tm323 c k with
      | none => simp [hprev] at h
      | some c_mid =>
          simp only [hprev, Option.bind_some] at h
          rw [ms_succ_target, mirror_multiStep k c c_mid hprev, Option.bind_some, mirror_step, h]
          rfl

private theorem mirror_GLCFinalStepDir {c : Cfg (Fin 2) (Fin 6)} {k : ℕ} {d : Dir}
    (h : GLCFinalStepDir tm323 c k d) :
    GLCFinalStepDir target_tm (mirrorCfg c) k (mirrorDir d) := by
  rcases h with ⟨c_prev, hms, hdir⟩
  refine ⟨mirrorCfg c_prev, mirror_multiStep (k - 1) c c_prev hms, ?_⟩
  rcases c_prev with ⟨q, ⟨hd, l, r⟩⟩
  cases q with
  | none => simp [glcStepMoveDir] at hdir
  | some q =>
      simp only [mirrorCfg, mirrorTape, Option.map_some, glcStepMoveDir] at hdir ⊢
      rw [table_iso_tm323 q hd]
      cases htr : tm323 q hd with
      | none => simp [htr] at hdir
      | some p =>
          rcases p with ⟨q', a⟩
          cases a with
          | write w d' =>
              simp only [htr, Option.map_some, Option.some.injEq] at hdir
              subst hdir; rfl

private theorem mirror_step_isNone {c : Cfg (Fin 2) (Fin 6)}
    (h : (step tm323 c).isNone = true) :
    (step target_tm (mirrorCfg c)).isNone = true := by
  rw [mirror_step]
  cases hs : step tm323 c with
  | none => rfl
  | some _ => simp [hs] at h

private theorem mirror_scp {m m' : ListCounterMode}
    {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)} {k : ℕ}
    (h : StrictCounterProgress tm323 specR specL eval323
           modeIsRight323 modePfxL323 modePfxR323 ⟨m, R, L⟩ ⟨m', R', L'⟩ k) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR ⟨m, L, R⟩ ⟨m', L', R'⟩ k := by
  rcases h with ⟨⟨hk, rdR, wrR, rdL, wrL, peelR, peelL, hR, hL, hrd, hwr, hns, hsame, hpeelR, hpeelL⟩, hdirRL, hdirLR⟩
  have hmr : ∀ x : ListCounterMode, modeIsRight x = !(modeIsRight323 x) := by intro x; cases x <;> rfl
  have hpL : ∀ x : ListCounterMode, modePfxL x = modePfxR323 x := by intro x; cases x <;> rfl
  have hpR : ∀ x : ListCounterMode, modePfxR x = modePfxL323 x := by intro x; cases x <;> rfl
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, peelL, peelR, hL, hR, by omega, by omega, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [hpL m, hpL m'] at h1; rw [hpR m, hpR m'] at h2
    exact hns ⟨h2, h1⟩
  · intro heq
    have heq' : modeIsRight323 m = modeIsRight323 m' := by
      cases m <;> cases m' <;> simp [modeIsRight, modeIsRight323] at heq ⊢
    have hs := hsame heq'
    cases m <;> cases m'
    · simpa [modeIsRight, modeIsRight323, modePfxL, modePfxR, modePfxL323, modePfxR323] using hs
    · simp [modeIsRight] at heq
    · simp [modeIsRight] at heq
    · simpa [modeIsRight, modeIsRight323, modePfxL, modePfxR, modePfxL323, modePfxR323] using hs
  · intro hp
    rcases hpeelL hp with hlt | ⟨h1, h2, htot⟩
    · left; simpa [hpL m, hpL m'] using hlt
    · right
      have hm1 : modeIsRight m = false := by rw [hmr m, h1]; rfl
      have hm2 : modeIsRight m' = true := by rw [hmr m', h2]; rfl
      refine ⟨hm1, hm2, ?_⟩
      dsimp only at htot ⊢
      rw [hpL m, hpR m, hpL m', hpR m']; omega
  · intro hp
    rcases hpeelR hp with hlt | ⟨h1, h2, htot⟩
    · left; simpa [hpR m, hpR m'] using hlt
    · right
      have hm1 : modeIsRight m = true := by rw [hmr m, h1]; rfl
      have hm2 : modeIsRight m' = false := by rw [hmr m', h2]; rfl
      refine ⟨hm1, hm2, ?_⟩
      dsimp only at htot ⊢
      rw [hpL m, hpR m, hpL m', hpR m']; omega
  · intro hm1 hm2
    have h1 : modeIsRight323 m = false := by cases m <;> simp [modeIsRight, modeIsRight323] at hm1 ⊢
    have h2 : modeIsRight323 m' = true := by cases m' <;> simp [modeIsRight, modeIsRight323] at hm2 ⊢
    rw [evalListCounterCfg_eq_mirror]
    exact mirror_GLCFinalStepDir (hdirLR h1 h2)
  · intro hm1 hm2
    have h1 : modeIsRight323 m = true := by cases m <;> simp [modeIsRight, modeIsRight323] at hm1 ⊢
    have h2 : modeIsRight323 m' = false := by cases m' <;> simp [modeIsRight, modeIsRight323] at hm2 ⊢
    rw [evalListCounterCfg_eq_mirror]
    exact mirror_GLCFinalStepDir (hdirRL h1 h2)

theorem evalListCounterCfg_inj (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (hv₁ : sys.validState s₁ = true) (hv₂ : sys.validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩; rcases s₂ with ⟨m₂, L₂, R₂⟩
  rw [evalListCounterCfg_eq_mirror, evalListCounterCfg_eq_mirror] at heq
  have h323 := eval323_inj ⟨m₁, R₁, L₁⟩ ⟨m₂, R₂, L₂⟩ hv₁ hv₂ (mirrorCfg_inj heq)
  rcases h323 with ⟨hm, hR, hL⟩
  rfl

theorem left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily
      (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specL s.L) := by
  intro s hs pos
  obtain ⟨w, hw, hforb⟩ := right_truly_nowhere_dense_323 ⟨s.mode, s.R, s.L⟩ hs pos
  refine ⟨w, hw, fun s' hs' hsub => ?_⟩
  exact hforb ⟨s'.mode, s'.R, s'.L⟩ hs' hsub

theorem guarded_list_counter_step_sound (s s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hstep : sys.stepMacro s = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
        modeIsRight modePfxL modePfxR s s' k_step ∧
      multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  rcases s with ⟨m, L, R⟩; rcases s' with ⟨m', L', R'⟩
  simp only [sys, stepMacro, Option.map_eq_some_iff] at hstep
  rcases hstep with ⟨⟨m2, R2, L2⟩, hstep323, heq⟩
  cases heq
  obtain ⟨hv', k_step, hscp, hms⟩ := glc_step_sound_323 ⟨m, R, L⟩ ⟨m2, R2, L2⟩ hv hstep323
  refine ⟨hv', k_step, mirror_scp hscp, ?_⟩
  rw [evalListCounterCfg_eq_mirror, evalListCounterCfg_eq_mirror]
  exact mirror_multiStep k_step _ _ hms

theorem guarded_list_counter_halt_sound (s : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState s = true) (hnone : sys.stepMacro s = none) :
    ∃ k_halt cfg_h,
      k_halt ≤ 64 ∧
      multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  rcases s with ⟨m, L, R⟩
  simp only [sys, stepMacro, Option.map_eq_none_iff] at hnone
  obtain ⟨k_halt, cfg_h, hk, hms, hhalt⟩ := glc_halt_sound_323 ⟨m, R, L⟩ hv hnone
  refine ⟨k_halt, mirrorCfg cfg_h, hk, ?_, mirror_step_isNone hhalt⟩
  rw [evalListCounterCfg_eq_mirror]
  exact mirror_multiStep k_halt _ _ hms

-- ============================================================================
-- Section 8: Blank-Tape Entry (39 steps), `modes_visited`, Orbit Checkpoints, Depth & `∀ n` Sweep
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨39, by decide, ?_⟩
  have hd : (default : ListBlank (Fin 2)).head = 0 := rfl
  have ht : (default : ListBlank (Fin 2)).tail = default := rfl
  let c10 : Cfg (Fin 2) (Fin 6) :=
    ⟨some 2, ⟨1, default, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default⟩⟩
  let c20 : Cfg (Fin 2) (Fin 6) :=
    ⟨some 4, ⟨1, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default,
      (1 : Fin 2) >> default⟩⟩
  let c30 : Cfg (Fin 2) (Fin 6) :=
    ⟨some 3, ⟨0, (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default,
      (0 : Fin 2) >> (1 : Fin 2) >> default⟩⟩
  have h10 : multiStep target_tm (init []) 10 = some c10 := by
    have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ⟨some 0, ⟨0, default, default⟩⟩ := rfl
    rw [h_init]
    simp only [ms_succ_target]
    simp only [c10, multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      hd, ht, zero_cons_default_lb]
  have h20 : multiStep target_tm c10 10 = some c20 := by
    simp only [ms_succ_target]
    simp only [c10, c20, multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      hd, ht, zero_cons_default_lb]
  have h30 : multiStep target_tm c20 10 = some c30 := by
    simp only [ms_succ_target]
    simp only [c20, c30, multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      hd, ht, zero_cons_default_lb]
  have h39 : multiStep target_tm c30 9 = some (evalListCounterCfg sys.start) := by
    have h11 : ([1] : List (Fin 2)) ^ (1 + 1) = [1, 1] := rfl
    have h01 : ([0] : List (Fin 2)) ^ (0 + 1) = [0] := rfl
    have h10' : ([1] : List (Fin 2)) ^ (0 + 1) = [1] := rfl
    simp only [ms_succ_target]
    simp only [c30, sys, startState, evalListCounterCfg, encCounterHalf, evalRecR_R1, evalRecR_R0,
      evalRecL_L1, h11, h01, h10',
      multiStep, Function.iterate_zero_apply, Option.bind_some, Option.map_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons,
      ListBlank.append, hd, ht, zero_cons_default_lb]
  exact ms_add_target (ms_add_target (ms_add_target h10 h20) h30) h39

private theorem audit_modes_visited :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧
      s_m.mode = m := by
  intro m
  cases m with
  | mBL => exact ⟨0, startState, by decide, rfl, rfl⟩
  | mAR => exact ⟨3, ⟨.mAR, [(.L1, 1)], [(.R1, 0), (.R01, 0), (.R1, 1)]⟩, by decide, by decide +kernel, rfl⟩

private def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (2 ≤ s.L.length) && s.L.any (fun r => 12 ≤ recordBitLen specL r)

private def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (3 ≤ s.L.length + s.R.length) &&
    (s.L.any (fun r => decide (2 ≤ r.2 ∧ 12 ≤ r.2 * specL.stride r.1 * (specL.body r.1).length)) ||
     s.R.any (fun r => decide (2 ≤ r.2 ∧ 12 ≤ r.2 * specR.stride r.1 * (specR.body r.1).length)))

private def is_sw_146 (s : GLCState ListCounterMode TokL TokR) : Bool :=
  match s.mode, s.L with
  | .mBL, (.LW, d) :: _ => decide (1 ≤ d)
  | _, _ => false

private theorem orbit_nd_check :
    (match iterGuardedMacro stepMacro 150 startState with
     | some s => pred_nd s
     | none => false) = true := by
  decide +kernel

private theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro stepMacro 150 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_nd, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hrb⟩⟩
      exact ⟨150, s, by decide, hiter, hlen, r, hmem, hrb⟩

private theorem orbit_grow_check :
    (match iterGuardedMacro stepMacro 153 startState with
     | some s => pred_grow s
     | none => false) = true := by
  decide +kernel

private theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) := by
  have h := orbit_grow_check
  cases hiter : iterGuardedMacro stepMacro 153 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_grow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true] at h
      rcases h with ⟨hlen, hL | hR⟩
      · exact ⟨153, s, by decide, hiter, hlen, Or.inl hL⟩
      · exact ⟨153, s, by decide, hiter, hlen, Or.inr hR⟩

private theorem orbit_sw_check :
    (match iterGuardedMacro stepMacro 146 startState with
     | some s => is_sw_146 s
     | none => false) = true := by
  decide +kernel

private theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  have h := orbit_sw_check
  cases hiter : iterGuardedMacro stepMacro 146 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      rcases s with ⟨m, L, R⟩
      cases m <;> simp [is_sw_146] at h
      cases L with
      | nil => simp at h
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t <;> simp at h
          let s' : GLCState ListCounterMode TokL TokR := ⟨.mBL, Ls, pushLV d R⟩
          have hs : sys.stepMacro ⟨.mBL, (.LW, d) :: Ls, R⟩ = some s' := rfl
          refine ⟨146, ⟨.mBL, (.LW, d) :: Ls, R⟩, s', 13 * (d + 1), by decide, hiter, hs, by omega, ?_, ?_⟩
          · rw [evalListCounterCfg_eq_mirror, evalListCounterCfg_eq_mirror]
            refine mirror_multiStep (13 * (d + 1)) _ _ ?_
            simp only [eval323, s', encL_pushLV, encCounterHalf, evalRecR_RW]
            exact step_A_RW d (encCounterHalf specR R) (encCounterHalf specL Ls)
          · refine Or.inl ⟨⟨(.LW, d), Ls, rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
            simp only [sys, topRecordBitLen, recLenR_RW]
            omega

private def repPair : ℕ → List (TokR × ℕ)
  | 0 => []
  | n + 1 => (.R01, 0) :: (.R1, 0) :: repPair n

private theorem validL_repPair : ∀ n : ℕ, validL (repPair n) = true
  | 0 => rfl
  | n + 1 => by
      have ih := validL_repPair n
      cases n with
      | zero => rfl
      | succ n' => simpa [repPair, validL] using ih

private theorem len_repPair : ∀ n : ℕ, (repPair n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [repPair, len_repPair n]; omega

private def s_depth (D : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [], (.R1, 4) :: repPair D⟩

private theorem unbounded_valid_depth :
    ∀ D : ℕ, ∃ s : GLCState ListCounterMode TokL TokR,
      sys.validState s = true ∧ D ≤ s.L.length + s.R.length := fun D => by
  refine ⟨s_depth D, ?_, by simp [s_depth, len_repPair]; omega⟩
  have hvl : validL ((.R1, 4) :: repPair D) = true := by
    cases D with
    | zero => rfl
    | succ D' => simpa [repPair, validL] using validL_repPair (D' + 1)
  have hlk : lKey ((.R1, 4) :: repPair D) = 13 := rfl
  simp only [sys, validState, s_depth, hvl, validR, rootDFA, hlk, runRDFA]
  decide

private def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mBL, [(.LW, n)], []⟩

private theorem parametric_sweep_family :
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (sf n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (sf n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧
              n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨
           (ConsumesTopCounter sys.specR (sf n).R s'.R ∧
              n + 1 ≤ topRecordBitLen sys.specR (sf n).R)) := by
  refine ⟨s_fam, fun n => ?_⟩
  have hval : sys.validState (s_fam n) = true := by
    cases n <;> rfl
  refine ⟨hval, ⟨.mBL, [], [(.RV, n)]⟩, 13 * (n + 1), rfl, by omega, ?_, ?_⟩
  · rw [evalListCounterCfg_eq_mirror, evalListCounterCfg_eq_mirror]
    refine mirror_multiStep (13 * (n + 1)) _ _ ?_
    simp only [eval323, s_fam, encCounterHalf, evalRecR_RW, evalRecL_LV]
    exact step_A_RW n default default
  · refine Or.inl ⟨⟨(.LW, n), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenR_RW]
    omega

-- ============================================================================
-- Section 9: Remaining Audit Obligations
-- ============================================================================

private theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mBL, .mAR], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.LW, .L1, .L0], [.RV, .R01, .R1, .R0],
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> simp,
    fun t => by cases t <;> simp⟩

private theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

private theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

private theorem audit_oriented_modes :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mBL =>
      exact ⟨by decide, by decide, 1, fun _ _ => rfl⟩
  | mAR =>
      exact ⟨by decide, by decide, 0, fun _ _ => rfl⟩

private theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨mergedR_of_validR _ hv.1.2, mergedL_of_validL _ hv.1.1,
    anchoredR_of_validR _ hv.1.2, anchoredL_of_validL _ hv.1.1⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨2, fun s _ => ?_⟩
  rcases s with ⟨m, L, R⟩
  cases m <;> simp [evalListCounterCfg]

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_guarded_list_counter_reduction : HasGuardedListCounterReduction target_tm :=
  ⟨ListCounterMode, TokL, TokR, inferInstance, inferInstance, inferInstance,
    sys, evalListCounterCfg, modeIsRight, modePfxL, modePfxR,
    audit_modes, audit_toks, audit_specL, audit_specR,
    audit_oriented_modes, audit_canonical, evalListCounterCfg_inj,
    Or.inl ⟨left_truly_nowhere_dense, orbit_nd_witness⟩,
    audit_state_eliminated,
    guarded_list_counter_step_sound,
    guarded_list_counter_halt_sound,
    by decide, by decide,
    init_reaches_guarded_list_counter_system,
    audit_modes_visited,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD.PriorGuarded
