/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

-- ============================================================================
-- Section 1: Purely Symbolic Guarded List-Counter System (`sys`)
-- ============================================================================

/-- Four nullary head modes of Holdout this machine (`608:`, `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD`).
    Eliminates 2 raw TM states: `C` (`2`) and `F` (`5`).
    - `mAR`: `q = 0` (`A`), facing right, `modePfxL = [1]`, `modePfxR = []`
    - `mBL`: `q = 1` (`B`), facing left, `modePfxL = []`, `modePfxR = []`
    - `mDL`: `q = 3` (`D`), facing left, `modePfxL = []`, `modePfxR = []`
    - `mER`: `q = 4` (`E`), facing right, `modePfxL = []`, `modePfxR = []` -/
inductive ListCounterMode
  | mAR
  | mBL
  | mDL
  | mER
  deriving DecidableEq, Repr

/-- Left stack record tags (ALL `stride = 1, offset = 1, delim = [], sfx = []`, non-commuting pairs):
    - `L001`: `[0, 0, 1] ^ (d + 1)`
    - `L0`:   `[0] ^ (d + 1)`
    - `L1`:   `[1] ^ (d + 1)` -/
inductive TokL
  | L001
  | L0
  | L1
  deriving DecidableEq, Repr

/-- Right stack record tags (ALL `stride = 1, offset = 1, delim = [], sfx = []`, non-commuting pairs):
    - `R001`: `[0, 0, 1] ^ (d + 1)`
    - `R0`:   `[0] ^ (d + 1)`
    - `R1`:   `[1] ^ (d + 1)` -/
inductive TokR
  | R001
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L001 => [0, 0, 1]
    | .L0 => [0]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R001 => [0, 0, 1]
    | .R0 => [0]
    | .R1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def modeIsRight : ListCounterMode → Bool
  | .mAR => true
  | .mBL => false
  | .mDL => false
  | .mER => true

def modePfxL : ListCounterMode → List (Fin 2)
  | .mAR => [1]
  | _ => []

def modePfxR : ListCounterMode → List (Fin 2) := fun _ => []

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L001, _)] => true
  | [(.L1, _)] => true
  | [(.L0, _)] => false
  | (.L001, _) :: (.L001, _) :: _ => false
  | (.L001, _) :: (t₂, d₂) :: rest => validL ((t₂, d₂) :: rest)
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L1, _) :: (t₂, d₂) :: rest => validL ((t₂, d₂) :: rest)
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L0, d₁) :: (.L1, d₂) :: rest => decide (d₁ = 0) && validL ((.L1, d₂) :: rest)
  | (.L0, _) :: (.L001, d₂) :: rest => validL ((.L001, d₂) :: rest)

def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R001, _)] => true
  | [(.R1, _)] => true
  | [(.R0, _)] => false
  | (.R001, _) :: (.R001, _) :: _ => false
  | (.R001, _) :: (t₂, d₂) :: rest => validR ((t₂, d₂) :: rest)
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R1, _) :: (t₂, d₂) :: rest => validR ((t₂, d₂) :: rest)
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R0, d₁) :: (.R1, d₂) :: rest => decide (d₁ = 0) && validR ((.R1, d₂) :: rest)
  | (.R0, _) :: (.R001, d₂) :: rest => validR ((.R001, d₂) :: rest)

/-- Right half-tape summary transition (`4` states, `rKeyTrans 0 0 = 0`). -/
def rKeyTrans : Fin 4 → Fin 2 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 3
  | ⟨3, _⟩, ⟨1, _⟩ => 2

/-- Left half-tape `13`-state DFA transition (`dfaTrans 0 0 = 0`, dead absorbing state `10`). -/
def dfaTrans : Fin 13 → Fin 2 → Fin 13
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 3
  | ⟨2, _⟩, ⟨0, _⟩ => 4
  | ⟨2, _⟩, ⟨1, _⟩ => 5
  | ⟨3, _⟩, ⟨0, _⟩ => 6
  | ⟨3, _⟩, ⟨1, _⟩ => 7
  | ⟨4, _⟩, ⟨0, _⟩ => 4
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨5, _⟩, ⟨0, _⟩ => 8
  | ⟨5, _⟩, ⟨1, _⟩ => 9
  | ⟨6, _⟩, ⟨0, _⟩ => 10
  | ⟨6, _⟩, ⟨1, _⟩ => 11
  | ⟨7, _⟩, ⟨0, _⟩ => 6
  | ⟨7, _⟩, ⟨1, _⟩ => 12
  | ⟨8, _⟩, ⟨0, _⟩ => 4
  | ⟨8, _⟩, ⟨1, _⟩ => 9
  | ⟨9, _⟩, ⟨0, _⟩ => 10
  | ⟨9, _⟩, ⟨1, _⟩ => 10
  | ⟨10, _⟩, ⟨0, _⟩ => 10
  | ⟨10, _⟩, ⟨1, _⟩ => 10
  | ⟨11, _⟩, ⟨0, _⟩ => 8
  | ⟨11, _⟩, ⟨1, _⟩ => 9
  | ⟨12, _⟩, ⟨0, _⟩ => 6
  | ⟨12, _⟩, ⟨1, _⟩ => 7

/-- Idempotent DFA transition for a single `[0, 0, 1]` block (pushed `1`, then `0`, then `0`). -/
def dfaPush001 (s : Fin 13) : Fin 13 :=
  dfaTrans (dfaTrans (dfaTrans s 1) 0) 0

/-- Closed-form `O(1)`-per-record summary of right stack `R` matching `rKeyTrans` fold. -/
def rKeyR : List (TokR × ℕ) → Fin 4
  | [] => 0
  | (.R001, _) :: _ => 3
  | (.R0, _) :: rest => rKeyTrans (rKeyR rest) 0
  | (.R1, 0) :: rest => rKeyTrans (rKeyR rest) 1
  | (.R1, _ + 1) :: _ => 2

/-- Closed-form `O(1)`-per-record DFA state of left stack `L` matching `dfaTrans` fold. -/
def dfaFoldL : List (TokL × ℕ) → Fin 13
  | [] => 0
  | (.L001, _) :: rest => dfaPush001 (dfaFoldL rest)
  | (.L0, 0) :: rest => dfaTrans (dfaFoldL rest) 0
  | (.L0, _ + 1) :: rest => dfaTrans (dfaTrans (dfaFoldL rest) 0) 0
  | (.L1, 0) :: rest => dfaTrans (dfaFoldL rest) 1
  | (.L1, 1) :: rest => dfaTrans (dfaTrans (dfaFoldL rest) 1) 1
  | (.L1, d' + 2) :: rest =>
      let s3 := dfaTrans (dfaTrans (dfaTrans (dfaFoldL rest) 1) 1) 1
      if d' % 2 == 0 then s3 else dfaTrans s3 1

/-- Acceptance bitmask table indexed by `(faceR, q, rKey)` (all bit `10` = dead state cleared!). -/
def dfaMask : Bool → Fin 6 → Fin 4 → ℕ
  | false, ⟨0, _⟩, ⟨0, _⟩ => 4511
  | false, ⟨0, _⟩, ⟨3, _⟩ => 4511
  | false, ⟨1, _⟩, ⟨1, _⟩ => 2082
  | false, ⟨1, _⟩, ⟨2, _⟩ => 6655
  | false, ⟨2, _⟩, ⟨1, _⟩ => 682
  | false, ⟨2, _⟩, ⟨2, _⟩ => 7103
  | false, ⟨3, _⟩, ⟨0, _⟩ => 4319
  | false, ⟨3, _⟩, ⟨3, _⟩ => 4319
  | false, ⟨5, _⟩, ⟨0, _⟩ => 6331
  | false, ⟨5, _⟩, ⟨3, _⟩ => 6331
  | true, ⟨0, _⟩, ⟨0, _⟩ => 4105
  | true, ⟨0, _⟩, ⟨1, _⟩ => 6186
  | true, ⟨0, _⟩, ⟨2, _⟩ => 6314
  | true, ⟨0, _⟩, ⟨3, _⟩ => 4104
  | true, ⟨1, _⟩, ⟨0, _⟩ => 682
  | true, ⟨1, _⟩, ⟨1, _⟩ => 130
  | true, ⟨1, _⟩, ⟨2, _⟩ => 130
  | true, ⟨1, _⟩, ⟨3, _⟩ => 682
  | true, ⟨2, _⟩, _ => 2082
  | true, ⟨3, _⟩, ⟨2, _⟩ => 277
  | true, ⟨3, _⟩, _ => 260
  | true, ⟨4, _⟩, ⟨0, _⟩ => 85
  | true, ⟨4, _⟩, ⟨1, _⟩ => 17
  | true, ⟨4, _⟩, ⟨2, _⟩ => 17
  | true, ⟨4, _⟩, ⟨3, _⟩ => 85
  | _, _, _ => 0

/-- Bitwise acceptance check for `(mode, rKey, lState)` (`Nat.testBit`, no bit-shift notation). -/
def dfaAccMode : ListCounterMode → Fin 4 → Fin 13 → Bool
  | .mAR, r, l => (dfaMask true 0 r).testBit (dfaTrans l 1).val
  | .mBL, r, l => (dfaMask false 1 r).testBit l.val
  | .mDL, r, l => (dfaMask false 3 r).testBit l.val
  | .mER, r, l => (dfaMask true 4 r).testBit l.val

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R && dfaAccMode s.mode (rKeyR s.R) (dfaFoldL s.L)
def decTokL (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def decTokR (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def push1L (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | xs => (.L1, k) :: xs

def push1R (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | xs => (.R1, k) :: xs

def push001L (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L001, d) :: rest => (.L001, d + k + 1) :: rest
  | xs => (.L001, k) :: xs

def push001R (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R001, d) :: rest => (.R001, d + k + 1) :: rest
  | xs => (.R001, k) :: xs

/-- Prepends a single `0` onto a canonical left stack `L` in `O(1)`. -/
def push0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L1, d) :: rest => (.L0, 0) :: (.L1, d) :: rest
  | (.L001, d) :: rest => (.L0, 0) :: (.L001, d) :: rest
  | (.L0, d) :: (.L001, d₂) :: rest => (.L0, d + 1) :: (.L001, d₂) :: rest
  | (.L0, 0) :: (.L1, 0) :: rest => push001L 0 rest
  | (.L0, 0) :: (.L1, d₂ + 1) :: rest => (.L001, 0) :: (.L1, d₂) :: rest
  | xs => xs

/-- Prepends two `0`s (`[0, 0]`) onto a canonical right stack `R` in `O(1)`. -/
def push00R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: (.R001, d₂) :: rest => (.R0, d + 2) :: (.R001, d₂) :: rest
  | (.R0, 0) :: (.R1, 0) :: rest => (.R0, 0) :: push001R 0 rest
  | (.R0, 0) :: (.R1, d₂ + 1) :: rest => (.R0, 0) :: (.R001, 0) :: (.R1, d₂) :: rest
  | (.R001, d) :: rest => (.R0, 1) :: (.R001, d) :: rest
  | (.R1, 0) :: rest => push001R 0 rest
  | (.R1, d + 1) :: rest => (.R001, 0) :: (.R1, d) :: rest
  | xs => xs

/-- Prepends three `0`s (`[0, 0, 0]`) onto a canonical right stack `R` in `O(1)`. -/
def push000R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: (.R001, d₂) :: rest => (.R0, d + 3) :: (.R001, d₂) :: rest
  | (.R0, 0) :: (.R1, 0) :: rest => (.R0, 1) :: push001R 0 rest
  | (.R0, 0) :: (.R1, d₂ + 1) :: rest => (.R0, 1) :: (.R001, 0) :: (.R1, d₂) :: rest
  | (.R001, d) :: rest => (.R0, 2) :: (.R001, d) :: rest
  | (.R1, 0) :: rest => (.R0, 0) :: push001R 0 rest
  | (.R1, d + 1) :: rest => (.R0, 0) :: (.R001, 0) :: (.R1, d) :: rest
  | xs => xs

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mAR =>
      match s.R with
      | [] => some ⟨.mBL, push1L 0 s.L, [(.R1, 1)]⟩
      | (.R1, d) :: Rt => some ⟨.mDL, s.L, push00R (decTokR .R1 d Rt)⟩
      | (.R001, d) :: Rt => some ⟨.mBL, push1L 0 s.L, push1R 2 (decTokR .R001 d Rt)⟩
      | (.R0, d' + 1) :: Rt => some ⟨.mBL, push1L 0 s.L, push1R 1 (decTokR .R0 d' Rt)⟩
      | (.R0, 0) :: (.R001, d₂) :: Rt₂ =>
          some ⟨.mBL, push1L 0 s.L, (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩
      | (.R0, 0) :: (.R1, 0) :: Rt₂ => some ⟨.mAR, push1L 1 s.L, Rt₂⟩
      | (.R0, 0) :: (.R1, d₂' + 1) :: Rt₂ =>
          some ⟨.mDL, push1L 1 s.L, push00R (decTokR .R1 d₂' Rt₂)⟩
      | _ => none
  | .mBL =>
      match s.L with
      | [] => some ⟨.mER, [], s.R⟩
      | (.L1, d) :: Lt => some ⟨.mAR, decTokL .L1 d Lt, s.R⟩
      | (.L001, d) :: Lt => some ⟨.mER, (.L001, d) :: Lt, s.R⟩
      | (.L0, d' + 1) :: Lt => some ⟨.mER, (.L0, d' + 1) :: Lt, s.R⟩
      | (.L0, 0) :: (.L001, d₂) :: Lt₂ => some ⟨.mER, (.L0, 0) :: (.L001, d₂) :: Lt₂, s.R⟩
      | (.L0, 0) :: (.L1, 0) :: Lt₂ => some ⟨.mBL, Lt₂, push1R 1 s.R⟩
      | (.L0, 0) :: (.L1, d₂' + 1) :: Lt₂ =>
          some ⟨.mAR, decTokL .L1 d₂' Lt₂, push1R 1 s.R⟩
      | _ => none
  | .mDL =>
      match s.L with
      | [] => some ⟨.mBL, [], push1R 1 s.R⟩
      | (.L001, d) :: Lt => some ⟨.mDL, Lt, push001R d s.R⟩
      | (.L1, d) :: Lt => some ⟨.mER, push0L (decTokL .L1 d Lt), s.R⟩
      | (.L0, 1) :: Lt => some ⟨.mBL, Lt, push1R 1 s.R⟩
      | (.L0, d' + 2) :: Lt => some ⟨.mER, (.L0, d') :: Lt, push1R 1 s.R⟩
      | (.L0, 0) :: (.L001, 0) :: Lt₂ =>
          some ⟨.mBL, (.L0, 0) :: push1L 0 Lt₂, push1R 1 s.R⟩
      | (.L0, 0) :: (.L001, d₂' + 1) :: Lt₂ =>
          some ⟨.mER, (.L001, d₂') :: Lt₂, push1R 3 s.R⟩
      | (.L0, 0) :: (.L1, 0) :: _ => none
      | (.L0, 0) :: (.L1, 1) :: Lt₂ => some ⟨.mDL, Lt₂, push000R s.R⟩
      | (.L0, 0) :: (.L1, d₂' + 2) :: Lt₂ =>
          match s.R with
          | [] => some ⟨.mAR, push0L (decTokL .L1 d₂' Lt₂), [(.R1, 1)]⟩
          | r :: Rs => some ⟨.mER, push0L (decTokL .L1 d₂' Lt₂), push000R (r :: Rs)⟩
      | _ => none
  | .mER =>
      match s.R with
      | [] => some ⟨.mBL, push1L 0 s.L, [(.R1, 1)]⟩
      | (.R001, d) :: Rt => some ⟨.mER, push001L d s.L, Rt⟩
      | (.R1, 0) :: [] => some ⟨.mBL, s.L, [(.R1, 1)]⟩
      | (.R1, 0) :: (.R001, d₂) :: Rt₂ =>
          some ⟨.mBL, s.L, (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩
      | (.R1, 0) :: (.R0, d₂) :: Rt₂ =>
          some ⟨.mBL, s.L, push1R 1 (decTokR .R0 d₂ Rt₂)⟩
      | (.R1, 1) :: Rt => some ⟨.mAR, push1L 0 s.L, Rt⟩
      | (.R1, d' + 2) :: Rt => some ⟨.mDL, push1L 0 s.L, push00R (decTokR .R1 d' Rt)⟩
      | (.R0, 1) :: (.R001, d₂) :: Rt₂ =>
          some ⟨.mBL, push1L 0 s.L, (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩
      | (.R0, d' + 2) :: Rt =>
          some ⟨.mBL, push1L 0 s.L, push1R 1 (decTokR .R0 d' Rt)⟩
      | (.R0, 0) :: (.R1, d₂) :: Rt₂ =>
          some ⟨.mBL, push1L 0 s.L, push1R 0 (decTokR .R1 d₂ Rt₂)⟩
      | (.R0, 0) :: (.R001, d₂) :: Rt₂ =>
          some ⟨.mBL, push1L 0 s.L, push1R 2 (decTokR .R001 d₂ Rt₂)⟩
      | _ => none

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mBL, [], [(.R1, 1)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState
-- ============================================================================
-- Section 2: Mode Evaluation, `ListBlank` Power Lemmas, `validL`/`validR` & Push Combinators
-- ============================================================================

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => ((1 : Fin 2) >> encCounterHalf specL s.L) {{0}}> encCounterHalf specR s.R
  | .mBL => encCounterHalf specL s.L <{{1}} encCounterHalf specR s.R
  | .mDL => encCounterHalf specL s.L <{{3}} encCounterHalf specR s.R
  | .mER => encCounterHalf specL s.L {{4}}> encCounterHalf specR s.R

private theorem default_head_lb : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail_lb : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = (default : ListBlank (Fin 2)) := by
  apply ListBlank.ext
  intro i
  cases i <;> rfl

private theorem cons_inj_lb {a b : Fin 2} {x y : ListBlank (Fin 2)}
    (h : a >> x = b >> y) : a = b ∧ x = y :=
  ⟨by simpa [ListBlank.head_cons] using congrArg ListBlank.head h,
   by simpa [ListBlank.tail_cons] using congrArg ListBlank.tail h⟩

private theorem listblank_cons_head_tail (t : ListBlank (Fin 2)) : t.head >> t.tail = t := by
  apply ListBlank.ext
  intro i
  cases i with
  | zero => simp [ListBlank.nth_zero, ListBlank.head_cons]
  | succ i => simp [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem list_pow_zero (w : List (Fin 2)) : w ^ 0 = [] := rfl
private theorem list_pow_succ (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl
private theorem list_pow_one (w : List (Fin 2)) : w ^ 1 = w := by
  change w ++ [] = w; simp

private theorem list_pow_add (w : List (Fin 2)) (m n : ℕ) : w ^ (m + n) = w ^ m ++ w ^ n := by
  induction m with
  | zero => change w ^ (0 + n) = [] ++ w ^ n; simp
  | succ m ih => rw [Nat.succ_add, list_pow_succ, list_pow_succ, ih, List.append_assoc]

private theorem append_nil_lb (t : ListBlank (Fin 2)) : ([] : List (Fin 2)) +> t = t := rfl
private theorem append_cons_lb (a : Fin 2) (l : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a :: l) +> t = a >> (l +> t) := rfl
private theorem append_assoc_lb (l₁ l₂ : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (l₁ ++ l₂) +> t = l₁ +> (l₂ +> t) := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => simp only [List.cons_append, append_cons_lb, ih]

private theorem pow1_zero_lb (t : ListBlank (Fin 2)) : (([1] : List (Fin 2)) ^ 0) +> t = t := rfl
private theorem pow1_one_lb (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ 1) +> t = (1 : Fin 2) >> t := by
  rw [list_pow_one]; rfl
private theorem pow1_succ_lb (n : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (n + 1)) +> t = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> t) := by
  rw [list_pow_succ, append_assoc_lb]; rfl

private theorem pow0_zero_lb (t : ListBlank (Fin 2)) : (([0] : List (Fin 2)) ^ 0) +> t = t := rfl
private theorem pow0_one_lb (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ 1) +> t = (0 : Fin 2) >> t := by
  rw [list_pow_one]; rfl
private theorem pow0_succ_lb (n : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (n + 1)) +> t = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> t) := by
  rw [list_pow_succ, append_assoc_lb]; rfl

private theorem pow001_zero_lb (t : ListBlank (Fin 2)) :
    (([0, 0, 1] : List (Fin 2)) ^ 0) +> t = t := rfl
private theorem pow001_one_lb (t : ListBlank (Fin 2)) :
    (([0, 0, 1] : List (Fin 2)) ^ 1) +> t = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t := by
  rw [list_pow_one]; rfl
private theorem pow001_succ_lb (n : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 0, 1] : List (Fin 2)) ^ (n + 1)) +> t =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ n) +> t) := by
  rw [list_pow_succ, append_assoc_lb]; rfl

private theorem encL_nil : encCounterHalf specL [] = (default : ListBlank (Fin 2)) := rfl
private theorem encR_nil : encCounterHalf specR [] = (default : ListBlank (Fin 2)) := rfl

private theorem encL_L001 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L001, d) :: rest) =
      (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encL_L0 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: rest) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encL_L1 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: rest) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL rest := by
  simp [encCounterHalf, evalCounterRecord, specL]

private theorem encR_R001 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R001, d) :: rest) =
      (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encR_R0 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d) :: rest) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encR_R1 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: rest) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR rest := by
  simp [encCounterHalf, evalCounterRecord, specR]

private theorem encL_L0_zero (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, 0) :: rest) = (0 : Fin 2) >> encCounterHalf specL rest := by
  rw [encL_L0, Nat.zero_add, pow0_one_lb]

private theorem encL_L1_zero (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, 0) :: rest) = (1 : Fin 2) >> encCounterHalf specL rest := by
  rw [encL_L1, Nat.zero_add, pow1_one_lb]

private theorem encL_L001_zero (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L001, 0) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL rest := by
  rw [encL_L001, Nat.zero_add, pow001_one_lb]

private theorem encR_R0_zero (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, 0) :: rest) = (0 : Fin 2) >> encCounterHalf specR rest := by
  rw [encR_R0, Nat.zero_add, pow0_one_lb]

private theorem encR_R1_zero (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, 0) :: rest) = (1 : Fin 2) >> encCounterHalf specR rest := by
  rw [encR_R1, Nat.zero_add, pow1_one_lb]

private theorem encR_R001_zero (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R001, 0) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR rest := by
  rw [encR_R001, Nat.zero_add, pow001_one_lb]

private theorem validL_tail {r : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validL (r :: rest) = true) : validL rest = true := by
  rcases r with ⟨t, d⟩
  cases rest with
  | nil => rfl
  | cons r₂ rr =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t <;> cases t₂ <;> simp [validL] at h ⊢
      · exact h
      · exact h
      · exact h
      · exact h.2
      · exact h
      · exact h

private theorem validR_tail {r : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : validR (r :: rest) = true) : validR rest = true := by
  rcases r with ⟨t, d⟩
  cases rest with
  | nil => rfl
  | cons r₂ rr =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t <;> cases t₂ <;> simp [validR] at h ⊢
      · exact h
      · exact h
      · exact h
      · exact h.2
      · exact h
      · exact h

private theorem validL_decTokL {t : TokL} {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t, d) :: rest) = true) : validL (decTokL t d rest) = true := by
  cases d with
  | zero => exact validL_tail h
  | succ d' =>
      cases rest with
      | nil => cases t <;> simpa [decTokL, validL] using h
      | cons r₂ rr =>
          rcases r₂ with ⟨t₂, d₂⟩
          cases t <;> cases t₂ <;> simp [decTokL, validL] at h ⊢ <;> omega

private theorem validR_decTokR {t : TokR} {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t, d) :: rest) = true) : validR (decTokR t d rest) = true := by
  cases d with
  | zero => exact validR_tail h
  | succ d' =>
      cases rest with
      | nil => cases t <;> simpa [decTokR, validR] using h
      | cons r₂ rr =>
          rcases r₂ with ⟨t₂, d₂⟩
          cases t <;> cases t₂ <;> simp [decTokR, validR] at h ⊢ <;> omega
private theorem encL_decTokL_L1 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: rest) =
      (1 : Fin 2) >> encCounterHalf specL (decTokL .L1 d rest) := by
  cases d with
  | zero => exact encL_L1_zero rest
  | succ d' => simp [decTokL, encL_L1, pow1_succ_lb]

private theorem encL_decTokL_L0 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: rest) =
      (0 : Fin 2) >> encCounterHalf specL (decTokL .L0 d rest) := by
  cases d with
  | zero => exact encL_L0_zero rest
  | succ d' => simp [decTokL, encL_L0, pow0_succ_lb]

private theorem encL_decTokL_L001 (d : ℕ) (rest : List (TokL × ℕ)) :
    encCounterHalf specL ((.L001, d) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (decTokL .L001 d rest) := by
  cases d with
  | zero => exact encL_L001_zero rest
  | succ d' => simp [decTokL, encL_L001, pow001_succ_lb]

private theorem encR_decTokR_R1 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: rest) =
      (1 : Fin 2) >> encCounterHalf specR (decTokR .R1 d rest) := by
  cases d with
  | zero => exact encR_R1_zero rest
  | succ d' => simp [decTokR, encR_R1, pow1_succ_lb]

private theorem encR_decTokR_R0 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d) :: rest) =
      (0 : Fin 2) >> encCounterHalf specR (decTokR .R0 d rest) := by
  cases d with
  | zero => exact encR_R0_zero rest
  | succ d' => simp [decTokR, encR_R0, pow0_succ_lb]

private theorem encR_decTokR_R001 (d : ℕ) (rest : List (TokR × ℕ)) :
    encCounterHalf specR ((.R001, d) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decTokR .R001 d rest) := by
  cases d with
  | zero => exact encR_R001_zero rest
  | succ d' => simp [decTokR, encR_R001, pow001_succ_lb]

private theorem push1L_head (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ d rest, push1L k L = (.L1, d) :: rest := by
  cases L with
  | nil => exact ⟨k, [], rfl⟩
  | cons r rs => rcases r with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩

private theorem push1R_head (k : ℕ) (R : List (TokR × ℕ)) :
    ∃ d rest, push1R k R = (.R1, d) :: rest := by
  cases R with
  | nil => exact ⟨k, [], rfl⟩
  | cons r rs => rcases r with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩

private theorem push001L_head (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ d rest, push001L k L = (.L001, d) :: rest := by
  cases L with
  | nil => exact ⟨k, [], rfl⟩
  | cons r rs => rcases r with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩

private theorem push001R_head (k : ℕ) (R : List (TokR × ℕ)) :
    ∃ d rest, push001R k R = (.R001, d) :: rest := by
  cases R with
  | nil => exact ⟨k, [], rfl⟩
  | cons r rs => rcases r with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩

private theorem validL_push1L (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (push1L k L) = true := by
  cases L with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          cases rs with
          | nil => rfl
          | cons r₂ rr => rcases r₂ with ⟨t₂, d₂⟩; cases t₂ <;> simpa [push1L, validL] using h
      | L001 => simpa [push1L, validL] using h
      | L0 => simpa [push1L, validL] using h

private theorem validR_push1R (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (push1R k R) = true := by
  cases R with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          cases rs with
          | nil => rfl
          | cons r₂ rr => rcases r₂ with ⟨t₂, d₂⟩; cases t₂ <;> simpa [push1R, validR] using h
      | R001 => simpa [push1R, validR] using h
      | R0 => simpa [push1R, validR] using h

private theorem validL_push001L (k : ℕ) {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (push001L k L) = true := by
  cases L with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L001 =>
          cases rs with
          | nil => rfl
          | cons r₂ rr => rcases r₂ with ⟨t₂, d₂⟩; cases t₂ <;> simpa [push001L, validL] using h
      | L1 => simpa [push001L, validL] using h
      | L0 => simpa [push001L, validL] using h

private theorem validR_push001R (k : ℕ) {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (push001R k R) = true := by
  cases R with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 =>
          cases rs with
          | nil => rfl
          | cons r₂ rr => rcases r₂ with ⟨t₂, d₂⟩; cases t₂ <;> simpa [push001R, validR] using h
      | R1 => simpa [push001R, validR] using h
      | R0 => simpa [push001R, validR] using h

private theorem encL_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (push1L k L) =
      (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [push1L, encL_L1, encL_nil]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          simp only [push1L, encL_L1]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | L001 | L0 => simp [push1L, encL_L1]

private theorem encR_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (push1R k R) =
      (([1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [push1R, encR_R1, encR_nil]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [push1R, encR_R1]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | R001 | R0 => simp [push1R, encR_R1]

private theorem encL_push001L (k : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (push001L k L) =
      (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL L := by
  cases L with
  | nil => simp [push001L, encL_L001, encL_nil]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L001 =>
          simp only [push001L, encL_L001]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | L1 | L0 => simp [push001L, encL_L001]

private theorem encR_push001R (k : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (push001R k R) =
      (([0, 0, 1] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR R := by
  cases R with
  | nil => simp [push001R, encR_R001, encR_nil]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 =>
          simp only [push001R, encR_R001]
          rw [show d + k + 1 + 1 = (k + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
      | R1 | R0 => simp [push001R, encR_R001]

private theorem validL_push0L {L : List (TokL × ℕ)} (h : validL L = true) :
    validL (push0L L) = true := by
  cases L with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => simpa [push0L, validL] using h
      | L001 => simpa [push0L, validL] using h
      | L0 =>
          cases rs with
          | nil => simp [validL] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | L0 => simp [validL] at h
              | L001 => simpa [push0L, validL] using h
              | L1 =>
                  simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, htail⟩
                  cases d₂ with
                  | zero => exact validL_push001L 0 (validL_tail htail)
                  | succ d₂' =>
                      have hrr : validL ((.L1, d₂') :: rr) = true :=
                        validL_decTokL (t := .L1) (d := d₂' + 1) htail
                      simpa [push0L, validL] using hrr

private theorem encL_push0L {L : List (TokL × ℕ)} (h : validL L = true) :
    encCounterHalf specL (push0L L) = (0 : Fin 2) >> encCounterHalf specL L := by
  cases L with
  | nil => simp [push0L, encL_nil, zero_cons_default_lb]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => simp [push0L, encL_L0_zero]
      | L001 => simp [push0L, encL_L0_zero]
      | L0 =>
          cases rs with
          | nil => simp [validL] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | L0 => simp [validL] at h
              | L001 => simp [push0L, encL_L0, pow0_succ_lb]
              | L1 =>
                  simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      simp [push0L, encL_push001L, pow001_one_lb, encL_L0_zero, encL_L1_zero]
                  | succ d₂' =>
                      simp [push0L, encL_L001_zero, encL_L0_zero, encL_L1, pow1_succ_lb]
private theorem validR_push00R {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (push00R R) = true := by
  cases R with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 => simpa [push00R, validR] using h
      | R1 =>
          cases d with
          | zero => exact validR_push001R 0 (validR_tail h)
          | succ d' =>
              have hdec : validR ((.R1, d') :: rs) = true :=
                validR_decTokR (t := .R1) (d := d' + 1) h
              simpa [push00R, validR] using hdec
      | R0 =>
          cases rs with
          | nil => simp [validR] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at h
              | R001 => simpa [push00R, validR] using h
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, htail⟩
                  cases d₂ with
                  | zero =>
                      have hrr := validR_tail htail
                      obtain ⟨dp, rp, hp⟩ := push001R_head 0 rr
                      have hvp : validR (push001R 0 rr) = true := validR_push001R 0 hrr
                      simp only [push00R, hp] at hvp ⊢
                      simpa [validR] using hvp
                  | succ d₂' =>
                      have hdec : validR ((.R1, d₂') :: rr) = true :=
                        validR_decTokR (t := .R1) (d := d₂' + 1) htail
                      simpa [push00R, validR] using hdec

private theorem encR_push00R {R : List (TokR × ℕ)} (h : validR R = true) :
    encCounterHalf specR (push00R R) =
      (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  cases R with
  | nil => simp [push00R, encR_nil, zero_cons_default_lb]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 =>
          simp only [push00R, encR_R0]
          rw [show (1 : ℕ) + 1 = 2 by rfl, pow0_succ_lb 1, pow0_one_lb]
      | R1 =>
          cases d with
          | zero => simp [push00R, encR_push001R, pow001_one_lb, encR_R1_zero]
          | succ d' => simp [push00R, encR_R001_zero, encR_R1, pow1_succ_lb]
      | R0 =>
          cases rs with
          | nil => simp [validR] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at h
              | R001 =>
                  simp only [push00R, encR_R0]
                  rw [show d + 2 + 1 = ((d + 1) + 1) + 1 by omega,
                    pow0_succ_lb, pow0_succ_lb]
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      simp [push00R, encR_R0_zero, encR_push001R, pow001_one_lb, encR_R1_zero]
                  | succ d₂' =>
                      simp [push00R, encR_R0_zero, encR_R001_zero, encR_R1, pow1_succ_lb]

private theorem validR_push000R {R : List (TokR × ℕ)} (h : validR R = true) :
    validR (push000R R) = true := by
  cases R with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 => simpa [push000R, validR] using h
      | R1 =>
          cases d with
          | zero =>
              have hrr := validR_tail h
              obtain ⟨dp, rp, hp⟩ := push001R_head 0 rs
              have hvp : validR (push001R 0 rs) = true := validR_push001R 0 hrr
              simp only [push000R, hp] at hvp ⊢
              simpa [validR] using hvp
          | succ d' =>
              have hdec : validR ((.R1, d') :: rs) = true :=
                validR_decTokR (t := .R1) (d := d' + 1) h
              simpa [push000R, validR] using hdec
      | R0 =>
          cases rs with
          | nil => simp [validR] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at h
              | R001 => simpa [push000R, validR] using h
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, htail⟩
                  cases d₂ with
                  | zero =>
                      have hrr := validR_tail htail
                      obtain ⟨dp, rp, hp⟩ := push001R_head 0 rr
                      have hvp : validR (push001R 0 rr) = true := validR_push001R 0 hrr
                      simp only [push000R, hp] at hvp ⊢
                      simpa [validR] using hvp
                  | succ d₂' =>
                      have hdec : validR ((.R1, d₂') :: rr) = true :=
                        validR_decTokR (t := .R1) (d := d₂' + 1) htail
                      simpa [push000R, validR] using hdec

private theorem encR_push000R {R : List (TokR × ℕ)} (h : validR R = true) :
    encCounterHalf specR (push000R R) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encCounterHalf specR R := by
  cases R with
  | nil => simp [push000R, encR_nil, zero_cons_default_lb]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 =>
          simp only [push000R, encR_R0]
          rw [show (2 : ℕ) + 1 = 3 by rfl, pow0_succ_lb 2, pow0_succ_lb 1, pow0_one_lb]
      | R1 =>
          cases d with
          | zero => simp [push000R, encR_R0_zero, encR_push001R, pow001_one_lb, encR_R1_zero]
          | succ d' => simp [push000R, encR_R0_zero, encR_R001_zero, encR_R1, pow1_succ_lb]
      | R0 =>
          cases rs with
          | nil => simp [validR] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at h
              | R001 =>
                  simp only [push000R, encR_R0]
                  rw [show d + 3 + 1 = (((d + 1) + 1) + 1) + 1 by omega,
                    pow0_succ_lb, pow0_succ_lb, pow0_succ_lb]
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      simp only [push000R, encR_R0_zero, encR_R0, encR_push001R, encR_R1_zero,
                        Nat.zero_add, pow001_one_lb]
                      rw [show (1 : ℕ) + 1 = 2 by rfl, pow0_succ_lb 1, pow0_one_lb, pow0_one_lb]
                  | succ d₂' =>
                      simp only [push000R, encR_R0_zero, encR_R0, encR_R001_zero, encR_R1, pow1_succ_lb]
                      rw [show (1 : ℕ) + 1 = 2 by rfl, pow0_succ_lb 1, pow0_one_lb, Nat.zero_add, pow0_one_lb]

private theorem validL_L0_push1L {L : List (TokL × ℕ)} (h : validL L = true) :
    validL ((.L0, 0) :: push1L 0 L) = true := by
  obtain ⟨d, r, hp⟩ := push1L_head 0 L
  have hv := validL_push1L 0 h
  rw [hp] at hv ⊢
  simpa [validL] using hv

private theorem validR_R1_R0_push1R {R : List (TokR × ℕ)} (h : validR R = true) :
    validR ((.R1, 1) :: (.R0, 0) :: push1R 0 R) = true := by
  obtain ⟨d, r, hp⟩ := push1R_head 0 R
  have hv := validR_push1R 0 h
  rw [hp] at hv ⊢
  simpa [validR] using hv

private theorem mergedL_of_validL : ∀ {L : List (TokL × ℕ)}, validL L = true → MergedCounterSide specL L
  | [], _ => trivial
  | [(t, d)], _ => by intro hs; cases t <;> simp [specL] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      have hne : t₁ ≠ t₂ := by
        intro heq; subst heq; cases t₁ <;> simp [validL] at h
      have htail : validL ((t₂, d₂) :: rest) = true := validL_tail h
      refine ⟨?_, ?_, ?_, ?_, mergedL_of_validL htail⟩
      · intro hs; cases t₁ <;> simp [specL] at hs
      · intro hs; cases t₁ <;> simp [specL] at hs
      · rintro ⟨_, _, _, _, _, hb⟩
        cases t₁ <;> cases t₂ <;> simp [specL] at hb hne
      · cases rest with
        | nil => trivial
        | cons r₃ rr =>
            rcases r₃ with ⟨t₃, _⟩
            rintro ⟨_, _, _, _, _, _, hcomm, _⟩
            cases t₁ <;> cases t₂ <;> simp [specL] at hcomm hne

private theorem mergedR_of_validR : ∀ {R : List (TokR × ℕ)}, validR R = true → MergedCounterSide specR R
  | [], _ => trivial
  | [(t, d)], _ => by intro hs; cases t <;> simp [specR] at hs
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      have hne : t₁ ≠ t₂ := by
        intro heq; subst heq; cases t₁ <;> simp [validR] at h
      have htail : validR ((t₂, d₂) :: rest) = true := validR_tail h
      refine ⟨?_, ?_, ?_, ?_, mergedR_of_validR htail⟩
      · intro hs; cases t₁ <;> simp [specR] at hs
      · intro hs; cases t₁ <;> simp [specR] at hs
      · rintro ⟨_, _, _, _, _, hb⟩
        cases t₁ <;> cases t₂ <;> simp [specR] at hb hne
      · cases rest with
        | nil => trivial
        | cons r₃ rr =>
            rcases r₃ with ⟨t₃, _⟩
            rintro ⟨_, _, _, _, _, _, hcomm, _⟩
            cases t₁ <;> cases t₂ <;> simp [specR] at hcomm hne

private theorem anchoredL_of_validL :
    ∀ {L : List (TokL × ℕ)}, validL L = true → AnchoredCounterSide specL L
  | [], _ => trivial
  | [(.L0, _)], h => by simp [validL] at h
  | [(.L1, d)], _ => ⟨1, by simp [evalCounterRecord, specL, list_pow_succ], by decide⟩
  | [(.L001, d)], _ => ⟨1, by simp [evalCounterRecord, specL, list_pow_succ], by decide⟩
  | _ :: r₂ :: rest, h => by
      change AnchoredCounterSide specL (r₂ :: rest)
      exact anchoredL_of_validL (validL_tail h)

private theorem anchoredR_of_validR :
    ∀ {R : List (TokR × ℕ)}, validR R = true → AnchoredCounterSide specR R
  | [], _ => trivial
  | [(.R0, _)], h => by simp [validR] at h
  | [(.R1, d)], _ => ⟨1, by simp [evalCounterRecord, specR, list_pow_succ], by decide⟩
  | [(.R001, d)], _ => ⟨1, by simp [evalCounterRecord, specR, list_pow_succ], by decide⟩
  | _ :: r₂ :: rest, h => by
      change AnchoredCounterSide specR (r₂ :: rest)
      exact anchoredR_of_validR (validR_tail h)
-- ============================================================================
-- Section 3a: Global `evalListCounterCfg` Injectivity
-- ============================================================================

private theorem pow0_cons_eq_default {k : ℕ} {x : ListBlank (Fin 2)}
    (h : (([0] : List (Fin 2)) ^ k) +> x = default) : x = default := by
  induction k with
  | zero => exact h
  | succ k ih =>
      apply ih
      rw [pow0_succ_lb] at h
      exact (cons_inj_lb (h.trans zero_cons_default_lb.symm)).2

private theorem encL_ne_default : ∀ {L : List (TokL × ℕ)}, validL L = true → L ≠ [] →
    encCounterHalf specL L ≠ default
  | [], _, hne => absurd rfl hne
  | (.L1, d) :: rest, _, _ => by
      intro h
      have := congrArg ListBlank.head h
      rw [encL_L1, pow1_succ_lb, ListBlank.head_cons] at this
      exact absurd this (by decide)
  | (.L001, d) :: rest, _, _ => by
      intro h
      rw [encL_L001, pow001_succ_lb] at h
      have h1 := (cons_inj_lb (h.trans zero_cons_default_lb.symm)).2
      have h2 := (cons_inj_lb (h1.trans zero_cons_default_lb.symm)).2
      have := congrArg ListBlank.head h2
      rw [ListBlank.head_cons] at this
      exact absurd this (by decide)
  | (.L0, d) :: rest, hv, _ => by
      intro h
      rw [encL_L0] at h
      have hrest : encCounterHalf specL rest = default := pow0_cons_eq_default h
      cases rest with
      | nil => simp [validL] at hv
      | cons r₂ rr => exact encL_ne_default (validL_tail hv) (List.cons_ne_nil _ _) hrest

private theorem encR_ne_default : ∀ {R : List (TokR × ℕ)}, validR R = true → R ≠ [] →
    encCounterHalf specR R ≠ default
  | [], _, hne => absurd rfl hne
  | (.R1, d) :: rest, _, _ => by
      intro h
      have := congrArg ListBlank.head h
      rw [encR_R1, pow1_succ_lb, ListBlank.head_cons] at this
      exact absurd this (by decide)
  | (.R001, d) :: rest, _, _ => by
      intro h
      rw [encR_R001, pow001_succ_lb] at h
      have h1 := (cons_inj_lb (h.trans zero_cons_default_lb.symm)).2
      have h2 := (cons_inj_lb (h1.trans zero_cons_default_lb.symm)).2
      have := congrArg ListBlank.head h2
      rw [ListBlank.head_cons] at this
      exact absurd this (by decide)
  | (.R0, d) :: rest, hv, _ => by
      intro h
      rw [encR_R0] at h
      have hrest : encCounterHalf specR rest = default := pow0_cons_eq_default h
      cases rest with
      | nil => simp [validR] at hv
      | cons r₂ rr => exact encR_ne_default (validR_tail hv) (List.cons_ne_nil _ _) hrest

private theorem encL_not_001 {L : List (TokL × ℕ)} (hv : validL L = true)
    (hnot : ∀ d t, L ≠ (.L001, d) :: t) (y : ListBlank (Fin 2)) :
    encCounterHalf specL L ≠ (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> y := by
  intro h
  cases L with
  | nil =>
      rw [encL_nil] at h
      have h1 := (cons_inj_lb (zero_cons_default_lb.trans h)).2
      have h2 := (cons_inj_lb (zero_cons_default_lb.trans h1)).2
      have := congrArg ListBlank.head h2
      rw [ListBlank.head_cons] at this; exact absurd this (by decide)
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L001 => exact hnot d rs rfl
      | L1 =>
          rw [encL_L1, pow1_succ_lb] at h
          exact absurd (cons_inj_lb h).1 (by decide)
      | L0 =>
          cases rs with
          | nil => simp [validL] at hv
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | L0 => simp [validL] at hv
              | L1 =>
                  simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at hv
                  rcases hv with ⟨rfl, _⟩
                  rw [encL_L0_zero, encL_L1, pow1_succ_lb] at h
                  have h1 := (cons_inj_lb h).2
                  exact absurd (cons_inj_lb h1).1 (by decide)
              | L001 =>
                  rw [encL_L0, pow0_succ_lb] at h
                  have h1 := (cons_inj_lb h).2
                  cases d with
                  | zero =>
                      rw [pow0_zero_lb, encL_L001, pow001_succ_lb] at h1
                      have h2 := (cons_inj_lb h1).2
                      exact absurd (cons_inj_lb h2).1 (by decide)
                  | succ d' =>
                      rw [pow0_succ_lb] at h1
                      have h2 := (cons_inj_lb h1).2
                      cases d' with
                      | zero =>
                          rw [pow0_zero_lb, encL_L001, pow001_succ_lb] at h2
                          exact absurd (cons_inj_lb h2).1 (by decide)
                      | succ _ =>
                          rw [pow0_succ_lb] at h2
                          exact absurd (cons_inj_lb h2).1 (by decide)

private theorem encR_not_001 {R : List (TokR × ℕ)} (hv : validR R = true)
    (hnot : ∀ d t, R ≠ (.R001, d) :: t) (y : ListBlank (Fin 2)) :
    encCounterHalf specR R ≠ (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> y := by
  intro h
  cases R with
  | nil =>
      rw [encR_nil] at h
      have h1 := (cons_inj_lb (zero_cons_default_lb.trans h)).2
      have h2 := (cons_inj_lb (zero_cons_default_lb.trans h1)).2
      have := congrArg ListBlank.head h2
      rw [ListBlank.head_cons] at this; exact absurd this (by decide)
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 => exact hnot d rs rfl
      | R1 =>
          rw [encR_R1, pow1_succ_lb] at h
          exact absurd (cons_inj_lb h).1 (by decide)
      | R0 =>
          cases rs with
          | nil => simp [validR] at hv
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at hv
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at hv
                  rcases hv with ⟨rfl, _⟩
                  rw [encR_R0_zero, encR_R1, pow1_succ_lb] at h
                  have h1 := (cons_inj_lb h).2
                  exact absurd (cons_inj_lb h1).1 (by decide)
              | R001 =>
                  rw [encR_R0, pow0_succ_lb] at h
                  have h1 := (cons_inj_lb h).2
                  cases d with
                  | zero =>
                      rw [pow0_zero_lb, encR_R001, pow001_succ_lb] at h1
                      have h2 := (cons_inj_lb h1).2
                      exact absurd (cons_inj_lb h2).1 (by decide)
                  | succ d' =>
                      rw [pow0_succ_lb] at h1
                      have h2 := (cons_inj_lb h1).2
                      cases d' with
                      | zero =>
                          rw [pow0_zero_lb, encR_R001, pow001_succ_lb] at h2
                          exact absurd (cons_inj_lb h2).1 (by decide)
                      | succ _ =>
                          rw [pow0_succ_lb] at h2
                          exact absurd (cons_inj_lb h2).1 (by decide)

private theorem peel_pow1 {a b : ℕ} {x y : ListBlank (Fin 2)}
    (h : (([1] : List (Fin 2)) ^ a) +> x = (([1] : List (Fin 2)) ^ b) +> y)
    (hx : x.head = 0) (hy : y.head = 0) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact ⟨rfl, h⟩
      | succ b' =>
          rw [pow1_zero_lb, pow1_succ_lb] at h
          have hh := congrArg ListBlank.head h
          rw [hx, ListBlank.head_cons] at hh; exact absurd hh (by decide)
  | succ a' ih =>
      cases b with
      | zero =>
          rw [pow1_succ_lb, pow1_zero_lb] at h
          have hh := congrArg ListBlank.head h
          rw [hy, ListBlank.head_cons] at hh; exact absurd hh (by decide)
      | succ b' =>
          rw [pow1_succ_lb, pow1_succ_lb] at h
          obtain ⟨hab, hxy⟩ := ih (cons_inj_lb h).2
          exact ⟨congrArg Nat.succ hab, hxy⟩

private theorem peel_pow001 {a b : ℕ} {x y : ListBlank (Fin 2)}
    (h : (([0, 0, 1] : List (Fin 2)) ^ a) +> x = (([0, 0, 1] : List (Fin 2)) ^ b) +> y)
    (hx : ∀ z, x ≠ (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> z)
    (hy : ∀ z, y ≠ (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> z) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact ⟨rfl, h⟩
      | succ b' => rw [pow001_zero_lb, pow001_succ_lb] at h; exact absurd h (hx _)
  | succ a' ih =>
      cases b with
      | zero => rw [pow001_succ_lb, pow001_zero_lb] at h; exact absurd h.symm (hy _)
      | succ b' =>
          rw [pow001_succ_lb, pow001_succ_lb] at h
          have h1 := (cons_inj_lb h).2
          have h2 := (cons_inj_lb h1).2
          obtain ⟨hab, hxy⟩ := ih (cons_inj_lb h2).2
          exact ⟨congrArg Nat.succ hab, hxy⟩

private theorem peel_pow0 {a b : ℕ} {x y : ListBlank (Fin 2)}
    (h : (([0] : List (Fin 2)) ^ a) +> x = (([0] : List (Fin 2)) ^ b) +> y) :
    (a = b ∧ x = y) ∨
    (∃ k, a = b + (k + 1) ∧ y = (([0] : List (Fin 2)) ^ (k + 1)) +> x) ∨
    (∃ k, b = a + (k + 1) ∧ x = (([0] : List (Fin 2)) ^ (k + 1)) +> y) := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inl ⟨rfl, h⟩
      | succ b' => exact Or.inr (Or.inr ⟨b', by omega, h⟩)
  | succ a' ih =>
      cases b with
      | zero => exact Or.inr (Or.inl ⟨a', by omega, h.symm⟩)
      | succ b' =>
          rw [pow0_succ_lb, pow0_succ_lb] at h
          rcases ih (cons_inj_lb h).2 with ⟨rfl, hxy⟩ | ⟨k, hk, hy⟩ | ⟨k, hk, hx⟩
          · exact Or.inl ⟨rfl, hxy⟩
          · exact Or.inr (Or.inl ⟨k, by omega, hy⟩)
          · exact Or.inr (Or.inr ⟨k, by omega, hx⟩)
private theorem encL_head_zero_of_not_L1 {L : List (TokL × ℕ)}
    (hnot : ∀ d t, L ≠ (.L1, d) :: t) : (encCounterHalf specL L).head = 0 := by
  cases L with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hnot d rs)
      | L0 => rw [encL_L0, pow0_succ_lb, ListBlank.head_cons]
      | L001 => rw [encL_L001, pow001_succ_lb, ListBlank.head_cons]

private theorem encR_head_zero_of_not_R1 {R : List (TokR × ℕ)}
    (hnot : ∀ d t, R ≠ (.R1, d) :: t) : (encCounterHalf specR R).head = 0 := by
  cases R with
  | nil => rfl
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (hnot d rs)
      | R0 => rw [encR_R0, pow0_succ_lb, ListBlank.head_cons]
      | R001 => rw [encR_R001, pow001_succ_lb, ListBlank.head_cons]

private theorem encL_L0_no_shift {d : ℕ} {r₁ r₂ : List (TokL × ℕ)} {k : ℕ}
    (hv₁ : validL ((.L0, d) :: r₁) = true)
    (hv₂ : validL ((.L0, d + (k + 1)) :: r₂) = true)
    (heq : encCounterHalf specL r₁ = (([0] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specL r₂) :
    False := by
  have hr₂ : ∃ d₂ t₂, r₂ = (.L001, d₂) :: t₂ := by
    cases r₂ with
    | nil => simp [validL] at hv₂
    | cons r rr =>
        rcases r with ⟨t, dm⟩
        cases t with
        | L001 => exact ⟨dm, rr, rfl⟩
        | L0 => simp [validL] at hv₂
        | L1 => simp [validL] at hv₂
  rcases hr₂ with ⟨d₂, t₂, rfl⟩
  cases r₁ with
  | nil => simp [validL] at hv₁
  | cons r rr =>
      rcases r with ⟨t₁, d₁⟩
      cases t₁ with
      | L0 => simp [validL] at hv₁
      | L1 =>
          rw [encL_L1, pow1_succ_lb, pow0_succ_lb] at heq
          exact absurd (cons_inj_lb heq).1 (by decide)
      | L001 =>
          rw [encL_L001, pow001_succ_lb] at heq
          cases k with
          | zero =>
              rw [pow0_one_lb, encL_L001, pow001_succ_lb] at heq
              have h1 := (cons_inj_lb heq).2
              have h2 := (cons_inj_lb h1).2
              exact absurd (cons_inj_lb h2).1 (by decide)
          | succ k' =>
              rw [pow0_succ_lb, pow0_succ_lb] at heq
              have h1 := (cons_inj_lb heq).2
              have h2 := (cons_inj_lb h1).2
              cases k' with
              | zero =>
                  rw [pow0_zero_lb, encL_L001, pow001_succ_lb] at h2
                  exact absurd (cons_inj_lb h2).1 (by decide)
              | succ _ =>
                  rw [pow0_succ_lb] at h2
                  exact absurd (cons_inj_lb h2).1 (by decide)

private theorem encR_R0_no_shift {d : ℕ} {r₁ r₂ : List (TokR × ℕ)} {k : ℕ}
    (hv₁ : validR ((.R0, d) :: r₁) = true)
    (hv₂ : validR ((.R0, d + (k + 1)) :: r₂) = true)
    (heq : encCounterHalf specR r₁ = (([0] : List (Fin 2)) ^ (k + 1)) +> encCounterHalf specR r₂) :
    False := by
  have hr₂ : ∃ d₂ t₂, r₂ = (.R001, d₂) :: t₂ := by
    cases r₂ with
    | nil => simp [validR] at hv₂
    | cons r rr =>
        rcases r with ⟨t, dm⟩
        cases t with
        | R001 => exact ⟨dm, rr, rfl⟩
        | R0 => simp [validR] at hv₂
        | R1 => simp [validR] at hv₂
  rcases hr₂ with ⟨d₂, t₂, rfl⟩
  cases r₁ with
  | nil => simp [validR] at hv₁
  | cons r rr =>
      rcases r with ⟨t₁, d₁⟩
      cases t₁ with
      | R0 => simp [validR] at hv₁
      | R1 =>
          rw [encR_R1, pow1_succ_lb, pow0_succ_lb] at heq
          exact absurd (cons_inj_lb heq).1 (by decide)
      | R001 =>
          rw [encR_R001, pow001_succ_lb] at heq
          cases k with
          | zero =>
              rw [pow0_one_lb, encR_R001, pow001_succ_lb] at heq
              have h1 := (cons_inj_lb heq).2
              have h2 := (cons_inj_lb h1).2
              exact absurd (cons_inj_lb h2).1 (by decide)
          | succ k' =>
              rw [pow0_succ_lb, pow0_succ_lb] at heq
              have h1 := (cons_inj_lb heq).2
              have h2 := (cons_inj_lb h1).2
              cases k' with
              | zero =>
                  rw [pow0_zero_lb, encR_R001, pow001_succ_lb] at h2
                  exact absurd (cons_inj_lb h2).1 (by decide)
              | succ _ =>
                  rw [pow0_succ_lb] at h2
                  exact absurd (cons_inj_lb h2).1 (by decide)

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, hv₂, heq => absurd heq.symm (encL_ne_default hv₂ (List.cons_ne_nil _ _))
  | r :: rs, [], hv₁, _, heq => absurd heq (encL_ne_default hv₁ (List.cons_ne_nil _ _))
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv₁, hv₂, heq => by
      cases t₁ <;> cases t₂
      · -- L001, L001
        rw [encL_L001, encL_L001] at heq
        have hn₁ : ∀ d t, r₁ ≠ (.L001, d) :: t := by rintro d t rfl; simp [validL] at hv₁
        have hn₂ : ∀ d t, r₂ ≠ (.L001, d) :: t := by rintro d t rfl; simp [validL] at hv₂
        obtain ⟨hd, hr⟩ := peel_pow001 heq
          (encL_not_001 (validL_tail hv₁) hn₁) (encL_not_001 (validL_tail hv₂) hn₂)
        have hd' : d₁ = d₂ := by omega
        subst hd'
        rw [encL_inj (validL_tail hv₁) (validL_tail hv₂) hr]
      · -- L001, L0
        rw [encL_L001, pow001_succ_lb] at heq
        exact absurd heq.symm (encL_not_001 hv₂ (fun _ _ h => by cases h) _)
      · -- L001, L1
        rw [encL_L001, pow001_succ_lb, encL_L1, pow1_succ_lb] at heq
        exact absurd (cons_inj_lb heq).1 (by decide)
      · -- L0, L001
        rw [encL_L001, pow001_succ_lb] at heq
        exact absurd heq (encL_not_001 hv₁ (fun _ _ h => by cases h) _)
      · -- L0, L0
        rw [encL_L0, encL_L0] at heq
        rcases peel_pow0 heq with ⟨hd, hr⟩ | ⟨k, hk, hr⟩ | ⟨k, hk, hr⟩
        · have hd' : d₁ = d₂ := by omega
          subst hd'
          rw [encL_inj (validL_tail hv₁) (validL_tail hv₂) hr]
        · have hd' : d₁ = d₂ + (k + 1) := by omega
          subst hd'
          exact False.elim (encL_L0_no_shift hv₂ hv₁ hr)
        · have hd' : d₂ = d₁ + (k + 1) := by omega
          subst hd'
          exact False.elim (encL_L0_no_shift hv₁ hv₂ hr)
      · -- L0, L1
        rw [encL_L0, pow0_succ_lb, encL_L1, pow1_succ_lb] at heq
        exact absurd (cons_inj_lb heq).1 (by decide)
      · -- L1, L001
        rw [encL_L1, pow1_succ_lb, encL_L001, pow001_succ_lb] at heq
        exact absurd (cons_inj_lb heq).1 (by decide)
      · -- L1, L0
        rw [encL_L1, pow1_succ_lb, encL_L0, pow0_succ_lb] at heq
        exact absurd (cons_inj_lb heq).1 (by decide)
      · -- L1, L1
        rw [encL_L1, encL_L1] at heq
        have hn₁ : ∀ d t, r₁ ≠ (.L1, d) :: t := by rintro d t rfl; simp [validL] at hv₁
        have hn₂ : ∀ d t, r₂ ≠ (.L1, d) :: t := by rintro d t rfl; simp [validL] at hv₂
        obtain ⟨hd, hr⟩ := peel_pow1 heq
          (encL_head_zero_of_not_L1 hn₁) (encL_head_zero_of_not_L1 hn₂)
        have hd' : d₁ = d₂ := by omega
        subst hd'
        rw [encL_inj (validL_tail hv₁) (validL_tail hv₂) hr]

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    validR R₁ = true → validR R₂ = true →
    encCounterHalf specR R₁ = encCounterHalf specR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, hv₂, heq => absurd heq.symm (encR_ne_default hv₂ (List.cons_ne_nil _ _))
  | r :: rs, [], hv₁, _, heq => absurd heq (encR_ne_default hv₁ (List.cons_ne_nil _ _))
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv₁, hv₂, heq => by
      cases t₁ <;> cases t₂
      · rw [encR_R001, encR_R001] at heq
        have hn₁ : ∀ d t, r₁ ≠ (.R001, d) :: t := by rintro d t rfl; simp [validR] at hv₁
        have hn₂ : ∀ d t, r₂ ≠ (.R001, d) :: t := by rintro d t rfl; simp [validR] at hv₂
        obtain ⟨hd, hr⟩ := peel_pow001 heq
          (encR_not_001 (validR_tail hv₁) hn₁) (encR_not_001 (validR_tail hv₂) hn₂)
        have hd' : d₁ = d₂ := by omega
        subst hd'
        rw [encR_inj (validR_tail hv₁) (validR_tail hv₂) hr]
      · rw [encR_R001, pow001_succ_lb] at heq
        exact absurd heq.symm (encR_not_001 hv₂ (fun _ _ h => by cases h) _)
      · rw [encR_R001, pow001_succ_lb, encR_R1, pow1_succ_lb] at heq
        exact absurd (cons_inj_lb heq).1 (by decide)
      · rw [encR_R001, pow001_succ_lb] at heq
        exact absurd heq (encR_not_001 hv₁ (fun _ _ h => by cases h) _)
      · rw [encR_R0, encR_R0] at heq
        rcases peel_pow0 heq with ⟨hd, hr⟩ | ⟨k, hk, hr⟩ | ⟨k, hk, hr⟩
        · have hd' : d₁ = d₂ := by omega
          subst hd'
          rw [encR_inj (validR_tail hv₁) (validR_tail hv₂) hr]
        · have hd' : d₁ = d₂ + (k + 1) := by omega
          subst hd'
          exact False.elim (encR_R0_no_shift hv₂ hv₁ hr)
        · have hd' : d₂ = d₁ + (k + 1) := by omega
          subst hd'
          exact False.elim (encR_R0_no_shift hv₁ hv₂ hr)
      · rw [encR_R0, pow0_succ_lb, encR_R1, pow1_succ_lb] at heq
        exact absurd (cons_inj_lb heq).1 (by decide)
      · rw [encR_R1, pow1_succ_lb, encR_R001, pow001_succ_lb] at heq
        exact absurd (cons_inj_lb heq).1 (by decide)
      · rw [encR_R1, pow1_succ_lb, encR_R0, pow0_succ_lb] at heq
        exact absurd (cons_inj_lb heq).1 (by decide)
      · rw [encR_R1, encR_R1] at heq
        have hn₁ : ∀ d t, r₁ ≠ (.R1, d) :: t := by rintro d t rfl; simp [validR] at hv₁
        have hn₂ : ∀ d t, r₂ ≠ (.R1, d) :: t := by rintro d t rfl; simp [validR] at hv₂
        obtain ⟨hd, hr⟩ := peel_pow1 heq
          (encR_head_zero_of_not_R1 hn₁) (encR_head_zero_of_not_R1 hn₂)
        have hd' : d₁ = d₂ := by omega
        subst hd'
        rw [encR_inj (validR_tail hv₁) (validR_tail hv₂) hr]

theorem evalListCounterCfg_inj (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (h₁ : sys.validState s₁ = true) (h₂ : sys.validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [sys, validState, Bool.and_eq_true] at h₁ h₂
  cases m₁ <;> cases m₂ <;> simp only [evalListCounterCfg, Cfg.mk.injEq, Tape.mk.injEq] at heq
  · rcases heq with ⟨_, hhd, hL, htl⟩
    have hL' := (cons_inj_lb hL).2
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR R₁),
          ← listblank_cons_head_tail (encCounterHalf specR R₂), hhd, htl]
    rw [encL_inj h₁.1.1 h₂.1.1 hL', encR_inj h₁.1.2 h₂.1.2 hR]
  · simp at heq
  · simp at heq
  · simp at heq
  · simp at heq
  · rcases heq with ⟨_, hhd, htl, hR⟩
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specL L₁),
          ← listblank_cons_head_tail (encCounterHalf specL L₂), hhd, htl]
    rw [encL_inj h₁.1.1 h₂.1.1 hL, encR_inj h₁.1.2 h₂.1.2 hR]
  · simp at heq
  · simp at heq
  · simp at heq
  · simp at heq
  · rcases heq with ⟨_, hhd, htl, hR⟩
    have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specL L₁),
          ← listblank_cons_head_tail (encCounterHalf specL L₂), hhd, htl]
    rw [encL_inj h₁.1.1 h₂.1.1 hL, encR_inj h₁.1.2 h₂.1.2 hR]
  · simp at heq
  · simp at heq
  · simp at heq
  · simp at heq
  · rcases heq with ⟨_, hhd, hL, htl⟩
    have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
      rw [← listblank_cons_head_tail (encCounterHalf specR R₁),
          ← listblank_cons_head_tail (encCounterHalf specR R₂), hhd, htl]
    rw [encL_inj h₁.1.1 h₂.1.1 hL, encR_inj h₁.1.2 h₂.1.2 hR]
-- ============================================================================
-- Section 3c: `4×13` DFA Semantic Bridge via `ListBlank.liftOn` & Nowhere-Density
-- ============================================================================

private def rKeyList : List (Fin 2) → Fin 4
  | [] => 0
  | a :: l => rKeyTrans (rKeyList l) a

private def dfaFoldList : List (Fin 2) → Fin 13
  | [] => 0
  | a :: l => dfaTrans (dfaFoldList l) a

private theorem rKeyList_replicate_zero : ∀ n : ℕ, rKeyList (List.replicate n (0 : Fin 2)) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, rKeyList, rKeyList_replicate_zero n, rKeyTrans]

private theorem rKeyList_append_zeros (l : List (Fin 2)) (n : ℕ) :
    rKeyList (l ++ List.replicate n (0 : Fin 2)) = rKeyList l := by
  induction l with
  | nil => exact rKeyList_replicate_zero n
  | cons a l ih => simp [rKeyList, ih]

private theorem dfaFoldList_replicate_zero : ∀ n : ℕ, dfaFoldList (List.replicate n (0 : Fin 2)) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, dfaFoldList, dfaFoldList_replicate_zero n, dfaTrans]

private theorem dfaFoldList_append_zeros (l : List (Fin 2)) (n : ℕ) :
    dfaFoldList (l ++ List.replicate n (0 : Fin 2)) = dfaFoldList l := by
  induction l with
  | nil => exact dfaFoldList_replicate_zero n
  | cons a l ih => simp [dfaFoldList, ih]

private def rKeyLB (t : ListBlank (Fin 2)) : Fin 4 :=
  ListBlank.liftOn t rKeyList fun a b hab => by
    rcases hab with ⟨n, rfl⟩
    exact (rKeyList_append_zeros a n).symm

private def dfaFoldLB (t : ListBlank (Fin 2)) : Fin 13 :=
  ListBlank.liftOn t dfaFoldList fun a b hab => by
    rcases hab with ⟨n, rfl⟩
    exact (dfaFoldList_append_zeros a n).symm

private theorem rKeyLB_default : rKeyLB default = 0 := rfl
private theorem dfaFoldLB_default : dfaFoldLB default = 0 := rfl

private theorem rKeyLB_cons (a : Fin 2) (t : ListBlank (Fin 2)) :
    rKeyLB (a >> t) = rKeyTrans (rKeyLB t) a := by
  refine ListBlank.induction_on t fun l => ?_
  rw [ListBlank.cons_mk]
  rfl

private theorem dfaFoldLB_cons (a : Fin 2) (t : ListBlank (Fin 2)) :
    dfaFoldLB (a >> t) = dfaTrans (dfaFoldLB t) a := by
  refine ListBlank.induction_on t fun l => ?_
  rw [ListBlank.cons_mk]
  rfl

private theorem rKeyTrans_0_idem (r : Fin 4) :
    rKeyTrans (rKeyTrans r 0) 0 = rKeyTrans r 0 := by
  revert r; decide

private theorem rKeyTrans_1_const2 (r : Fin 4) :
    rKeyTrans (rKeyTrans r 1) 1 = 2 := by
  revert r; decide

private theorem rKeyTrans_001_const3 (r : Fin 4) :
    rKeyTrans (rKeyTrans (rKeyTrans r 1) 0) 0 = 3 := by
  revert r; decide

private theorem rKeyLB_pow0 (d : ℕ) (t : ListBlank (Fin 2)) :
    rKeyLB ((([0] : List (Fin 2)) ^ (d + 1)) +> t) = rKeyTrans (rKeyLB t) 0 := by
  induction d with
  | zero => rw [Nat.zero_add, pow0_one_lb, rKeyLB_cons]
  | succ d ih => rw [pow0_succ_lb, rKeyLB_cons, ih, rKeyTrans_0_idem]

private theorem rKeyLB_pow1 (d : ℕ) (t : ListBlank (Fin 2)) :
    rKeyLB ((([1] : List (Fin 2)) ^ (d + 2)) +> t) = 2 := by
  induction d with
  | zero => rw [pow1_succ_lb, pow1_one_lb, rKeyLB_cons, rKeyLB_cons, rKeyTrans_1_const2]
  | succ d ih => rw [pow1_succ_lb, rKeyLB_cons, ih]; decide

private theorem rKeyLB_pow001 (d : ℕ) (t : ListBlank (Fin 2)) :
    rKeyLB ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t) = 3 := by
  rw [pow001_succ_lb, rKeyLB_cons, rKeyLB_cons, rKeyLB_cons, rKeyTrans_001_const3]

private theorem rKeyR_eq_rKeyLB : ∀ R : List (TokR × ℕ), rKeyR R = rKeyLB (encCounterHalf specR R)
  | [] => rfl
  | (.R001, d) :: rest => by rw [rKeyR, encR_R001, rKeyLB_pow001]
  | (.R0, d) :: rest => by rw [rKeyR, encR_R0, rKeyLB_pow0, rKeyR_eq_rKeyLB rest]
  | (.R1, 0) :: rest => by rw [rKeyR, encR_R1_zero, rKeyLB_cons, rKeyR_eq_rKeyLB rest]
  | (.R1, d + 1) :: rest => by rw [rKeyR, encR_R1, rKeyLB_pow1]

private theorem dfaPush001_idem (s : Fin 13) : dfaPush001 (dfaPush001 s) = dfaPush001 s := by
  revert s; decide

private theorem dfaTrans_0_per (s : Fin 13) :
    dfaTrans (dfaTrans (dfaTrans s 0) 0) 0 = dfaTrans (dfaTrans s 0) 0 := by
  revert s; decide

private theorem dfaTrans_1_per (s : Fin 13) :
    dfaTrans (dfaTrans (dfaTrans (dfaTrans (dfaTrans s 1) 1) 1) 1) 1 =
      dfaTrans (dfaTrans (dfaTrans s 1) 1) 1 := by
  revert s; decide

private theorem dfaFoldLB_pow001 (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaFoldLB ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t) = dfaPush001 (dfaFoldLB t) := by
  induction d with
  | zero => rw [Nat.zero_add, pow001_one_lb, dfaFoldLB_cons, dfaFoldLB_cons, dfaFoldLB_cons]; rfl
  | succ d ih =>
      rw [pow001_succ_lb, dfaFoldLB_cons, dfaFoldLB_cons, dfaFoldLB_cons, ih]
      exact dfaPush001_idem _

private theorem dfaFoldLB_pow0 (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaFoldLB ((([0] : List (Fin 2)) ^ (d + 2)) +> t) = dfaTrans (dfaTrans (dfaFoldLB t) 0) 0 := by
  induction d with
  | zero => rw [pow0_succ_lb, pow0_one_lb, dfaFoldLB_cons, dfaFoldLB_cons]
  | succ d ih => rw [pow0_succ_lb, dfaFoldLB_cons, ih, dfaTrans_0_per]

private theorem dfaFoldLB_pow1 (d : ℕ) (t : ListBlank (Fin 2)) :
    dfaFoldLB ((([1] : List (Fin 2)) ^ (d + 3)) +> t) =
      let s3 := dfaTrans (dfaTrans (dfaTrans (dfaFoldLB t) 1) 1) 1
      if d % 2 == 0 then s3 else dfaTrans s3 1 := by
  induction d with
  | zero =>
      simp only [Nat.zero_add, pow1_succ_lb, pow1_one_lb, dfaFoldLB_cons]
      rfl
  | succ d ih =>
      rw [pow1_succ_lb, dfaFoldLB_cons, ih]
      by_cases hp : d % 2 = 0
      · have h1 : (d % 2 == 0) = true := by simp [hp]
        have h2 : ((d + 1) % 2 == 0) = false := by simp; omega
        simp [h1, h2]
      · have h1 : (d % 2 == 0) = false := by simp [hp]
        have h2 : ((d + 1) % 2 == 0) = true := by simp; omega
        simp [h1, h2, dfaTrans_1_per]

private theorem dfaFoldL_eq_dfaFoldLB :
    ∀ L : List (TokL × ℕ), dfaFoldL L = dfaFoldLB (encCounterHalf specL L)
  | [] => rfl
  | (.L001, d) :: rest => by
      rw [dfaFoldL, encL_L001, dfaFoldLB_pow001, dfaFoldL_eq_dfaFoldLB rest]
  | (.L0, 0) :: rest => by
      rw [dfaFoldL, encL_L0_zero, dfaFoldLB_cons, dfaFoldL_eq_dfaFoldLB rest]
  | (.L0, d + 1) :: rest => by
      rw [dfaFoldL, encL_L0, dfaFoldLB_pow0, dfaFoldL_eq_dfaFoldLB rest]
  | (.L1, 0) :: rest => by
      rw [dfaFoldL, encL_L1_zero, dfaFoldLB_cons, dfaFoldL_eq_dfaFoldLB rest]
  | (.L1, 1) :: rest => by
      rw [dfaFoldL, encL_L1, show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb, pow1_one_lb,
        dfaFoldLB_cons, dfaFoldLB_cons, dfaFoldL_eq_dfaFoldLB rest]
  | (.L1, d' + 2) :: rest => by
      rw [dfaFoldL, encL_L1, dfaFoldLB_pow1, dfaFoldL_eq_dfaFoldLB rest]

private def inDFADir (fr : Bool) (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  match c with
  | ⟨none, _⟩ => False
  | ⟨some q, ⟨hd, lt, rt⟩⟩ =>
      if fr then
        (dfaMask true q (rKeyTrans (rKeyLB rt) hd)).testBit (dfaFoldLB lt).val = true
      else
        (dfaMask false q (rKeyLB rt)).testBit (dfaTrans (dfaFoldLB lt) hd).val = true

private def dfaStepCheckB (fr : Bool) (q : Fin 6) (hd : Fin 2) (r : Fin 4) (l : Fin 13) : Bool :=
  let pre :=
    if fr then (dfaMask true q (rKeyTrans r hd)).testBit l.val
    else (dfaMask false q r).testBit (dfaTrans l hd).val
  match target_tm q hd with
  | none => true
  | some (none, _) => true
  | some (some nq, Stmt.write w Dir.right) =>
      !pre || (dfaMask true nq r).testBit (dfaTrans l w).val
  | some (some nq, Stmt.write w Dir.left) =>
      !pre || (dfaMask false nq (rKeyTrans r w)).testBit l.val

private theorem dfa_step_check :
    ∀ (fr : Bool) (q : Fin 6) (hd : Fin 2) (r : Fin 4) (l : Fin 13),
      dfaStepCheckB fr q hd r l = true := by
  decide

private theorem target_tm_ne_some_none :
    ∀ (q : Fin 6) (b : Fin 2),
      (match target_tm q b with
       | some (none, _) => false
       | _ => true) = true := by
  decide

private theorem inDFADir_step {c c' : Cfg (Fin 2) (Fin 6)} {fr : Bool} {d : Dir}
    (hin : inDFADir fr c)
    (hs : step target_tm c = some c')
    (hd : glcStepMoveDir target_tm c = some d) :
    inDFADir (d == Dir.right) c' := by
  rcases c with ⟨oq, ⟨b, lt, rt⟩⟩
  cases oq with
  | none => simp [inDFADir] at hin
  | some q =>
      have hchk := dfa_step_check fr q b (rKeyLB rt) (dfaFoldLB lt)
      have hnn := target_tm_ne_some_none q b
      cases htr : target_tm q b with
      | none => simp [step, htr] at hs
      | some p =>
          rcases p with ⟨onq, st⟩
          rcases st with ⟨w, dr⟩
          cases onq with
          | none => simp [htr] at hnn
          | some nq =>
              simp only [step, htr, Option.map_some, Option.some.injEq] at hs
              simp only [glcStepMoveDir, htr, Option.map_some, Option.some.injEq] at hd
              subst hd
              rw [← hs]
              cases dr with
              | left =>
                  simp only [dfaStepCheckB, htr, Bool.or_eq_true, Bool.not_eq_true'] at hchk
                  simp only [inDFADir] at hin ⊢
                  have hpre : (if fr then (dfaMask true q (rKeyTrans (rKeyLB rt) b)).testBit (dfaFoldLB lt).val
                    else (dfaMask false q (rKeyLB rt)).testBit (dfaTrans (dfaFoldLB lt) b).val) = true := by
                    cases fr <;> simpa using hin
                  have hout : (dfaMask false nq (rKeyTrans (rKeyLB rt) w)).testBit (dfaFoldLB lt).val = true := by
                    rcases hchk with hfalse | hok
                    · rw [hpre] at hfalse; cases hfalse
                    · exact hok
                  simpa [Tape.move, ListBlank.head_cons, ListBlank.tail_cons, rKeyLB_cons,
                    ← dfaFoldLB_cons, listblank_cons_head_tail] using hout
              | right =>
                  simp only [dfaStepCheckB, htr, Bool.or_eq_true, Bool.not_eq_true'] at hchk
                  simp only [inDFADir] at hin ⊢
                  have hpre : (if fr then (dfaMask true q (rKeyTrans (rKeyLB rt) b)).testBit (dfaFoldLB lt).val
                    else (dfaMask false q (rKeyLB rt)).testBit (dfaTrans (dfaFoldLB lt) b).val) = true := by
                    cases fr <;> simpa using hin
                  have hout : (dfaMask true nq (rKeyLB rt)).testBit (dfaTrans (dfaFoldLB lt) w).val = true := by
                    rcases hchk with hfalse | hok
                    · rw [hpre] at hfalse; cases hfalse
                    · exact hok
                  simpa [Tape.move, ListBlank.head_cons, ListBlank.tail_cons, dfaFoldLB_cons,
                    ← rKeyLB_cons, listblank_cons_head_tail] using hout

private theorem inDFADir_step_exists {c c' : Cfg (Fin 2) (Fin 6)} {fr : Bool}
    (hin : inDFADir fr c) (hs : step target_tm c = some c') :
    ∃ fr', inDFADir fr' c' := by
  rcases c with ⟨oq, ⟨b, lt, rt⟩⟩
  cases oq with
  | none => simp [inDFADir] at hin
  | some q =>
      cases htr : target_tm q b with
      | none => simp [step, htr] at hs
      | some p =>
          rcases p with ⟨onq, st⟩
          exact ⟨st.dir == Dir.right, inDFADir_step hin hs (by simp [glcStepMoveDir, htr])⟩

private theorem inDFADir_multiStep_exists {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ} {fr : Bool}
    (hin : inDFADir fr c) (hms : multiStep target_tm c k = some c') :
    ∃ fr', inDFADir fr' c' := by
  induction k generalizing c' with
  | zero => simp [multiStep] at hms; exact ⟨fr, hms ▸ hin⟩
  | succ k ih =>
      rw [multiStep, Function.iterate_succ', Function.comp_apply] at hms
      cases hprev : (Option.bind · (step target_tm))^[k] (some c) with
      | none => rw [hprev] at hms; simp at hms
      | some cp =>
          rw [hprev] at hms
          obtain ⟨frp, hinp⟩ := ih hprev
          exact inDFADir_step_exists hinp hms

private theorem inDFADir_multiStep {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ} {fr : Bool} {d : Dir}
    (hk : 1 ≤ k) (hin : inDFADir fr c)
    (hms : multiStep target_tm c k = some c')
    (hdir : GLCFinalStepDir target_tm c k d) :
    inDFADir (d == Dir.right) c' := by
  rcases hdir with ⟨cp, hprev, hd⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hprev' : multiStep target_tm c k' = some cp := by simpa using hprev
  obtain ⟨frp, hinp⟩ := inDFADir_multiStep_exists hin hprev'
  have hs : step target_tm cp = some c' := by
    rw [multiStep, Function.iterate_succ', Function.comp_apply] at hms
    change (multiStep target_tm c k').bind (step target_tm) = some c' at hms
    rw [hprev'] at hms; exact hms
  exact inDFADir_step hinp hs hd

private theorem inDFADir_of_dfaAccMode {s : GLCState ListCounterMode TokL TokR}
    (h : dfaAccMode s.mode (rKeyR s.R) (dfaFoldL s.L) = true) :
    inDFADir (modeIsRight s.mode) (evalListCounterCfg s) := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR =>
      simp only [dfaAccMode, modeIsRight, evalListCounterCfg, inDFADir, ↓reduceIte] at h ⊢
      rwa [dfaFoldLB_cons, ← dfaFoldL_eq_dfaFoldLB, ← rKeyLB_cons, listblank_cons_head_tail,
        ← rKeyR_eq_rKeyLB]
  | mBL =>
      simp only [dfaAccMode, modeIsRight, evalListCounterCfg, inDFADir, Bool.false_eq_true,
        ↓reduceIte] at h ⊢
      rwa [← dfaFoldLB_cons, listblank_cons_head_tail, ← dfaFoldL_eq_dfaFoldLB, ← rKeyR_eq_rKeyLB]
  | mDL =>
      simp only [dfaAccMode, modeIsRight, evalListCounterCfg, inDFADir, Bool.false_eq_true,
        ↓reduceIte] at h ⊢
      rwa [← dfaFoldLB_cons, listblank_cons_head_tail, ← dfaFoldL_eq_dfaFoldLB, ← rKeyR_eq_rKeyLB]
  | mER =>
      simp only [dfaAccMode, modeIsRight, evalListCounterCfg, inDFADir, ↓reduceIte] at h ⊢
      rwa [← dfaFoldL_eq_dfaFoldLB, ← rKeyLB_cons, listblank_cons_head_tail, ← rKeyR_eq_rKeyLB]

private theorem dfaAccMode_of_inDFADir {s : GLCState ListCounterMode TokL TokR}
    (h : inDFADir (modeIsRight s.mode) (evalListCounterCfg s)) :
    dfaAccMode s.mode (rKeyR s.R) (dfaFoldL s.L) = true := by
  rcases s with ⟨m, L, R⟩
  cases m with
  | mAR =>
      simp only [dfaAccMode, modeIsRight, evalListCounterCfg, inDFADir, ↓reduceIte] at h ⊢
      rwa [dfaFoldLB_cons, ← dfaFoldL_eq_dfaFoldLB, ← rKeyLB_cons, listblank_cons_head_tail,
        ← rKeyR_eq_rKeyLB] at h
  | mBL =>
      simp only [dfaAccMode, modeIsRight, evalListCounterCfg, inDFADir, Bool.false_eq_true,
        ↓reduceIte] at h ⊢
      rwa [← dfaFoldLB_cons, listblank_cons_head_tail, ← dfaFoldL_eq_dfaFoldLB,
        ← rKeyR_eq_rKeyLB] at h
  | mDL =>
      simp only [dfaAccMode, modeIsRight, evalListCounterCfg, inDFADir, Bool.false_eq_true,
        ↓reduceIte] at h ⊢
      rwa [← dfaFoldLB_cons, listblank_cons_head_tail, ← dfaFoldL_eq_dfaFoldLB,
        ← rKeyR_eq_rKeyLB] at h
  | mER =>
      simp only [dfaAccMode, modeIsRight, evalListCounterCfg, inDFADir, ↓reduceIte] at h ⊢
      rwa [← dfaFoldL_eq_dfaFoldLB, ← rKeyLB_cons, listblank_cons_head_tail,
        ← rKeyR_eq_rKeyLB] at h

-- ============================================================================
-- Section 3d: `IsTrulyNowhereDenseFamily` (`NoFactor [0, 0, 1, 1]`)
-- ============================================================================

private theorem dfaAccMode_ne_dead :
    ∀ (m : ListCounterMode) (r : Fin 4) (l : Fin 13),
      dfaAccMode m r l = true → l ≠ 10 := by
  intro m; cases m <;> decide

private theorem dfaTrans_dead : ∀ b : Fin 2, dfaTrans 10 b = 10 := by decide

private theorem dfa_0011_eq_dead :
    ∀ s : Fin 13, dfaTrans (dfaTrans (dfaTrans (dfaTrans s 1) 1) 0) 0 = 10 := by
  decide

private def dropLB : ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | 0, t => t
  | n + 1, t => (dropLB n t).tail

private theorem dropLB_nth (pos j : ℕ) (t : ListBlank (Fin 2)) :
    (dropLB pos t).nth j = t.nth (pos + j) := by
  induction pos generalizing j with
  | zero => simp [dropLB]
  | succ pos ih =>
      rw [dropLB, ← ListBlank.nth_succ, ih]
      congr 1; omega

private theorem dfaFoldLB_tail_ne_dead {t : ListBlank (Fin 2)} (h : dfaFoldLB t ≠ 10) :
    dfaFoldLB t.tail ≠ 10 := by
  intro heq
  apply h
  rw [← listblank_cons_head_tail t, dfaFoldLB_cons, heq, dfaTrans_dead]

private theorem dfaFoldLB_dropLB_ne_dead (pos : ℕ) {t : ListBlank (Fin 2)}
    (h : dfaFoldLB t ≠ 10) : dfaFoldLB (dropLB pos t) ≠ 10 := by
  induction pos with
  | zero => exact h
  | succ pos ih => exact dfaFoldLB_tail_ne_dead ih

theorem left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specL s.L) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1, 1] (by decide) ?_
  intro s hs pos hmatch
  have hacc : dfaAccMode s.mode (rKeyR s.R) (dfaFoldL s.L) = true := by
    simp only [sys, validState, Bool.and_eq_true] at hs; exact hs.2
  have hne : dfaFoldLB (encCounterHalf specL s.L) ≠ 10 := by
    rw [← dfaFoldL_eq_dfaFoldLB]; exact dfaAccMode_ne_dead _ _ _ hacc
  have hne_u : dfaFoldLB (dropLB pos (encCounterHalf specL s.L)) ≠ 10 :=
    dfaFoldLB_dropLB_ne_dead pos hne
  set u := dropLB pos (encCounterHalf specL s.L)
  have h0 : u.head = 0 := by
    rw [← ListBlank.nth_zero, dropLB_nth]
    simpa [sys] using hmatch 0 (by decide)
  have h1 : u.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, dropLB_nth]
    simpa [sys] using hmatch 1 (by decide)
  have h2 : u.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, dropLB_nth]
    simpa [sys] using hmatch 2 (by decide)
  have h3 : u.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ,
      dropLB_nth]
    simpa [sys] using hmatch 3 (by decide)
  apply hne_u
  have hu : u = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> u.tail.tail.tail.tail := by
    calc u = u.head >> u.tail := (listblank_cons_head_tail u).symm
      _ = (0 : Fin 2) >> (u.tail.head >> u.tail.tail) := by rw [h0, listblank_cons_head_tail]
      _ = (0 : Fin 2) >> (0 : Fin 2) >> (u.tail.tail.head >> u.tail.tail.tail) := by
          rw [h1, listblank_cons_head_tail]
      _ = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (u.tail.tail.tail.head >> u.tail.tail.tail.tail) := by
          rw [h2, listblank_cons_head_tail]
      _ = (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> u.tail.tail.tail.tail := by rw [h3]
  rw [hu, dfaFoldLB_cons, dfaFoldLB_cons, dfaFoldLB_cons, dfaFoldLB_cons, dfa_0011_eq_dead]
-- ============================================================================
-- Section 4: Raw TM Multi-Step Lemmas, Inductive Sweeps & `GLCFinalStepDir`
-- ============================================================================

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm cfg 0 = some cfg := rfl

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ :=
  Counter.multiStep_trans target_tm c₁ c₂ c₃ m n h1 h2

private abbrev MsDir (c c' : Cfg (Fin 2) (Fin 6)) (k : ℕ) (d : Dir) : Prop :=
  multiStep target_tm c k = some c' ∧ GLCFinalStepDir target_tm c k d

private theorem msDir_one {c c' : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (hs : step target_tm c = some c') (hd : glcStepMoveDir target_tm c = some d) :
    MsDir c c' 1 d :=
  ⟨by rw [ms_succ, ms_zero]; exact hs, ⟨c, rfl, hd⟩⟩

private theorem msDir_step {c c₁ c₂ : Cfg (Fin 2) (Fin 6)} {k : ℕ} {d : Dir}
    (h1 : multiStep target_tm c k = some c₁)
    (hs : step target_tm c₁ = some c₂)
    (hd : glcStepMoveDir target_tm c₁ = some d) :
    MsDir c c₂ (k + 1) d :=
  ⟨by rw [ms_succ, h1]; exact hs, ⟨c₁, h1, hd⟩⟩

private theorem msDir_trans {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d : Dir}
    (hn : 1 ≤ n)
    (h1 : multiStep target_tm c₁ m = some c₂)
    (h2 : MsDir c₂ c₃ n d) :
    MsDir c₁ c₃ (m + n) d := by
  rcases h2 with ⟨hm2, cp, hprev, hd⟩
  refine ⟨ms_add h1 hm2, cp, ?_, hd⟩
  rw [show m + n - 1 = m + (n - 1) by omega]
  exact ms_add h1 hprev

-- Primitive 1-step rules (`target_tm`)
private theorem step_R (q nq : Fin 6) (b w : Fin 2) (l r : ListBlank (Fin 2))
    (h : target_tm q b = some (some nq, Stmt.write w Dir.right)) :
    step target_tm (l {{q}}> (b >> r)) = some ((w >> l) {{nq}}> r) ∧
    glcStepMoveDir target_tm (l {{q}}> (b >> r)) = some Dir.right := by
  simp [step, glcStepMoveDir, h, ListBlank.head_cons, ListBlank.tail_cons, Tape.move]

private theorem step_R_L (q nq : Fin 6) (b w : Fin 2) (l r : ListBlank (Fin 2))
    (h : target_tm q b = some (some nq, Stmt.write w Dir.left)) :
    step target_tm (l {{q}}> (b >> r)) = some (l <{{nq}} (w >> r)) ∧
    glcStepMoveDir target_tm (l {{q}}> (b >> r)) = some Dir.left := by
  simp [step, glcStepMoveDir, h, ListBlank.head_cons, ListBlank.tail_cons, Tape.move]

private theorem step_L_R (q nq : Fin 6) (b w : Fin 2) (l r : ListBlank (Fin 2))
    (h : target_tm q b = some (some nq, Stmt.write w Dir.right)) :
    step target_tm ((b >> l) <{{q}} r) = some ((w >> l) {{nq}}> r) ∧
    glcStepMoveDir target_tm ((b >> l) <{{q}} r) = some Dir.right := by
  simp [step, glcStepMoveDir, h, ListBlank.head_cons, ListBlank.tail_cons, Tape.move]

private theorem step_L (q nq : Fin 6) (b w : Fin 2) (l r : ListBlank (Fin 2))
    (h : target_tm q b = some (some nq, Stmt.write w Dir.left)) :
    step target_tm ((b >> l) <{{q}} r) = some (l <{{nq}} (w >> r)) ∧
    glcStepMoveDir target_tm ((b >> l) <{{q}} r) = some Dir.left := by
  simp [step, glcStepMoveDir, h, ListBlank.head_cons, ListBlank.tail_cons, Tape.move]

private theorem ms1_R (q nq : Fin 6) (b w : Fin 2) (l r : ListBlank (Fin 2))
    (h : target_tm q b = some (some nq, Stmt.write w Dir.right)) :
    MsDir (l {{q}}> (b >> r)) ((w >> l) {{nq}}> r) 1 Dir.right :=
  let p := step_R q nq b w l r h; msDir_one p.1 p.2

private theorem ms1_R_L (q nq : Fin 6) (b w : Fin 2) (l r : ListBlank (Fin 2))
    (h : target_tm q b = some (some nq, Stmt.write w Dir.left)) :
    MsDir (l {{q}}> (b >> r)) (l <{{nq}} (w >> r)) 1 Dir.left :=
  let p := step_R_L q nq b w l r h; msDir_one p.1 p.2

private theorem ms1_L_R (q nq : Fin 6) (b w : Fin 2) (l r : ListBlank (Fin 2))
    (h : target_tm q b = some (some nq, Stmt.write w Dir.right)) :
    MsDir ((b >> l) <{{q}} r) ((w >> l) {{nq}}> r) 1 Dir.right :=
  let p := step_L_R q nq b w l r h; msDir_one p.1 p.2

private theorem ms1_L (q nq : Fin 6) (b w : Fin 2) (l r : ListBlank (Fin 2))
    (h : target_tm q b = some (some nq, Stmt.write w Dir.left)) :
    MsDir ((b >> l) <{{q}} r) (l <{{nq}} (w >> r)) 1 Dir.left :=
  let p := step_L q nq b w l r h; msDir_one p.1 p.2

-- From `mAR`: `(1 >> L) {{0}}> R`
private theorem raw_mAR_00 (l r : ListBlank (Fin 2)) :
    MsDir (((1 : Fin 2) >> l) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> r))
      (((1 : Fin 2) >> l) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) 3 Dir.left := by
  have s1 := ms1_R 0 1 0 1 ((1 : Fin 2) >> l) ((0 : Fin 2) >> r) rfl
  have s2 := ms1_R_L 1 2 0 1 ((1 : Fin 2) >> (1 : Fin 2) >> l) r rfl
  have s3 := ms1_L 2 1 1 1 ((1 : Fin 2) >> l) ((1 : Fin 2) >> r) rfl
  exact msDir_trans (by decide) (ms_add s1.1 s2.1) s3

private theorem raw_mAR_1 (l r : ListBlank (Fin 2)) :
    MsDir (((1 : Fin 2) >> l) {{0}}> ((1 : Fin 2) >> r))
      (l <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> r)) 2 Dir.left := by
  have s1 := ms1_R_L 0 5 1 0 ((1 : Fin 2) >> l) r rfl
  have s2 := ms1_L 5 3 1 0 l ((0 : Fin 2) >> r) rfl
  exact msDir_trans (by decide) s1.1 s2

private theorem raw_mAR_01 (l r : ListBlank (Fin 2)) :
    MsDir (((1 : Fin 2) >> l) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{0}}> r) 2 Dir.right := by
  have s1 := ms1_R 0 1 0 1 ((1 : Fin 2) >> l) ((1 : Fin 2) >> r) rfl
  have s2 := ms1_R 1 0 1 1 ((1 : Fin 2) >> (1 : Fin 2) >> l) r rfl
  exact msDir_trans (by decide) s1.1 s2

private theorem raw_mAR_011 (l r : ListBlank (Fin 2)) :
    MsDir (((1 : Fin 2) >> l) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> r)) 4 Dir.left :=
  msDir_trans (by decide) (raw_mAR_01 l ((1 : Fin 2) >> r)).1
    (raw_mAR_1 ((1 : Fin 2) >> (1 : Fin 2) >> l) r)

-- From `mBL`: `L <{{1}} R`
private theorem raw_mBL_00 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{1}} r)
      (((0 : Fin 2) >> (0 : Fin 2) >> l) {{4}}> r) 3 Dir.right := by
  have s1 := ms1_L 1 2 0 1 ((0 : Fin 2) >> l) r rfl
  have s2 := ms1_L_R 2 3 0 0 l ((1 : Fin 2) >> r) rfl
  have s3 := ms1_R 3 4 1 0 ((0 : Fin 2) >> l) r rfl
  exact msDir_trans (by decide) (ms_add s1.1 s2.1) s3

private theorem raw_mBL_1 (l r : ListBlank (Fin 2)) :
    MsDir (((1 : Fin 2) >> l) <{{1}} r) (((1 : Fin 2) >> l) {{0}}> r) 1 Dir.right :=
  ms1_L_R 1 0 1 1 l r rfl

private theorem raw_mBL_01 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (1 : Fin 2) >> l) <{{1}} r)
      (l <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) 2 Dir.left := by
  have s1 := ms1_L 1 2 0 1 ((1 : Fin 2) >> l) r rfl
  have s2 := ms1_L 2 1 1 1 l ((1 : Fin 2) >> r) rfl
  exact msDir_trans (by decide) s1.1 s2

private theorem raw_mBL_011 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{1}} r)
      (((1 : Fin 2) >> l) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) 3 Dir.right :=
  msDir_trans (by decide) (raw_mBL_01 ((1 : Fin 2) >> l) r).1
    (raw_mBL_1 l ((1 : Fin 2) >> (1 : Fin 2) >> r))

-- From `mER`: `L {{4}}> R`
private theorem raw_mER_001 (l r : ListBlank (Fin 2)) :
    MsDir (l {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r))
      (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) {{4}}> r) 3 Dir.right := by
  have s1 := ms1_R 4 2 0 1 l ((0 : Fin 2) >> (1 : Fin 2) >> r) rfl
  have s2 := ms1_R 2 3 0 0 ((1 : Fin 2) >> l) ((1 : Fin 2) >> r) rfl
  have s3 := ms1_R 3 4 1 0 ((0 : Fin 2) >> (1 : Fin 2) >> l) r rfl
  exact msDir_trans (by decide) (ms_add s1.1 s2.1) s3

theorem step_mER_R001 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{4}}> ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) (3 * (d + 1)) =
      some (((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l) {{4}}> r) ∧
    GLCFinalStepDir target_tm (l {{4}}> ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r))
      (3 * (d + 1)) Dir.right := by
  induction d generalizing l with
  | zero =>
      rw [Nat.zero_add, Nat.mul_one, pow001_one_lb, pow001_one_lb]
      exact raw_mER_001 l r
  | succ d ih =>
      rw [pow001_succ_lb (d + 1) r, show 3 * (d + 1 + 1) = 3 + 3 * (d + 1) by omega]
      have h1 := raw_mER_001 l ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r)
      have h2 := ih ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l)
      have hpow : (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) =
          (([0, 0, 1] : List (Fin 2)) ^ (d + 1 + 1)) +> l := by
        rw [← pow001_one_lb l, ← append_assoc_lb, ← list_pow_add,
          show d + 1 + 1 = d + 1 + 1 by rfl]
      rw [hpow] at h2
      exact msDir_trans (by omega) h1.1 h2

private theorem raw_mER_000 (l r : ListBlank (Fin 2)) :
    MsDir (l {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r))
      (((1 : Fin 2) >> l) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) 6 Dir.left := by
  have s1 := ms1_R 4 2 0 1 l ((0 : Fin 2) >> (0 : Fin 2) >> r) rfl
  have s2 := ms1_R 2 3 0 0 ((1 : Fin 2) >> l) ((0 : Fin 2) >> r) rfl
  have s3 := ms1_R_L 3 0 0 0 ((0 : Fin 2) >> (1 : Fin 2) >> l) r rfl
  have s4 := ms1_L_R 0 1 0 1 ((1 : Fin 2) >> l) ((0 : Fin 2) >> r) rfl
  have s5 := ms1_R_L 1 2 0 1 ((1 : Fin 2) >> (1 : Fin 2) >> l) r rfl
  have s6 := ms1_L 2 1 1 1 ((1 : Fin 2) >> l) ((1 : Fin 2) >> r) rfl
  exact msDir_trans (by decide)
    (ms_add (ms_add (ms_add (ms_add s1.1 s2.1) s3.1) s4.1) s5.1) s6

private theorem raw_mER_01 (l r : ListBlank (Fin 2)) :
    MsDir (l {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> l) <{{1}} ((1 : Fin 2) >> r)) 2 Dir.left := by
  have s1 := ms1_R 4 2 0 1 l ((1 : Fin 2) >> r) rfl
  have s2 := ms1_R_L 2 1 1 1 ((1 : Fin 2) >> l) r rfl
  exact msDir_trans (by decide) s1.1 s2

private theorem raw_mER_10 (l r : ListBlank (Fin 2)) :
    MsDir (l {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> r))
      (l <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) 3 Dir.left := by
  have s1 := ms1_R 4 1 1 1 l ((0 : Fin 2) >> r) rfl
  have s2 := ms1_R_L 1 2 0 1 ((1 : Fin 2) >> l) r rfl
  have s3 := ms1_L 2 1 1 1 l ((1 : Fin 2) >> r) rfl
  exact msDir_trans (by decide) (ms_add s1.1 s2.1) s3

private theorem raw_mER_11 (l r : ListBlank (Fin 2)) :
    MsDir (l {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> (1 : Fin 2) >> l) {{0}}> r) 2 Dir.right := by
  have s1 := ms1_R 4 1 1 1 l ((1 : Fin 2) >> r) rfl
  have s2 := ms1_R 1 0 1 1 ((1 : Fin 2) >> l) r rfl
  exact msDir_trans (by decide) s1.1 s2

private theorem raw_mER_111 (l r : ListBlank (Fin 2)) :
    MsDir (l {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r))
      (((1 : Fin 2) >> l) <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> r)) 4 Dir.left :=
  msDir_trans (by decide) (raw_mER_11 l ((1 : Fin 2) >> r)).1 (raw_mAR_1 ((1 : Fin 2) >> l) r)

-- From `mDL`: `L <{{3}} R`
private theorem raw_mDL_1 (l r : ListBlank (Fin 2)) :
    MsDir (((1 : Fin 2) >> l) <{{3}} r) (((0 : Fin 2) >> l) {{4}}> r) 1 Dir.right :=
  ms1_L_R 3 4 1 0 l r rfl

private theorem raw_mDL_00 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{3}} r)
      (l <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> r)) 4 Dir.left := by
  have s1 := ms1_L 3 0 0 0 ((0 : Fin 2) >> l) r rfl
  have s2 := ms1_L_R 0 1 0 1 l ((0 : Fin 2) >> r) rfl
  have s3 := ms1_R_L 1 2 0 1 ((1 : Fin 2) >> l) r rfl
  have s4 := ms1_L 2 1 1 1 l ((1 : Fin 2) >> r) rfl
  exact msDir_trans (by decide) (ms_add (ms_add s1.1 s2.1) s3.1) s4

private theorem raw_mDL_0000 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{3}} r)
      (((0 : Fin 2) >> (0 : Fin 2) >> l) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) 7 Dir.right :=
  msDir_trans (by decide) (raw_mDL_00 ((0 : Fin 2) >> (0 : Fin 2) >> l) r).1
    (raw_mBL_00 l ((1 : Fin 2) >> (1 : Fin 2) >> r))

private theorem raw_mDL_000100 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{3}} r)
      (((0 : Fin 2) >> (0 : Fin 2) >> l) {{4}}>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)) 9 Dir.right :=
  msDir_trans (by decide)
    (ms_add (raw_mDL_00 ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) r).1
      (raw_mBL_01 ((0 : Fin 2) >> (0 : Fin 2) >> l) ((1 : Fin 2) >> (1 : Fin 2) >> r)).1)
    (raw_mBL_00 l ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r))

private theorem raw_mDL_001 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r)
      (l <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)) 7 Dir.left :=
  msDir_trans (by decide)
    (ms_add (raw_mDL_00 ((1 : Fin 2) >> l) r).1
      (raw_mBL_1 l ((1 : Fin 2) >> (1 : Fin 2) >> r)).1)
    (raw_mAR_1 l ((1 : Fin 2) >> r))

theorem step_mDL_L001 (d : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm ((((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l) <{{3}} r)) (7 * (d + 1)) =
      some (l <{{3}} ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> r)) ∧
    GLCFinalStepDir target_tm ((((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l) <{{3}} r))
      (7 * (d + 1)) Dir.left := by
  induction d generalizing r with
  | zero =>
      rw [Nat.zero_add, Nat.mul_one, pow001_one_lb, pow001_one_lb]
      exact raw_mDL_001 l r
  | succ d ih =>
      rw [pow001_succ_lb (d + 1) l, show 7 * (d + 1 + 1) = 7 + 7 * (d + 1) by omega]
      have h1 := raw_mDL_001 ((([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> l) r
      have h2 := ih ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r)
      have hpow : (([0, 0, 1] : List (Fin 2)) ^ (d + 1)) +>
          ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r) =
          (([0, 0, 1] : List (Fin 2)) ^ (d + 1 + 1)) +> r := by
        rw [← pow001_one_lb r, ← append_assoc_lb, ← list_pow_add]
      rw [hpow] at h2
      exact msDir_trans (by omega) h1.1 h2

private theorem raw_mDL_01_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h,
      multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{3}} r) 2 = some cfg_h ∧
      (step target_tm cfg_h).isNone := by
  have s1 := ms1_L 3 0 0 0 ((1 : Fin 2) >> (0 : Fin 2) >> l) r rfl
  have s2 := ms1_L 0 5 1 0 ((0 : Fin 2) >> l) ((0 : Fin 2) >> r) rfl
  refine ⟨((0 : Fin 2) >> l) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> r), ms_add s1.1 s2.1, ?_⟩
  simp [step, target_tm, ListBlank.head_cons]

private theorem raw_mDL_011 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r)
      (l <{{3}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) 3 Dir.left := by
  have s1 := ms1_L 3 0 0 0 ((1 : Fin 2) >> (1 : Fin 2) >> l) r rfl
  have s2 := ms1_L 0 5 1 0 ((1 : Fin 2) >> l) ((0 : Fin 2) >> r) rfl
  have s3 := ms1_L 5 3 1 0 l ((0 : Fin 2) >> (0 : Fin 2) >> r) rfl
  exact msDir_trans (by decide) (ms_add s1.1 s2.1) s3

private theorem raw_mDL_0111 (l r : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} r)
      (((0 : Fin 2) >> l) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r)) 4 Dir.right :=
  msDir_trans (by decide) (raw_mDL_011 ((1 : Fin 2) >> l) r).1
    (raw_mDL_1 l ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r))

private theorem raw_mDL_0111_nil (l : ListBlank (Fin 2)) :
    MsDir (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{3}} default)
      (((1 : Fin 2) >> (0 : Fin 2) >> l) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> default))
      11 Dir.right := by
  have h1 := (raw_mDL_0111 l default).1
  have h2 := (raw_mER_000 ((0 : Fin 2) >> l) default).1
  have h3 := raw_mBL_1 ((0 : Fin 2) >> l) ((1 : Fin 2) >> (1 : Fin 2) >> default)
  exact msDir_trans (by decide) (ms_add h1 h2) h3
-- ============================================================================
-- Section 5a: Bit-Length (`sbl`) & `CounterHalfUpdate` Combinators
-- ============================================================================

private theorem recLenL_L001 (d : ℕ) : recordBitLen specL (.L001, d) = 3 * (d + 1) := by
  simp only [recordBitLen, evalCounterRecord, specL, List.nil_append, List.append_nil, Nat.one_mul]
  induction d with
  | zero => rfl
  | succ d ih => rw [list_pow_succ, List.length_append, ih]; simp; omega

private theorem recLenL_L0 (d : ℕ) : recordBitLen specL (.L0, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specL, List.nil_append, List.append_nil, Nat.one_mul]
  induction d with
  | zero => rfl
  | succ d ih => rw [list_pow_succ, List.length_append, ih]; simp; omega

private theorem recLenL_L1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specL, List.nil_append, List.append_nil, Nat.one_mul]
  induction d with
  | zero => rfl
  | succ d ih => rw [list_pow_succ, List.length_append, ih]; simp; omega

private theorem recLenR_R001 (d : ℕ) : recordBitLen specR (.R001, d) = 3 * (d + 1) := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil, Nat.one_mul]
  induction d with
  | zero => rfl
  | succ d ih => rw [list_pow_succ, List.length_append, ih]; simp; omega

private theorem recLenR_R0 (d : ℕ) : recordBitLen specR (.R0, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil, Nat.one_mul]
  induction d with
  | zero => rfl
  | succ d ih => rw [list_pow_succ, List.length_append, ih]; simp; omega

private theorem recLenR_R1 (d : ℕ) : recordBitLen specR (.R1, d) = d + 1 := by
  simp only [recordBitLen, evalCounterRecord, specR, List.nil_append, List.append_nil, Nat.one_mul]
  induction d with
  | zero => rfl
  | succ d ih => rw [list_pow_succ, List.length_append, ih]; simp; omega

private theorem sbl_append {Γ Tok : Type*} (spec : CounterRecordSpec Γ Tok)
    (u v : List (Tok × ℕ)) :
    stackRecordBitLen spec (u ++ v) = stackRecordBitLen spec u + stackRecordBitLen spec v := by
  induction u with
  | nil => simp [stackRecordBitLen]
  | cons r u ih => simp [stackRecordBitLen, ih, Nat.add_assoc]

private theorem sblL_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (push1L k L) = stackRecordBitLen specL L + (k + 1) := by
  cases L with
  | nil => simp [push1L, stackRecordBitLen, recLenL_L1]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t <;> simp [push1L, stackRecordBitLen, recLenL_L1] <;> omega

private theorem sblR_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (push1R k R) = stackRecordBitLen specR R + (k + 1) := by
  cases R with
  | nil => simp [push1R, stackRecordBitLen, recLenR_R1]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t <;> simp [push1R, stackRecordBitLen, recLenR_R1] <;> omega

private theorem sblL_push001L (k : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (push001L k L) = stackRecordBitLen specL L + 3 * (k + 1) := by
  cases L with
  | nil => simp [push001L, stackRecordBitLen, recLenL_L001]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t <;> simp [push001L, stackRecordBitLen, recLenL_L001] <;> omega

private theorem sblR_push001R (k : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (push001R k R) = stackRecordBitLen specR R + 3 * (k + 1) := by
  cases R with
  | nil => simp [push001R, stackRecordBitLen, recLenR_R001]
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t <;> simp [push001R, stackRecordBitLen, recLenR_R001] <;> omega

private theorem sblL_decTokL_L1 (d : ℕ) (rest : List (TokL × ℕ)) :
    stackRecordBitLen specL (decTokL .L1 d rest) + 1 =
      stackRecordBitLen specL ((.L1, d) :: rest) := by
  cases d <;> simp [decTokL, stackRecordBitLen, recLenL_L1] <;> omega

private theorem sblR_decTokR_R1 (d : ℕ) (rest : List (TokR × ℕ)) :
    stackRecordBitLen specR (decTokR .R1 d rest) + 1 =
      stackRecordBitLen specR ((.R1, d) :: rest) := by
  cases d <;> simp [decTokR, stackRecordBitLen, recLenR_R1] <;> omega

private theorem sblR_decTokR_R0 (d : ℕ) (rest : List (TokR × ℕ)) :
    stackRecordBitLen specR (decTokR .R0 d rest) + 1 =
      stackRecordBitLen specR ((.R0, d) :: rest) := by
  cases d <;> simp [decTokR, stackRecordBitLen, recLenR_R0] <;> omega

private theorem sblR_decTokR_R001 (d : ℕ) (rest : List (TokR × ℕ)) :
    stackRecordBitLen specR (decTokR .R001 d rest) + 3 =
      stackRecordBitLen specR ((.R001, d) :: rest) := by
  cases d <;> simp [decTokR, stackRecordBitLen, recLenR_R001] <;> omega

private theorem sblL_push0L_ne_nil {L : List (TokL × ℕ)} (h : validL L = true) (hne : L ≠ []) :
    stackRecordBitLen specL (push0L L) = stackRecordBitLen specL L + 1 := by
  cases L with
  | nil => exact absurd rfl hne
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => simp [push0L, stackRecordBitLen, recLenL_L0]; omega
      | L001 => simp [push0L, stackRecordBitLen, recLenL_L0]; omega
      | L0 =>
          cases rs with
          | nil => simp [validL] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | L0 => simp [validL] at h
              | L001 => simp [push0L, stackRecordBitLen, recLenL_L0]; omega
              | L1 =>
                  simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      simp [push0L, sblL_push001L, stackRecordBitLen, recLenL_L0, recLenL_L1]
                      omega
                  | succ d₂' =>
                      simp [push0L, stackRecordBitLen, recLenL_L0, recLenL_L1, recLenL_L001]
                      omega

private theorem sblR_push00R_ne_nil {R : List (TokR × ℕ)} (h : validR R = true) (hne : R ≠ []) :
    stackRecordBitLen specR (push00R R) = stackRecordBitLen specR R + 2 := by
  cases R with
  | nil => exact absurd rfl hne
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 => simp [push00R, stackRecordBitLen, recLenR_R0]; omega
      | R1 =>
          cases d with
          | zero => simp [push00R, sblR_push001R, stackRecordBitLen, recLenR_R1]; omega
          | succ d' => simp [push00R, stackRecordBitLen, recLenR_R001, recLenR_R1]; omega
      | R0 =>
          cases rs with
          | nil => simp [validR] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at h
              | R001 => simp [push00R, stackRecordBitLen, recLenR_R0]; omega
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      simp [push00R, sblR_push001R, stackRecordBitLen, recLenR_R0, recLenR_R1]
                      omega
                  | succ d₂' =>
                      simp [push00R, stackRecordBitLen, recLenR_R0, recLenR_R001, recLenR_R1]
                      omega

private theorem sblR_push000R_ne_nil {R : List (TokR × ℕ)} (h : validR R = true) (hne : R ≠ []) :
    stackRecordBitLen specR (push000R R) = stackRecordBitLen specR R + 3 := by
  cases R with
  | nil => exact absurd rfl hne
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 => simp [push000R, stackRecordBitLen, recLenR_R0]; omega
      | R1 =>
          cases d with
          | zero => simp [push000R, sblR_push001R, stackRecordBitLen, recLenR_R0, recLenR_R1]; omega
          | succ d' => simp [push000R, stackRecordBitLen, recLenR_R0, recLenR_R001, recLenR_R1]; omega
      | R0 =>
          cases rs with
          | nil => simp [validR] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at h
              | R001 => simp [push000R, stackRecordBitLen, recLenR_R0]; omega
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      simp [push000R, sblR_push001R, stackRecordBitLen, recLenR_R0, recLenR_R1]
                      omega
                  | succ d₂' =>
                      simp [push000R, stackRecordBitLen, recLenR_R0, recLenR_R001, recLenR_R1]
                      omega

-- Algebraic `CounterHalfUpdate` combinators
private theorem chu_caseA {Γ Tok : Type*} (spec : CounterRecordSpec Γ Tok)
    (u v rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) (v ++ rest)
      (stackRecordBitLen spec u) (stackRecordBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem chu_id {Γ Tok : Type*} (spec : CounterRecordSpec Γ Tok) (xs : List (Tok × ℕ)) :
    CounterHalfUpdate spec xs xs 0 0 false :=
  chu_caseA spec [] [] xs

private theorem chu_prepend_u {Γ Tok : Type*} {spec : CounterRecordSpec Γ Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (u₀ : List (Tok × ℕ))
    (h : CounterHalfUpdate spec xs xs' rd wr p) :
    CounterHalfUpdate spec (u₀ ++ xs) xs' (stackRecordBitLen spec u₀ + rd) wr p := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, rfl, rfl, rfl⟩
  · exact Or.inl ⟨u₀ ++ u, v, rest, (List.append_assoc _ _ _).symm, rfl, (sbl_append spec u₀ u).symm, rfl, rfl⟩
  · exact Or.inr ⟨u₀ ++ u, v, t, d, d', rest, (List.append_assoc _ _ _).symm, rfl, hs,
      by rw [sbl_append, Nat.add_assoc], rfl, rfl⟩

private theorem chu_prepend_v {Γ Tok : Type*} {spec : CounterRecordSpec Γ Tok}
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (v₀ : List (Tok × ℕ))
    (h : CounterHalfUpdate spec xs xs' rd wr p) :
    CounterHalfUpdate spec xs (v₀ ++ xs') rd (stackRecordBitLen spec v₀ + wr) p := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, rfl, rfl, rfl⟩
  · exact Or.inl ⟨u, v₀ ++ v, rest, rfl, (List.append_assoc _ _ _).symm, rfl, (sbl_append spec v₀ v).symm, rfl⟩
  · exact Or.inr ⟨u, v₀ ++ v, t, d, d', rest, rfl, (List.append_assoc _ _ _).symm, hs,
      rfl, by rw [sbl_append, Nat.add_assoc], rfl⟩
-- ============================================================================
-- Section 5b: `CounterHalfUpdate` Push/Pop Lemmas & Master `StrictCounterProgress`
-- ============================================================================

private theorem chuL_push1L (k : ℕ) (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (push1L k L) 0 (k + 1) false := by
  cases L with
  | nil =>
      simpa [push1L, stackRecordBitLen, recLenL_L1] using
        chu_caseA specL [] [(.L1, k)] []
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          refine Or.inr ⟨[], [], .L1, d, d + k + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [stackRecordBitLen, specL]; omega
          · simp [stackRecordBitLen, specL]; omega
          · simp; omega
      | L001 =>
          simpa [push1L, stackRecordBitLen, recLenL_L1] using
            chu_caseA specL [] [(.L1, k)] ((.L001, d) :: rs)
      | L0 =>
          simpa [push1L, stackRecordBitLen, recLenL_L1] using
            chu_caseA specL [] [(.L1, k)] ((.L0, d) :: rs)

private theorem chuR_push1R (k : ℕ) (R : List (TokR × ℕ)) :
    CounterHalfUpdate specR R (push1R k R) 0 (k + 1) false := by
  cases R with
  | nil =>
      simpa [push1R, stackRecordBitLen, recLenR_R1] using
        chu_caseA specR [] [(.R1, k)] []
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          refine Or.inr ⟨[], [], .R1, d, d + k + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [stackRecordBitLen, specR]; omega
          · simp [stackRecordBitLen, specR]; omega
          · simp; omega
      | R001 =>
          simpa [push1R, stackRecordBitLen, recLenR_R1] using
            chu_caseA specR [] [(.R1, k)] ((.R001, d) :: rs)
      | R0 =>
          simpa [push1R, stackRecordBitLen, recLenR_R1] using
            chu_caseA specR [] [(.R1, k)] ((.R0, d) :: rs)

private theorem chuL_push001L (k : ℕ) (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (push001L k L) 0 (3 * (k + 1)) false := by
  cases L with
  | nil =>
      simpa [push001L, stackRecordBitLen, recLenL_L001] using
        chu_caseA specL [] [(.L001, k)] []
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L001 =>
          refine Or.inr ⟨[], [], .L001, d, d + k + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [stackRecordBitLen, specL]; omega
          · simp [stackRecordBitLen, specL]; omega
          · simp; omega
      | L1 =>
          simpa [push001L, stackRecordBitLen, recLenL_L001] using
            chu_caseA specL [] [(.L001, k)] ((.L1, d) :: rs)
      | L0 =>
          simpa [push001L, stackRecordBitLen, recLenL_L001] using
            chu_caseA specL [] [(.L001, k)] ((.L0, d) :: rs)

private theorem chuR_push001R (k : ℕ) (R : List (TokR × ℕ)) :
    CounterHalfUpdate specR R (push001R k R) 0 (3 * (k + 1)) false := by
  cases R with
  | nil =>
      simpa [push001R, stackRecordBitLen, recLenR_R001] using
        chu_caseA specR [] [(.R001, k)] []
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 =>
          refine Or.inr ⟨[], [], .R001, d, d + k + 1, rs, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp [stackRecordBitLen, specR]; omega
          · simp [stackRecordBitLen, specR]; omega
          · simp; omega
      | R1 =>
          simpa [push001R, stackRecordBitLen, recLenR_R001] using
            chu_caseA specR [] [(.R001, k)] ((.R1, d) :: rs)
      | R0 =>
          simpa [push001R, stackRecordBitLen, recLenR_R001] using
            chu_caseA specR [] [(.R001, k)] ((.R0, d) :: rs)

private theorem chuL_push0L {L : List (TokL × ℕ)} (h : validL L = true) :
    ∃ rd wr p, CounterHalfUpdate specL L (push0L L) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧ (p = true → L ≠ []) := by
  cases L with
  | nil => exact ⟨0, 0, false, chu_id specL [], by decide, by decide, fun hf => by cases hf⟩
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          exact ⟨0, 1, false,
            (by simpa [push0L, stackRecordBitLen, recLenL_L0] using
              chu_caseA specL [] [(.L0, 0)] ((.L1, d) :: rs)),
            by decide, by decide, fun hf => by cases hf⟩
      | L001 =>
          exact ⟨0, 1, false,
            (by simpa [push0L, stackRecordBitLen, recLenL_L0] using
              chu_caseA specL [] [(.L0, 0)] ((.L001, d) :: rs)),
            by decide, by decide, fun hf => by cases hf⟩
      | L0 =>
          cases rs with
          | nil => simp [validL] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | L0 => simp [validL] at h
              | L001 =>
                  refine ⟨0, 1, false, ?_, by decide, by decide, fun hf => by cases hf⟩
                  refine Or.inr ⟨[], [], .L0, d, d + 1, (.L001, d₂) :: rr, rfl, rfl, by decide, ?_, ?_, ?_⟩
                  · simp [stackRecordBitLen, specL]
                  · simp [stackRecordBitLen, specL]
                  · simp
              | L1 =>
                  simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      have h0 := chu_prepend_u [(.L0, 0), (.L1, 0)] (chuL_push001L 0 rr)
                      refine ⟨2, 3, false, ?_, by decide, by decide, fun hf => by cases hf⟩
                      simpa [push0L, stackRecordBitLen, recLenL_L0, recLenL_L1] using h0
                  | succ d₂' =>
                      refine ⟨2, 3, decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1), ?_, by decide, by decide,
                        fun _ => List.cons_ne_nil _ _⟩
                      refine Or.inr ⟨[(.L0, 0)], [(.L001, 0)], .L1, d₂' + 1, d₂', rr, rfl, rfl,
                        by decide, ?_, ?_, rfl⟩
                      · simp only [stackRecordBitLen, recLenL_L0]; simp [specL]
                      · simp only [stackRecordBitLen, recLenL_L001]; simp [specL]

private theorem chuR_push00R {R : List (TokR × ℕ)} (h : validR R = true) :
    ∃ rd wr p, CounterHalfUpdate specR R (push00R R) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 4 ∧ (p = true → R ≠ []) := by
  cases R with
  | nil => exact ⟨0, 0, false, chu_id specR [], by decide, by decide, fun hf => by cases hf⟩
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 =>
          exact ⟨0, 2, false,
            (by simpa [push00R, stackRecordBitLen, recLenR_R0] using
              chu_caseA specR [] [(.R0, 1)] ((.R001, d) :: rs)),
            by decide, by decide, fun hf => by cases hf⟩
      | R1 =>
          cases d with
          | zero =>
              have h0 := chu_prepend_u [(.R1, 0)] (chuR_push001R 0 rs)
              exact ⟨1, 3, false,
                (by simpa [push00R, stackRecordBitLen, recLenR_R1] using h0),
                by decide, by decide, fun hf => by cases hf⟩
          | succ d' =>
              refine ⟨1, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by decide, by decide,
                fun _ => List.cons_ne_nil _ _⟩
              refine Or.inr ⟨[], [(.R001, 0)], .R1, d' + 1, d', rs, rfl, rfl, by decide, ?_, ?_, rfl⟩
              · simp [stackRecordBitLen, specR]
              · simp only [stackRecordBitLen, recLenR_R001]; simp [specR]
      | R0 =>
          cases rs with
          | nil => simp [validR] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at h
              | R001 =>
                  refine ⟨0, 2, false, ?_, by decide, by decide, fun hf => by cases hf⟩
                  refine Or.inr ⟨[], [], .R0, d, d + 2, (.R001, d₂) :: rr, rfl, rfl, by decide, ?_, ?_, ?_⟩
                  · simp [stackRecordBitLen, specR]
                  · simp [stackRecordBitLen, specR]
                  · simp
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      have h0 := chu_prepend_v [(.R0, 0)] (chu_prepend_u [(.R0, 0), (.R1, 0)] (chuR_push001R 0 rr))
                      exact ⟨2, 4, false,
                        (by simpa [push00R, stackRecordBitLen, recLenR_R0, recLenR_R1] using h0),
                        by decide, by decide, fun hf => by cases hf⟩
                  | succ d₂' =>
                      refine ⟨2, 4, decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1), ?_, by decide, by decide,
                        fun _ => List.cons_ne_nil _ _⟩
                      refine Or.inr ⟨[(.R0, 0)], [(.R0, 0), (.R001, 0)], .R1, d₂' + 1, d₂', rr, rfl, rfl,
                        by decide, ?_, ?_, rfl⟩
                      · simp only [stackRecordBitLen, recLenR_R0]; simp [specR]
                      · simp only [stackRecordBitLen, recLenR_R0, recLenR_R001]; simp [specR]

private theorem chuR_push000R {R : List (TokR × ℕ)} (h : validR R = true) :
    ∃ rd wr p, CounterHalfUpdate specR R (push000R R) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 5 ∧ (p = true → R ≠ []) := by
  cases R with
  | nil => exact ⟨0, 0, false, chu_id specR [], by decide, by decide, fun hf => by cases hf⟩
  | cons r rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 =>
          exact ⟨0, 3, false,
            (by simpa [push000R, stackRecordBitLen, recLenR_R0] using
              chu_caseA specR [] [(.R0, 2)] ((.R001, d) :: rs)),
            by decide, by decide, fun hf => by cases hf⟩
      | R1 =>
          cases d with
          | zero =>
              have h0 := chu_prepend_v [(.R0, 0)] (chu_prepend_u [(.R1, 0)] (chuR_push001R 0 rs))
              exact ⟨1, 4, false,
                (by simpa [push000R, stackRecordBitLen, recLenR_R0, recLenR_R1] using h0),
                by decide, by decide, fun hf => by cases hf⟩
          | succ d' =>
              refine ⟨1, 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by decide, by decide,
                fun _ => List.cons_ne_nil _ _⟩
              refine Or.inr ⟨[], [(.R0, 0), (.R001, 0)], .R1, d' + 1, d', rs, rfl, rfl, by decide, ?_, ?_, rfl⟩
              · simp [stackRecordBitLen, specR]
              · simp only [stackRecordBitLen, recLenR_R0, recLenR_R001]; simp [specR]
      | R0 =>
          cases rs with
          | nil => simp [validR] at h
          | cons r₂ rr =>
              rcases r₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | R0 => simp [validR] at h
              | R001 =>
                  refine ⟨0, 3, false, ?_, by decide, by decide, fun hf => by cases hf⟩
                  refine Or.inr ⟨[], [], .R0, d, d + 3, (.R001, d₂) :: rr, rfl, rfl, by decide, ?_, ?_, ?_⟩
                  · simp [stackRecordBitLen, specR]
                  · simp [stackRecordBitLen, specR]
                  · simp
              | R1 =>
                  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
                  rcases h with ⟨rfl, _⟩
                  cases d₂ with
                  | zero =>
                      have h0 := chu_prepend_v [(.R0, 1)] (chu_prepend_u [(.R0, 0), (.R1, 0)] (chuR_push001R 0 rr))
                      exact ⟨2, 5, false,
                        (by simpa [push000R, stackRecordBitLen, recLenR_R0, recLenR_R1] using h0),
                        by decide, by decide, fun hf => by cases hf⟩
                  | succ d₂' =>
                      refine ⟨2, 5, decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1), ?_, by decide, by decide,
                        fun _ => List.cons_ne_nil _ _⟩
                      refine Or.inr ⟨[(.R0, 0)], [(.R0, 1), (.R001, 0)], .R1, d₂' + 1, d₂', rr, rfl, rfl,
                        by decide, ?_, ?_, rfl⟩
                      · simp only [stackRecordBitLen, recLenR_R0]; simp [specR]
                      · simp only [stackRecordBitLen, recLenR_R0, recLenR_R001]; simp [specR]
-- ============================================================================
-- Section 5c: Compound `CounterHalfUpdate` Lemmas, Cushions & `close_arm`
-- ============================================================================

private theorem chuL_decTokL_L1 (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ p, CounterHalfUpdate specL ((.L1, d) :: rest) (decTokL .L1 d rest) 1 0 p := by
  cases d with
  | zero =>
      refine ⟨false, ?_⟩
      simpa [decTokL, stackRecordBitLen, recLenL_L1] using chu_caseA specL [(.L1, 0)] [] rest
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [], .L1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specL]
      · simp [stackRecordBitLen, specL]

private theorem chuR_decTokR_R1 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ p, CounterHalfUpdate specR ((.R1, d) :: rest) (decTokR .R1 d rest) 1 0 p := by
  cases d with
  | zero =>
      refine ⟨false, ?_⟩
      simpa [decTokR, stackRecordBitLen, recLenR_R1] using chu_caseA specR [(.R1, 0)] [] rest
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [], .R1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specR]
      · simp [stackRecordBitLen, specR]

private theorem chuR_decTokR_R0 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ p, CounterHalfUpdate specR ((.R0, d) :: rest) (decTokR .R0 d rest) 1 0 p := by
  cases d with
  | zero =>
      refine ⟨false, ?_⟩
      simpa [decTokR, stackRecordBitLen, recLenR_R0] using chu_caseA specR [(.R0, 0)] [] rest
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [], .R0, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specR]
      · simp [stackRecordBitLen, specR]

private theorem chuR_decTokR_R001 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ p, CounterHalfUpdate specR ((.R001, d) :: rest) (decTokR .R001 d rest) 3 0 p := by
  cases d with
  | zero =>
      refine ⟨false, ?_⟩
      simpa [decTokR, stackRecordBitLen, recLenR_R001] using chu_caseA specR [(.R001, 0)] [] rest
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [], .R001, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specR]
      · simp [stackRecordBitLen, specR]

private theorem chuR_push1R_decTokR_R001 (k d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ p, CounterHalfUpdate specR ((.R001, d) :: rest)
      (push1R k (decTokR .R001 d rest)) 3 (k + 1) p := by
  cases d with
  | zero =>
      refine ⟨false, ?_⟩
      simpa [decTokR, stackRecordBitLen, recLenR_R001] using
        chu_prepend_u [(.R001, 0)] (chuR_push1R k rest)
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [(.R1, k)], .R001, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specR]
      · simp only [stackRecordBitLen, recLenR_R1]; simp [specR]

private theorem chuR_push1R_decTokR_R0 (k d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ p, CounterHalfUpdate specR ((.R0, d) :: rest)
      (push1R k (decTokR .R0 d rest)) 1 (k + 1) p := by
  cases d with
  | zero =>
      refine ⟨false, ?_⟩
      simpa [decTokR, stackRecordBitLen, recLenR_R0] using
        chu_prepend_u [(.R0, 0)] (chuR_push1R k rest)
  | succ d' =>
      refine ⟨decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        Or.inr ⟨[], [(.R1, k)], .R0, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩⟩
      · simp [stackRecordBitLen, specR]
      · simp only [stackRecordBitLen, recLenR_R1]; simp [specR]

private theorem chuR_push1R_decTokR_R1 (k d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr, CounterHalfUpdate specR ((.R1, d) :: rest)
      (push1R k (decTokR .R1 d rest)) rd wr false ∧ rd ≤ 1 ∧ wr ≤ k + 1 := by
  cases d with
  | zero =>
      refine ⟨1, k + 1, ?_, le_refl _, le_refl _⟩
      simpa [decTokR, stackRecordBitLen, recLenR_R1] using
        chu_prepend_u [(.R1, 0)] (chuR_push1R k rest)
  | succ d' =>
      refine ⟨0, k, Or.inr ⟨[], [], .R1, d' + 1, d' + k + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega⟩
      · simp [stackRecordBitLen, specR]
      · simp [stackRecordBitLen, specR]
      · simp

private theorem chuR_push00R_decTokR_R1 {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R1, d) :: rest) = true) :
    ∃ rd wr p, CounterHalfUpdate specR ((.R1, d) :: rest) (push00R (decTokR .R1 d rest)) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 4 ∧ (p = true → decTokR .R1 d rest ≠ []) := by
  cases d with
  | zero =>
      obtain ⟨rd, wr, p, hchu, hrd, hwr, hp⟩ := chuR_push00R (validR_tail h)
      refine ⟨1 + rd, wr, p, ?_, by omega, hwr, hp⟩
      simpa [decTokR, stackRecordBitLen, recLenR_R1] using chu_prepend_u [(.R1, 0)] hchu
  | succ d' =>
      cases d' with
      | zero =>
          have h0 := chu_prepend_u [(.R1, 1)] (chuR_push001R 0 rest)
          exact ⟨2, 3, false,
            (by simpa [decTokR, push00R, stackRecordBitLen, recLenR_R1] using h0),
            by decide, by decide, fun hf => by cases hf⟩
      | succ d'' =>
          refine ⟨2, 3, decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2), ?_, by decide, by decide,
            fun _ => List.cons_ne_nil _ _⟩
          refine Or.inr ⟨[], [(.R001, 0)], .R1, d'' + 2, d'', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩
          · simp [stackRecordBitLen, specR]
          · simp only [stackRecordBitLen, recLenR_R001]; simp [specR]

private theorem chuL_push0L_decTokL_L1 {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L1, d) :: rest) = true) :
    ∃ rd wr p, CounterHalfUpdate specL ((.L1, d) :: rest) (push0L (decTokL .L1 d rest)) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 3 ∧ (p = true → decTokL .L1 d rest ≠ []) := by
  cases d with
  | zero =>
      obtain ⟨rd, wr, p, hchu, hrd, hwr, hp⟩ := chuL_push0L (validL_tail h)
      refine ⟨1 + rd, wr, p, ?_, by omega, hwr, hp⟩
      simpa [decTokL, stackRecordBitLen, recLenL_L1] using chu_prepend_u [(.L1, 0)] hchu
  | succ d' =>
      refine ⟨1, 1, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by decide, by decide,
        fun _ => List.cons_ne_nil _ _⟩
      refine Or.inr ⟨[], [(.L0, 0)], .L1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩
      · simp [stackRecordBitLen, specL]
      · simp only [stackRecordBitLen, recLenL_L0]; simp [specL]

-- Exact cushion lengths (`modePfxL .mAR = [1]`, ALL others `[]`)
private theorem cL_mAR (L : List (TokL × ℕ)) : glcEffCushionLen (modePfxL .mAR) L = 1 := by
  cases L <;> rfl
private theorem cL_mBL (L : List (TokL × ℕ)) : glcEffCushionLen (modePfxL .mBL) L = 0 := rfl
private theorem cL_mDL (L : List (TokL × ℕ)) : glcEffCushionLen (modePfxL .mDL) L = 0 := rfl
private theorem cL_mER (L : List (TokL × ℕ)) : glcEffCushionLen (modePfxL .mER) L = 0 := rfl
private theorem cR_any (m : ListCounterMode) (R : List (TokR × ℕ)) :
    glcEffCushionLen (modePfxR m) R = 0 := rfl

-- Master `StrictCounterProgress` constructors
private theorem scp_same_R {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    (hk : 1 ≤ k)
    (h1 : modeIsRight s.mode = true)
    (h2 : modeIsRight s'.mode = true)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16)
    (hwr : wrL + wrR ≤ k + 16)
    (hmonoL : s'.L = [] ∨
      glcEffCushionLen (modePfxL s.mode) s.L + stackRecordBitLen specL s.L ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + stackRecordBitLen specL s'.L) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; cases h.1.1
  · intro _; rw [h1]; exact ⟨hmonoL, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro _ hf; rw [h2] at hf; cases hf
  · intro hf _; rw [h1] at hf; cases hf

private theorem scp_same_L {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    {pR : Bool}
    (hk : 1 ≤ k)
    (h1 : modeIsRight s.mode = false)
    (h2 : modeIsRight s'.mode = false)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16)
    (hwr : wrL + wrR ≤ k + 16)
    (hpR : pR = true →
      glcEffCushionLen (modePfxR s.mode) s.R + stackRecordBitLen specR s.R <
        glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R)
    (hmonoR : s'.R = [] ∨
      glcEffCushionLen (modePfxR s.mode) s.R + stackRecordBitLen specR s.R ≤
        glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; cases h.1.1
  · intro _; rw [h1]; exact ⟨hmonoR, rfl⟩
  · intro h; cases h
  · intro hp; left; exact hpR hp
  · intro ht _; rw [h1] at ht; cases ht
  · intro _ ht; rw [h2] at ht; cases ht

private theorem scp_flip_RL {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    {pR : Bool}
    (hk : 1 ≤ k)
    (h1 : modeIsRight s.mode = true)
    (h2 : modeIsRight s'.mode = false)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16)
    (hwr : wrL + wrR ≤ k + 16)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.left)
    (hpR : pR = true →
      glcEffCushionLen (modePfxL s.mode) s.L + glcEffCushionLen (modePfxR s.mode) s.R +
          stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
          stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; cases h.1.1
  · intro heq; rw [h1, h2] at heq; cases heq
  · intro h; cases h
  · intro hp; right; exact ⟨h1, h2, hpR hp⟩
  · intro _ _; exact hdir
  · intro hf _; rw [h1] at hf; cases hf

private theorem scp_flip_LR {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ}
    {pL pR : Bool}
    (hk : 1 ≤ k)
    (h1 : modeIsRight s.mode = false)
    (h2 : modeIsRight s'.mode = true)
    (hL : CounterHalfUpdate specL s.L s'.L rdL wrL pL)
    (hR : CounterHalfUpdate specR s.R s'.R rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16)
    (hwr : wrL + wrR ≤ k + 16)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.right)
    (hpR : pR = true →
      glcEffCushionLen (modePfxR s.mode) s.R + stackRecordBitLen specR s.R <
        glcEffCushionLen (modePfxR s'.mode) s'.R + stackRecordBitLen specR s'.R)
    (hpL : pL = true →
      glcEffCushionLen (modePfxL s.mode) s.L + glcEffCushionLen (modePfxR s.mode) s.R +
          stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        glcEffCushionLen (modePfxL s'.mode) s'.L + glcEffCushionLen (modePfxR s'.mode) s'.R +
          stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k := by
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, hpRt, hngR⟩; exact hngR (hpR hpRt)
  · intro heq; rw [h1, h2] at heq; cases heq
  · intro hp; right; exact ⟨h1, h2, hpL hp⟩
  · intro hp; left; exact hpR hp
  · intro ht _; rw [h1] at ht; cases ht
  · intro _ _; exact hdir

/-- Master 1-line arm closer: automatically derives `dfaAccMode` preservation via `inDFADir_multiStep`! -/
private theorem close_arm {s s' : GLCState ListCounterMode TokL TokR} {k : ℕ}
    (hs : dfaAccMode s.mode (rKeyR s.R) (dfaFoldL s.L) = true)
    (hvL' : validL s'.L = true)
    (hvR' : validR s'.R = true)
    (hk : 1 ≤ k)
    (hmd : multiStep target_tm (evalListCounterCfg s) k = some (evalListCounterCfg s') ∧
           GLCFinalStepDir target_tm (evalListCounterCfg s) k
             (if modeIsRight s'.mode then Dir.right else Dir.left))
    (hscp : StrictCounterProgress target_tm specL specR evalListCounterCfg
              modeIsRight modePfxL modePfxR s s' k) :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR s s' k_step ∧
      multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  have hin : inDFADir (modeIsRight s.mode) (evalListCounterCfg s) := inDFADir_of_dfaAccMode hs
  have hin' : inDFADir ((if modeIsRight s'.mode then Dir.right else Dir.left) == Dir.right)
      (evalListCounterCfg s') :=
    inDFADir_multiStep hk hin hmd.1 hmd.2
  have hbeq : ((if modeIsRight s'.mode then Dir.right else Dir.left) == Dir.right) =
      modeIsRight s'.mode := by
    cases modeIsRight s'.mode <;> rfl
  rw [hbeq] at hin'
  have hacc' : dfaAccMode s'.mode (rKeyR s'.R) (dfaFoldL s'.L) = true :=
    dfaAccMode_of_inDFADir hin'
  exact ⟨by simp [sys, validState, hvL', hvR', hacc'], k, hscp, hmd.1⟩
-- ============================================================================
-- Section 6a: Soundness for `mAR` (`7` arms) & `mBL` (`7` arms)
-- ============================================================================

private theorem step_mAR_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GLCState ListCounterMode TokL TokR}
    (hvL : validL L = true) (hvR : validR R = true)
    (hacc : dfaAccMode .mAR (rKeyR R) (dfaFoldL L) = true)
    (hstep : stepMacro ⟨.mAR, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mAR, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mAR, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
      have hmd : MsDir (evalListCounterCfg ⟨.mAR, L, []⟩)
          (evalListCounterCfg ⟨.mBL, push1L 0 L, [(.R1, 1)]⟩) 3 Dir.left := by
        simp only [evalListCounterCfg, encL_push1L, encR_nil, encR_R1, pow1_one_lb]
        rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
        have hz : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> (0 : Fin 2) >> default := by
          rw [zero_cons_default_lb, zero_cons_default_lb]
        have hraw := raw_mAR_00 (encCounterHalf specL L) default
        rw [← hz] at hraw
        exact hraw
      refine close_arm hacc (validL_push1L 0 hvL) rfl (by decide) hmd ?_
      refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L)
        (by simpa [stackRecordBitLen, recLenR_R1] using chu_caseA specR [] [(.R1, 1)] [])
        (by decide) (by decide) hmd.2 (fun hf => by cases hf)
  | cons r Rt =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
          have hvdec : validR (decTokR .R1 d Rt) = true := validR_decTokR hvR
          have hmd : MsDir (evalListCounterCfg ⟨.mAR, L, (.R1, d) :: Rt⟩)
              (evalListCounterCfg ⟨.mDL, L, push00R (decTokR .R1 d Rt)⟩) 2 Dir.left := by
            simp only [evalListCounterCfg, encR_decTokR_R1, encR_push00R hvdec]
            exact raw_mAR_1 (encCounterHalf specL L) (encCounterHalf specR (decTokR .R1 d Rt))
          refine close_arm hacc hvL (validR_push00R hvdec) (by decide) hmd ?_
          obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hpR⟩ := chuR_push00R_decTokR_R1 hvR
          refine scp_flip_RL (by decide) rfl rfl (chu_id specL L) hchuR
            (by omega) (by omega) hmd.2 ?_
          intro hp
          have hne := hpR hp
          simp only [cL_mAR, cL_mDL, cR_any, sblR_push00R_ne_nil hvdec hne]
          have hd_eq := sblR_decTokR_R1 d Rt
          omega
      | R001 =>
          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
          have hvdec : validR (decTokR .R001 d Rt) = true := validR_decTokR hvR
          have hmd : MsDir (evalListCounterCfg ⟨.mAR, L, (.R001, d) :: Rt⟩)
              (evalListCounterCfg ⟨.mBL, push1L 0 L, push1R 2 (decTokR .R001 d Rt)⟩) 3 Dir.left := by
            simp only [evalListCounterCfg, encL_push1L, encR_decTokR_R001, encR_push1R]
            rw [show (2 : ℕ) + 1 = 3 by rfl, pow1_succ_lb 2, pow1_succ_lb 1, pow1_one_lb,
              pow1_one_lb]
            exact raw_mAR_00 (encCounterHalf specL L)
              ((1 : Fin 2) >> encCounterHalf specR (decTokR .R001 d Rt))
          refine close_arm hacc (validL_push1L 0 hvL) (validR_push1R 2 hvdec) (by decide) hmd ?_
          obtain ⟨pR, hchuR⟩ := chuR_push1R_decTokR_R001 2 d Rt
          refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L) hchuR
            (by decide) (by decide) hmd.2 ?_
          intro _
          simp only [cL_mAR, cL_mBL, cR_any, sblL_push1L, sblR_push1R]
          have hd_eq := sblR_decTokR_R001 d Rt
          omega
      | R0 =>
          cases d with
          | succ d' =>
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have hvdec : validR (decTokR .R0 d' Rt) = true :=
                validR_decTokR (t := .R0) (d := d') (validR_decTokR (t := .R0) (d := d' + 1) hvR)
              have hmd : MsDir (evalListCounterCfg ⟨.mAR, L, (.R0, d' + 1) :: Rt⟩)
                  (evalListCounterCfg ⟨.mBL, push1L 0 L, push1R 1 (decTokR .R0 d' Rt)⟩) 3 Dir.left := by
                simp only [evalListCounterCfg, encL_push1L, encR_decTokR_R0, decTokR, encR_push1R,
                  pow1_one_lb]
                rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                exact raw_mAR_00 (encCounterHalf specL L) (encCounterHalf specR (decTokR .R0 d' Rt))
              refine close_arm hacc (validL_push1L 0 hvL) (validR_push1R 1 hvdec) (by decide) hmd ?_
              obtain ⟨pR, hchuR⟩ := chuR_push1R_decTokR_R0 1 d' Rt
              have hchuR' : CounterHalfUpdate specR ((.R0, d' + 1) :: Rt)
                  (push1R 1 (decTokR .R0 d' Rt)) 2 2 (decide (d' - 1 < d' + 1 ∧ 2 ≤ d' + 1)) := by
                cases d' with
                | zero =>
                    simpa [decTokR, stackRecordBitLen, recLenR_R0] using
                      chu_prepend_u [(.R0, 1)] (chuR_push1R 1 Rt)
                | succ d'' =>
                    refine Or.inr ⟨[], [(.R1, 1)], .R0, d'' + 2, d'', Rt, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · simp [stackRecordBitLen, specR]
                    · simp only [stackRecordBitLen, recLenR_R1]; simp [specR]
                    · simp; omega
              refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L) hchuR'
                (by decide) (by decide) hmd.2 ?_
              intro _
              simp only [cL_mAR, cL_mBL, cR_any, sblL_push1L, sblR_push1R]
              have hd_eq := sblR_decTokR_R0 d' Rt
              simp only [stackRecordBitLen, recLenR_R0] at hd_eq ⊢
              omega
          | zero =>
              cases Rt with
              | nil => simp [validR] at hvR
              | cons r₂ Rt₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R0 => simp [validR] at hvR
                  | R001 =>
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hvdec : validR (decTokR .R001 d₂ Rt₂) = true :=
                        validR_decTokR (validR_tail hvR)
                      have hmd : MsDir (evalListCounterCfg ⟨.mAR, L, (.R0, 0) :: (.R001, d₂) :: Rt₂⟩)
                          (evalListCounterCfg ⟨.mBL, push1L 0 L,
                            (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩) 3 Dir.left := by
                        simp only [evalListCounterCfg, encL_push1L, encR_R0_zero, encR_decTokR_R001,
                          encR_R1, encR_push1R, pow1_one_lb]
                        rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                        exact raw_mAR_00 (encCounterHalf specL L)
                          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decTokR .R001 d₂ Rt₂))
                      refine close_arm hacc (validL_push1L 0 hvL) (validR_R1_R0_push1R hvdec)
                        (by decide) hmd ?_
                      obtain ⟨pR, hchuR0⟩ := chuR_push1R_decTokR_R001 0 d₂ Rt₂
                      have hchuR := chu_prepend_v [(.R1, 1), (.R0, 0)]
                        (chu_prepend_u [(.R0, 0)] hchuR0)
                      refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L) hchuR
                        (by simp [stackRecordBitLen, recLenR_R0])
                        (by simp [stackRecordBitLen, recLenR_R1, recLenR_R0]) hmd.2 ?_
                      intro _
                      simp only [cL_mAR, cL_mBL, cR_any, sblL_push1L, stackRecordBitLen,
                        recLenR_R1, recLenR_R0, sblR_push1R]
                      have hd_eq := sblR_decTokR_R001 d₂ Rt₂
                      simp only [stackRecordBitLen, recLenR_R001] at hd_eq ⊢
                      omega
                  | R1 =>
                      cases d₂ with
                      | zero =>
                          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                          have hvR' : validR Rt₂ = true := validR_tail (validR_tail hvR)
                          have hmd : MsDir (evalListCounterCfg ⟨.mAR, L, (.R0, 0) :: (.R1, 0) :: Rt₂⟩)
                              (evalListCounterCfg ⟨.mAR, push1L 1 L, Rt₂⟩) 2 Dir.right := by
                            simp only [evalListCounterCfg, encL_push1L, encR_R0_zero, encR_R1_zero]
                            rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                            exact raw_mAR_01 (encCounterHalf specL L) (encCounterHalf specR Rt₂)
                          refine close_arm hacc (validL_push1L 1 hvL) hvR' (by decide) hmd ?_
                          refine scp_same_R (by decide) rfl rfl (chuL_push1L 1 L)
                            (by simpa [stackRecordBitLen, recLenR_R0, recLenR_R1] using
                              chu_caseA specR [(.R0, 0), (.R1, 0)] [] Rt₂)
                            (by decide) (by decide) ?_
                          right; simp only [cL_mAR, sblL_push1L]; omega
                      | succ d₂' =>
                          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                          have hvR1 : validR ((.R1, d₂' + 1) :: Rt₂) = true := validR_tail hvR
                          have hvR1' : validR ((.R1, d₂') :: Rt₂) = true := validR_decTokR hvR1
                          have hvdec : validR (decTokR .R1 d₂' Rt₂) = true := validR_decTokR hvR1'
                          have hmd : MsDir (evalListCounterCfg ⟨.mAR, L, (.R0, 0) :: (.R1, d₂' + 1) :: Rt₂⟩)
                              (evalListCounterCfg ⟨.mDL, push1L 1 L, push00R (decTokR .R1 d₂' Rt₂)⟩)
                              4 Dir.left := by
                            simp only [evalListCounterCfg, encL_push1L, encR_R0_zero,
                              encR_push00R hvdec]
                            rw [encR_decTokR_R1 (d₂' + 1) Rt₂, decTokR, encR_decTokR_R1 d₂' Rt₂,
                              show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                            exact raw_mAR_011 (encCounterHalf specL L)
                              (encCounterHalf specR (decTokR .R1 d₂' Rt₂))
                          refine close_arm hacc (validL_push1L 1 hvL) (validR_push00R hvdec)
                            (by decide) hmd ?_
                          obtain ⟨rdR, wrR, pR, hchuR0, hrdR, hwrR, hpR⟩ :=
                            chuR_push00R_decTokR_R1 hvR1'
                          have hchuR : ∃ rd wr p,
                              CounterHalfUpdate specR ((.R0, 0) :: (.R1, d₂' + 1) :: Rt₂)
                                (push00R (decTokR .R1 d₂' Rt₂)) rd wr p ∧
                              rd ≤ 5 ∧ wr ≤ 4 ∧ (p = true → decTokR .R1 d₂' Rt₂ ≠ []) := by
                            cases d₂' with
                            | zero =>
                                obtain ⟨rd0, wr0, p0, hc0, hr0, hw0, hp0⟩ :=
                                  chuR_push00R (validR_tail hvR1)
                                refine ⟨3 + rd0, wr0, p0, ?_, by omega, hw0, hp0⟩
                                simpa [decTokR, stackRecordBitLen, recLenR_R0, recLenR_R1] using
                                  chu_prepend_u [(.R0, 0), (.R1, 1)] hc0
                            | succ d₂'' =>
                                cases d₂'' with
                                | zero =>
                                    have hc0 := chu_prepend_u [(.R0, 0), (.R1, 2)] (chuR_push001R 0 Rt₂)
                                    exact ⟨4, 3, false,
                                      by simpa [decTokR, push00R, stackRecordBitLen, recLenR_R0,
                                        recLenR_R1] using hc0,
                                      by decide, by decide, fun hf => by cases hf⟩
                                | succ d₃ =>
                                    refine ⟨4, 3, decide (d₃ < d₃ + 3 ∧ 2 ≤ d₃ + 3), ?_, by decide,
                                      by decide, fun _ => List.cons_ne_nil _ _⟩
                                    refine Or.inr ⟨[(.R0, 0)], [(.R001, 0)], .R1, d₃ + 3, d₃, Rt₂,
                                      rfl, rfl, by decide, ?_, ?_, rfl⟩
                                    · simp only [stackRecordBitLen, recLenR_R0]; simp [specR]
                                    · simp only [stackRecordBitLen, recLenR_R001]; simp [specR]
                          obtain ⟨rdR', wrR', pR', hcR', hrdR', hwrR', hpR'⟩ := hchuR
                          refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 1 L) hcR'
                            (by omega) (by omega) hmd.2 ?_
                          intro hp
                          have hne := hpR' hp
                          simp only [cL_mAR, cL_mDL, cR_any, sblL_push1L,
                            sblR_push00R_ne_nil hvdec hne]
                          have hd_eq := sblR_decTokR_R1 d₂' Rt₂
                          simp only [stackRecordBitLen, recLenR_R0, recLenR_R1] at hd_eq ⊢
                          omega

private theorem step_mBL_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GLCState ListCounterMode TokL TokR}
    (hvL : validL L = true) (hvR : validR R = true)
    (hacc : dfaAccMode .mBL (rKeyR R) (dfaFoldL L) = true)
    (hstep : stepMacro ⟨.mBL, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mBL, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mBL, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases L with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
      have hmd : MsDir (evalListCounterCfg ⟨.mBL, [], R⟩)
          (evalListCounterCfg ⟨.mER, [], R⟩) 3 Dir.right := by
        simp only [evalListCounterCfg, encL_nil]
        simpa [zero_cons_default_lb] using raw_mBL_00 default (encCounterHalf specR R)
      refine close_arm hacc rfl hvR (by decide) hmd ?_
      exact scp_flip_LR (by decide) rfl rfl (chu_id specL []) (chu_id specR R)
        (by decide) (by decide) hmd.2 (fun hf => by cases hf) (fun hf => by cases hf)
  | cons r Lt =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
          have hvdec : validL (decTokL .L1 d Lt) = true := validL_decTokL hvL
          have hmd : MsDir (evalListCounterCfg ⟨.mBL, (.L1, d) :: Lt, R⟩)
              (evalListCounterCfg ⟨.mAR, decTokL .L1 d Lt, R⟩) 1 Dir.right := by
            simp only [evalListCounterCfg, encL_decTokL_L1]
            exact raw_mBL_1 (encCounterHalf specL (decTokL .L1 d Lt)) (encCounterHalf specR R)
          refine close_arm hacc hvdec hvR (by decide) hmd ?_
          obtain ⟨pL, hchuL⟩ := chuL_decTokL_L1 d Lt
          refine scp_flip_LR (by decide) rfl rfl hchuL (chu_id specR R)
            (by decide) (by decide) hmd.2 (fun hf => by cases hf) ?_
          intro _
          simp only [cL_mBL, cL_mAR, cR_any]
          have hd_eq := sblL_decTokL_L1 d Lt
          omega
      | L001 =>
          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
          have hmd : MsDir (evalListCounterCfg ⟨.mBL, (.L001, d) :: Lt, R⟩)
              (evalListCounterCfg ⟨.mER, (.L001, d) :: Lt, R⟩) 3 Dir.right := by
            simp only [evalListCounterCfg, encL_decTokL_L001]
            exact raw_mBL_00 ((1 : Fin 2) >> encCounterHalf specL (decTokL .L001 d Lt))
              (encCounterHalf specR R)
          refine close_arm hacc hvL hvR (by decide) hmd ?_
          exact scp_flip_LR (by decide) rfl rfl (chu_id specL _) (chu_id specR R)
            (by decide) (by decide) hmd.2 (fun hf => by cases hf) (fun hf => by cases hf)
      | L0 =>
          cases d with
          | succ d' =>
              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
              have hmd : MsDir (evalListCounterCfg ⟨.mBL, (.L0, d' + 1) :: Lt, R⟩)
                  (evalListCounterCfg ⟨.mER, (.L0, d' + 1) :: Lt, R⟩) 3 Dir.right := by
                simp only [evalListCounterCfg, encL_decTokL_L0, decTokL]
                exact raw_mBL_00 (encCounterHalf specL (decTokL .L0 d' Lt))
                  (encCounterHalf specR R)
              refine close_arm hacc hvL hvR (by decide) hmd ?_
              exact scp_flip_LR (by decide) rfl rfl (chu_id specL _) (chu_id specR R)
                (by decide) (by decide) hmd.2 (fun hf => by cases hf) (fun hf => by cases hf)
          | zero =>
              cases Lt with
              | nil => simp [validL] at hvL
              | cons r₂ Lt₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | L0 => simp [validL] at hvL
                  | L001 =>
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hmd : MsDir (evalListCounterCfg ⟨.mBL, (.L0, 0) :: (.L001, d₂) :: Lt₂, R⟩)
                          (evalListCounterCfg ⟨.mER, (.L0, 0) :: (.L001, d₂) :: Lt₂, R⟩)
                          3 Dir.right := by
                        simp only [evalListCounterCfg, encL_L0_zero, encL_decTokL_L001]
                        exact raw_mBL_00
                          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (decTokL .L001 d₂ Lt₂))
                          (encCounterHalf specR R)
                      refine close_arm hacc hvL hvR (by decide) hmd ?_
                      exact scp_flip_LR (by decide) rfl rfl (chu_id specL _) (chu_id specR R)
                        (by decide) (by decide) hmd.2 (fun hf => by cases hf) (fun hf => by cases hf)
                  | L1 =>
                      cases d₂ with
                      | zero =>
                          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                          have hvL' : validL Lt₂ = true := validL_tail (validL_tail hvL)
                          have hmd : MsDir (evalListCounterCfg ⟨.mBL, (.L0, 0) :: (.L1, 0) :: Lt₂, R⟩)
                              (evalListCounterCfg ⟨.mBL, Lt₂, push1R 1 R⟩) 2 Dir.left := by
                            simp only [evalListCounterCfg, encL_L0_zero, encL_L1_zero, encR_push1R]
                            rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                            exact raw_mBL_01 (encCounterHalf specL Lt₂) (encCounterHalf specR R)
                          refine close_arm hacc hvL' (validR_push1R 1 hvR) (by decide) hmd ?_
                          refine scp_same_L (by decide) rfl rfl
                            (by simpa [stackRecordBitLen, recLenL_L0, recLenL_L1] using
                              chu_caseA specL [(.L0, 0), (.L1, 0)] [] Lt₂)
                            (chuR_push1R 1 R) (by decide) (by decide)
                            (fun hf => by cases hf) ?_
                          right; simp only [cR_any, sblR_push1R]; omega
                      | succ d₂' =>
                          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                          have hvL1 : validL ((.L1, d₂' + 1) :: Lt₂) = true := validL_tail hvL
                          have hvdec : validL (decTokL .L1 d₂' Lt₂) = true :=
                            validL_decTokL (validL_decTokL hvL1)
                          have hmd : MsDir (evalListCounterCfg ⟨.mBL, (.L0, 0) :: (.L1, d₂' + 1) :: Lt₂, R⟩)
                              (evalListCounterCfg ⟨.mAR, decTokL .L1 d₂' Lt₂, push1R 1 R⟩)
                              3 Dir.right := by
                            simp only [evalListCounterCfg, encL_L0_zero, encL_decTokL_L1, decTokL,
                              encR_push1R]
                            rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                            exact raw_mBL_011 (encCounterHalf specL (decTokL .L1 d₂' Lt₂))
                              (encCounterHalf specR R)
                          refine close_arm hacc hvdec (validR_push1R 1 hvR) (by decide) hmd ?_
                          have hchuL : ∃ p, CounterHalfUpdate specL
                              ((.L0, 0) :: (.L1, d₂' + 1) :: Lt₂) (decTokL .L1 d₂' Lt₂) 3 0 p := by
                            cases d₂' with
                            | zero =>
                                exact ⟨false, by simpa [decTokL, stackRecordBitLen, recLenL_L0,
                                  recLenL_L1] using chu_caseA specL [(.L0, 0), (.L1, 1)] [] Lt₂⟩
                            | succ d₂'' =>
                                refine ⟨decide (d₂'' < d₂'' + 2 ∧ 2 ≤ d₂'' + 2),
                                  Or.inr ⟨[(.L0, 0)], [], .L1, d₂'' + 2, d₂'', Lt₂, rfl, rfl,
                                    by decide, ?_, ?_, rfl⟩⟩
                                · simp only [stackRecordBitLen, recLenL_L0]; simp [specL]
                                · simp [stackRecordBitLen, specL]
                          obtain ⟨pL, hcL⟩ := hchuL
                          refine scp_flip_LR (by decide) rfl rfl hcL (chuR_push1R 1 R)
                            (by decide) (by decide) hmd.2 (fun hf => by cases hf) ?_
                          intro _
                          simp only [cL_mBL, cL_mAR, cR_any, sblR_push1R]
                          have hd_eq := sblL_decTokL_L1 d₂' Lt₂
                          simp only [stackRecordBitLen, recLenL_L0, recLenL_L1] at hd_eq ⊢
                          omega
-- ============================================================================
-- Section 6b: Soundness for `mDL` (`10` arms incl. `step_mDL_L001` & `11`-step `R=[]`)
-- ============================================================================

private theorem step_mDL_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GLCState ListCounterMode TokL TokR}
    (hvL : validL L = true) (hvR : validR R = true)
    (hacc : dfaAccMode .mDL (rKeyR R) (dfaFoldL L) = true)
    (hstep : stepMacro ⟨.mDL, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mDL, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mDL, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases L with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
      have hmd : MsDir (evalListCounterCfg ⟨.mDL, [], R⟩)
          (evalListCounterCfg ⟨.mBL, [], push1R 1 R⟩) 4 Dir.left := by
        simp only [evalListCounterCfg, encL_nil, encR_push1R]
        rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
        simpa [zero_cons_default_lb] using raw_mDL_00 default (encCounterHalf specR R)
      refine close_arm hacc rfl (validR_push1R 1 hvR) (by decide) hmd ?_
      refine scp_same_L (by decide) rfl rfl (chu_id specL []) (chuR_push1R 1 R)
        (by decide) (by decide) (fun hf => by cases hf) ?_
      right; simp only [cR_any, sblR_push1R]; omega
  | cons r Lt =>
      rcases r with ⟨t, d⟩
      cases t with
      | L001 =>
          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
          have hvLt : validL Lt = true := validL_tail hvL
          have hmd : MsDir (evalListCounterCfg ⟨.mDL, (.L001, d) :: Lt, R⟩)
              (evalListCounterCfg ⟨.mDL, Lt, push001R d R⟩) (7 * (d + 1)) Dir.left := by
            simp only [evalListCounterCfg, encL_L001, encR_push001R]
            exact step_mDL_L001 d (encCounterHalf specL Lt) (encCounterHalf specR R)
          refine close_arm hacc hvLt (validR_push001R d hvR) (by omega) hmd ?_
          refine scp_same_L (by omega) rfl rfl
            (by simpa [stackRecordBitLen, recLenL_L001] using
              chu_caseA specL [(.L001, d)] [] Lt)
            (chuR_push001R d R) (by omega) (by omega) (fun hf => by cases hf) ?_
          right; simp only [cR_any, sblR_push001R]; omega
      | L1 =>
          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
          have hvdec : validL (decTokL .L1 d Lt) = true := validL_decTokL hvL
          have hmd : MsDir (evalListCounterCfg ⟨.mDL, (.L1, d) :: Lt, R⟩)
              (evalListCounterCfg ⟨.mER, push0L (decTokL .L1 d Lt), R⟩) 1 Dir.right := by
            simp only [evalListCounterCfg, encL_decTokL_L1, encL_push0L hvdec]
            exact raw_mDL_1 (encCounterHalf specL (decTokL .L1 d Lt)) (encCounterHalf specR R)
          refine close_arm hacc (validL_push0L hvdec) hvR (by decide) hmd ?_
          obtain ⟨rdL, wrL, pL, hchuL, hrdL, hwrL, hpL⟩ := chuL_push0L_decTokL_L1 hvL
          refine scp_flip_LR (by decide) rfl rfl hchuL (chu_id specR R)
            (by omega) (by omega) hmd.2 (fun hf => by cases hf) ?_
          intro hp
          have hne := hpL hp
          simp only [cL_mDL, cL_mER, cR_any, sblL_push0L_ne_nil hvdec hne]
          have hd_eq := sblL_decTokL_L1 d Lt
          omega
      | L0 =>
          cases d with
          | succ d' =>
              cases d' with
              | zero =>
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have hvLt : validL Lt = true := validL_tail hvL
                  have hmd : MsDir (evalListCounterCfg ⟨.mDL, (.L0, 1) :: Lt, R⟩)
                      (evalListCounterCfg ⟨.mBL, Lt, push1R 1 R⟩) 4 Dir.left := by
                    simp only [evalListCounterCfg, encL_L0, encR_push1R]
                    rw [show (1 : ℕ) + 1 = 2 by rfl, pow0_succ_lb 1, pow0_one_lb,
                      pow1_succ_lb 1, pow1_one_lb]
                    exact raw_mDL_00 (encCounterHalf specL Lt) (encCounterHalf specR R)
                  refine close_arm hacc hvLt (validR_push1R 1 hvR) (by decide) hmd ?_
                  refine scp_same_L (by decide) rfl rfl
                    (by simpa [stackRecordBitLen, recLenL_L0] using
                      chu_caseA specL [(.L0, 1)] [] Lt)
                    (chuR_push1R 1 R) (by decide) (by decide) (fun hf => by cases hf) ?_
                  right; simp only [cR_any, sblR_push1R]; omega
              | succ d'' =>
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have hvLt_L001 : ∃ d₂ Lt₂, Lt = (.L001, d₂) :: Lt₂ := by
                    cases Lt with
                    | nil => simp [validL] at hvL
                    | cons r₂ Lt₂ =>
                        rcases r₂ with ⟨t₂, d₂⟩
                        cases t₂ with
                        | L001 => exact ⟨d₂, Lt₂, rfl⟩
                        | L0 | L1 => simp [validL] at hvL
                  rcases hvLt_L001 with ⟨d₂, Lt₂, rfl⟩
                  have hvL' : validL ((.L0, d'') :: (.L001, d₂) :: Lt₂) = true := by
                    simpa [validL] using validL_tail hvL
                  have hmd : MsDir
                      (evalListCounterCfg ⟨.mDL, (.L0, d'' + 2) :: (.L001, d₂) :: Lt₂, R⟩)
                      (evalListCounterCfg ⟨.mER, (.L0, d'') :: (.L001, d₂) :: Lt₂, push1R 1 R⟩)
                      7 Dir.right := by
                    simp only [evalListCounterCfg, encR_push1R]
                    rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                    cases d'' with
                    | zero =>
                        simp only [encL_L0, encL_L0_zero, encL_decTokL_L001, Nat.zero_add]
                        rw [show (2 : ℕ) + 1 = 3 by rfl, pow0_succ_lb 2, pow0_succ_lb 1, pow0_one_lb]
                        exact raw_mDL_0000
                          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL (decTokL .L001 d₂ Lt₂))
                          (encCounterHalf specR R)
                    | succ d''' =>
                        simp only [encL_L0]
                        rw [show d''' + 1 + 2 + 1 = ((d''' + 2) + 1) + 1 by omega,
                          pow0_succ_lb (d''' + 3), pow0_succ_lb (d''' + 2),
                          pow0_succ_lb (d''' + 1), pow0_succ_lb d''']
                        exact raw_mDL_0000
                          ((([0] : List (Fin 2)) ^ d''') +> encCounterHalf specL ((.L001, d₂) :: Lt₂))
                          (encCounterHalf specR R)
                  refine close_arm hacc hvL' (validR_push1R 1 hvR) (by decide) hmd ?_
                  have hchuL : CounterHalfUpdate specL ((.L0, d'' + 2) :: (.L001, d₂) :: Lt₂)
                      ((.L0, d'') :: (.L001, d₂) :: Lt₂) 2 0
                      (decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2)) := by
                    refine Or.inr ⟨[], [], .L0, d'' + 2, d'', (.L001, d₂) :: Lt₂, rfl, rfl,
                      by decide, ?_, ?_, rfl⟩
                    · simp [stackRecordBitLen, specL]
                    · simp [stackRecordBitLen, specL]
                  refine scp_flip_LR (by decide) rfl rfl hchuL (chuR_push1R 1 R)
                    (by decide) (by decide) hmd.2 (fun hf => by cases hf) ?_
                  intro _
                  simp only [cL_mDL, cL_mER, cR_any, sblR_push1R, stackRecordBitLen, recLenL_L0]
                  omega
          | zero =>
              cases Lt with
              | nil => simp [validL] at hvL
              | cons r₂ Lt₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | L0 => simp [validL] at hvL
                  | L001 =>
                      cases d₂ with
                      | zero =>
                          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                          have hvLt₂ : validL Lt₂ = true := validL_tail (validL_tail hvL)
                          have hmd : MsDir
                              (evalListCounterCfg ⟨.mDL, (.L0, 0) :: (.L001, 0) :: Lt₂, R⟩)
                              (evalListCounterCfg ⟨.mBL, (.L0, 0) :: push1L 0 Lt₂, push1R 1 R⟩)
                              4 Dir.left := by
                            simp only [evalListCounterCfg, encL_L0_zero, encL_L001_zero,
                              encL_push1L, encR_push1R, pow1_one_lb]
                            rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                            exact raw_mDL_00 ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specL Lt₂)
                              (encCounterHalf specR R)
                          refine close_arm hacc (validL_L0_push1L hvLt₂) (validR_push1R 1 hvR)
                            (by decide) hmd ?_
                          have hchuL := chu_prepend_v [(.L0, 0)]
                            (chu_prepend_u [(.L0, 0), (.L001, 0)] (chuL_push1L 0 Lt₂))
                          refine scp_same_L (by decide) rfl rfl hchuL (chuR_push1R 1 R)
                            (by simp [stackRecordBitLen, recLenL_L0, recLenL_L001])
                            (by simp [stackRecordBitLen, recLenL_L0]) (fun hf => by cases hf) ?_
                          right; simp only [cR_any, sblR_push1R]; omega
                      | succ d₂' =>
                          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                          have hvL' : validL ((.L001, d₂') :: Lt₂) = true :=
                            validL_decTokL (t := .L001) (d := d₂' + 1) (validL_tail hvL)
                          have hmd : MsDir
                              (evalListCounterCfg ⟨.mDL, (.L0, 0) :: (.L001, d₂' + 1) :: Lt₂, R⟩)
                              (evalListCounterCfg ⟨.mER, (.L001, d₂') :: Lt₂, push1R 3 R⟩)
                              9 Dir.right := by
                            simp only [evalListCounterCfg, encL_L0_zero, encR_push1R]
                            rw [encL_decTokL_L001 (d₂' + 1) Lt₂, decTokL, encL_decTokL_L001 d₂' Lt₂,
                              show (3 : ℕ) + 1 = 4 by rfl,
                              pow1_succ_lb 3, pow1_succ_lb 2, pow1_succ_lb 1, pow1_one_lb]
                            exact raw_mDL_000100
                              ((1 : Fin 2) >> encCounterHalf specL (decTokL .L001 d₂' Lt₂))
                              (encCounterHalf specR R)
                          refine close_arm hacc hvL' (validR_push1R 3 hvR) (by decide) hmd ?_
                          have hchuL : CounterHalfUpdate specL ((.L0, 0) :: (.L001, d₂' + 1) :: Lt₂)
                              ((.L001, d₂') :: Lt₂) 4 0
                              (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) := by
                            refine Or.inr ⟨[(.L0, 0)], [], .L001, d₂' + 1, d₂', Lt₂, rfl, rfl,
                              by decide, ?_, ?_, rfl⟩
                            · simp only [stackRecordBitLen, recLenL_L0]; simp [specL]
                            · simp [stackRecordBitLen, specL]
                          refine scp_flip_LR (by decide) rfl rfl hchuL (chuR_push1R 3 R)
                            (by decide) (by decide) hmd.2 (fun hf => by cases hf) ?_
                          intro _
                          simp only [cL_mDL, cL_mER, cR_any, sblR_push1R, stackRecordBitLen,
                            recLenL_L0, recLenL_L001]
                          omega
                  | L1 =>
                      cases d₂ with
                      | zero => simp [stepMacro] at hstep
                      | succ d₂' =>
                          cases d₂' with
                          | zero =>
                              simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                              have hvLt₂ : validL Lt₂ = true := validL_tail (validL_tail hvL)
                              have hmd : MsDir
                                  (evalListCounterCfg ⟨.mDL, (.L0, 0) :: (.L1, 1) :: Lt₂, R⟩)
                                  (evalListCounterCfg ⟨.mDL, Lt₂, push000R R⟩) 3 Dir.left := by
                                simp only [evalListCounterCfg, encL_L0_zero, encL_L1,
                                  encR_push000R hvR]
                                rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                                exact raw_mDL_011 (encCounterHalf specL Lt₂) (encCounterHalf specR R)
                              refine close_arm hacc hvLt₂ (validR_push000R hvR) (by decide) hmd ?_
                              obtain ⟨rdR, wrR, pR, hchuR, hrdR, hwrR, hpR⟩ := chuR_push000R hvR
                              refine scp_same_L (by decide) rfl rfl
                                (by simpa [stackRecordBitLen, recLenL_L0, recLenL_L1] using
                                  chu_caseA specL [(.L0, 0), (.L1, 1)] [] Lt₂)
                                hchuR (by omega) (by omega) ?_ ?_
                              · intro hp
                                have hne := hpR hp
                                simp only [cR_any, sblR_push000R_ne_nil hvR hne]; omega
                              · cases R with
                                | nil => left; rfl
                                | cons rr Rs =>
                                    right
                                    simp only [cR_any, sblR_push000R_ne_nil hvR (List.cons_ne_nil _ _)]
                                    omega
                          | succ d₂'' =>
                              have hvL1 : validL ((.L1, d₂'' + 2) :: Lt₂) = true := validL_tail hvL
                              have hvdec : validL (decTokL .L1 d₂'' Lt₂) = true :=
                                validL_decTokL (validL_decTokL (validL_decTokL hvL1))
                              have hchuL : ∃ rd wr p,
                                  CounterHalfUpdate specL ((.L0, 0) :: (.L1, d₂'' + 2) :: Lt₂)
                                    (push0L (decTokL .L1 d₂'' Lt₂)) rd wr p ∧
                                  rd ≤ 6 ∧ wr ≤ 3 ∧ (p = true → decTokL .L1 d₂'' Lt₂ ≠ []) := by
                                cases d₂'' with
                                | zero =>
                                    obtain ⟨rd0, wr0, p0, hc0, hr0, hw0, hp0⟩ :=
                                      chuL_push0L (validL_tail hvL1)
                                    refine ⟨4 + rd0, wr0, p0, ?_, by omega, hw0, hp0⟩
                                    simpa [decTokL, stackRecordBitLen, recLenL_L0, recLenL_L1] using
                                      chu_prepend_u [(.L0, 0), (.L1, 2)] hc0
                                | succ d₃ =>
                                    refine ⟨4, 1, decide (d₃ < d₃ + 3 ∧ 2 ≤ d₃ + 3), ?_, by decide,
                                      by decide, fun _ => List.cons_ne_nil _ _⟩
                                    refine Or.inr ⟨[(.L0, 0)], [(.L0, 0)], .L1, d₃ + 3, d₃, Lt₂,
                                      rfl, rfl, by decide, ?_, ?_, rfl⟩
                                    · simp only [stackRecordBitLen, recLenL_L0]; simp [specL]
                                    · simp only [stackRecordBitLen, recLenL_L0]; simp [specL]
                              have hmd_L : encCounterHalf specL ((.L0, 0) :: (.L1, d₂'' + 2) :: Lt₂) =
                                  (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                    encCounterHalf specL (decTokL .L1 d₂'' Lt₂) := by
                                simp only [encL_L0_zero, encL_decTokL_L1, decTokL]
                              cases R with
                              | nil =>
                                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                                  have hmd : MsDir
                                      (evalListCounterCfg ⟨.mDL, (.L0, 0) :: (.L1, d₂'' + 2) :: Lt₂, []⟩)
                                      (evalListCounterCfg ⟨.mAR, push0L (decTokL .L1 d₂'' Lt₂),
                                        [(.R1, 1)]⟩) 11 Dir.right := by
                                    simp only [evalListCounterCfg, hmd_L, encL_push0L hvdec,
                                      encR_nil, encR_R1]
                                    rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                                    exact raw_mDL_0111_nil (encCounterHalf specL (decTokL .L1 d₂'' Lt₂))
                                  refine close_arm hacc (validL_push0L hvdec) rfl (by decide) hmd ?_
                                  obtain ⟨rdL, wrL, pL, hcL, hrdL, hwrL, hpL⟩ := hchuL
                                  refine scp_flip_LR (by decide) rfl rfl hcL
                                    (by simpa [stackRecordBitLen, recLenR_R1] using
                                      chu_caseA specR [] [(.R1, 1)] [])
                                    (by omega) (by omega) hmd.2 (fun hf => by cases hf) ?_
                                  intro hp
                                  have hne := hpL hp
                                  simp only [cL_mDL, cL_mAR, cR_any, sblL_push0L_ne_nil hvdec hne]
                                  have hd_eq := sblL_decTokL_L1 d₂'' Lt₂
                                  simp only [stackRecordBitLen, recLenL_L0, recLenL_L1,
                                    recLenR_R1] at hd_eq ⊢
                                  omega
                              | cons rr Rs =>
                                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                                  have hmd : MsDir
                                      (evalListCounterCfg ⟨.mDL, (.L0, 0) :: (.L1, d₂'' + 2) :: Lt₂,
                                        rr :: Rs⟩)
                                      (evalListCounterCfg ⟨.mER, push0L (decTokL .L1 d₂'' Lt₂),
                                        push000R (rr :: Rs)⟩) 4 Dir.right := by
                                    simp only [evalListCounterCfg, hmd_L, encL_push0L hvdec,
                                      encR_push000R hvR]
                                    exact raw_mDL_0111 (encCounterHalf specL (decTokL .L1 d₂'' Lt₂))
                                      (encCounterHalf specR (rr :: Rs))
                                  refine close_arm hacc (validL_push0L hvdec) (validR_push000R hvR)
                                    (by decide) hmd ?_
                                  obtain ⟨rdL, wrL, pL, hcL, hrdL, hwrL, hpL⟩ := hchuL
                                  obtain ⟨rdR, wrR, pR, hcR, hrdR, hwrR, _⟩ := chuR_push000R hvR
                                  refine scp_flip_LR (by decide) rfl rfl hcL hcR
                                    (by omega) (by omega) hmd.2 ?_ ?_
                                  · intro _
                                    simp only [cR_any,
                                      sblR_push000R_ne_nil hvR (List.cons_ne_nil _ _)]
                                    omega
                                  · intro hp
                                    have hne := hpL hp
                                    simp only [cL_mDL, cL_mER, cR_any,
                                      sblL_push0L_ne_nil hvdec hne,
                                      sblR_push000R_ne_nil hvR (List.cons_ne_nil _ _)]
                                    have hd_eq := sblL_decTokL_L1 d₂'' Lt₂
                                    simp only [stackRecordBitLen, recLenL_L0, recLenL_L1] at hd_eq ⊢
                                    omega
-- ============================================================================
-- Section 6c: Soundness for `mER` (`11` arms incl. `step_mER_R001`),
-- `guarded_list_counter_step_sound`, & `guarded_list_counter_halt_sound`
-- ============================================================================

private theorem step_mER_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GLCState ListCounterMode TokL TokR}
    (hvL : validL L = true) (hvR : validR R = true)
    (hacc : dfaAccMode .mER (rKeyR R) (dfaFoldL L) = true)
    (hstep : stepMacro ⟨.mER, L, R⟩ = some s') :
    sys.validState s' = true ∧
    ∃ k_step,
      StrictCounterProgress target_tm specL specR evalListCounterCfg
        modeIsRight modePfxL modePfxR ⟨.mER, L, R⟩ s' k_step ∧
      multiStep target_tm (evalListCounterCfg ⟨.mER, L, R⟩) k_step = some (evalListCounterCfg s') := by
  cases R with
  | nil =>
      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
      have hmd : MsDir (evalListCounterCfg ⟨.mER, L, []⟩)
          (evalListCounterCfg ⟨.mBL, push1L 0 L, [(.R1, 1)]⟩) 6 Dir.left := by
        simp only [evalListCounterCfg, encL_push1L, encR_nil, encR_R1, pow1_one_lb]
        rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
        have hz : (default : ListBlank (Fin 2)) =
            (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> default := by
          rw [zero_cons_default_lb, zero_cons_default_lb, zero_cons_default_lb]
        have hraw := raw_mER_000 (encCounterHalf specL L) default
        rw [← hz] at hraw
        exact hraw
      refine close_arm hacc (validL_push1L 0 hvL) rfl (by decide) hmd ?_
      refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L)
        (by simpa [stackRecordBitLen, recLenR_R1] using chu_caseA specR [] [(.R1, 1)] [])
        (by decide) (by decide) hmd.2 (fun hf => by cases hf)
  | cons r Rt =>
      rcases r with ⟨t, d⟩
      cases t with
      | R001 =>
          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
          have hvRt : validR Rt = true := validR_tail hvR
          have hmd : MsDir (evalListCounterCfg ⟨.mER, L, (.R001, d) :: Rt⟩)
              (evalListCounterCfg ⟨.mER, push001L d L, Rt⟩) (3 * (d + 1)) Dir.right := by
            simp only [evalListCounterCfg, encL_push001L, encR_R001]
            exact step_mER_R001 d (encCounterHalf specL L) (encCounterHalf specR Rt)
          refine close_arm hacc (validL_push001L d hvL) hvRt (by omega) hmd ?_
          refine scp_same_R (by omega) rfl rfl (chuL_push001L d L)
            (by simpa [stackRecordBitLen, recLenR_R001] using chu_caseA specR [(.R001, d)] [] Rt)
            (by omega) (by omega) ?_
          right; simp only [cL_mER, sblL_push001L]; omega
      | R1 =>
          cases d with
          | zero =>
              cases Rt with
              | nil =>
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have hmd : MsDir (evalListCounterCfg ⟨.mER, L, [(.R1, 0)]⟩)
                      (evalListCounterCfg ⟨.mBL, L, [(.R1, 1)]⟩) 3 Dir.left := by
                    simp only [evalListCounterCfg, encR_R1_zero, encR_nil, encR_R1]
                    rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                    simpa [zero_cons_default_lb] using raw_mER_10 (encCounterHalf specL L) default
                  refine close_arm hacc hvL rfl (by decide) hmd ?_
                  refine scp_flip_RL (by decide) rfl rfl (chu_id specL L)
                    (by simpa [stackRecordBitLen, recLenR_R1] using
                      chu_caseA specR [(.R1, 0)] [(.R1, 1)] [])
                    (by decide) (by decide) hmd.2 (fun hf => by cases hf)
              | cons r₂ Rt₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R1 => simp [validR] at hvR
                  | R001 =>
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hvdec : validR (decTokR .R001 d₂ Rt₂) = true :=
                        validR_decTokR (validR_tail hvR)
                      have hmd : MsDir (evalListCounterCfg ⟨.mER, L, (.R1, 0) :: (.R001, d₂) :: Rt₂⟩)
                          (evalListCounterCfg ⟨.mBL, L,
                            (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩) 3 Dir.left := by
                        simp only [evalListCounterCfg, encR_R1_zero, encR_decTokR_R001,
                          encR_R1, encR_R0_zero, encR_push1R, pow1_one_lb]
                        rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                        exact raw_mER_10 (encCounterHalf specL L)
                          ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decTokR .R001 d₂ Rt₂))
                      refine close_arm hacc hvL (validR_R1_R0_push1R hvdec) (by decide) hmd ?_
                      obtain ⟨pR, hchuR0⟩ := chuR_push1R_decTokR_R001 0 d₂ Rt₂
                      have hchuR := chu_prepend_v [(.R1, 1), (.R0, 0)]
                        (chu_prepend_u [(.R1, 0)] hchuR0)
                      refine scp_flip_RL (by decide) rfl rfl (chu_id specL L) hchuR
                        (by simp [stackRecordBitLen, recLenR_R1])
                        (by simp [stackRecordBitLen, recLenR_R1, recLenR_R0]) hmd.2 ?_
                      intro _
                      simp only [cL_mER, cL_mBL, cR_any, stackRecordBitLen, recLenR_R1, recLenR_R0,
                        sblR_push1R]
                      have hd_eq := sblR_decTokR_R001 d₂ Rt₂
                      simp only [stackRecordBitLen, recLenR_R001] at hd_eq ⊢
                      omega
                  | R0 =>
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hvdec : validR (decTokR .R0 d₂ Rt₂) = true :=
                        validR_decTokR (validR_tail hvR)
                      have hmd : MsDir (evalListCounterCfg ⟨.mER, L, (.R1, 0) :: (.R0, d₂) :: Rt₂⟩)
                          (evalListCounterCfg ⟨.mBL, L, push1R 1 (decTokR .R0 d₂ Rt₂)⟩)
                          3 Dir.left := by
                        simp only [evalListCounterCfg, encR_R1_zero, encR_decTokR_R0, encR_push1R]
                        rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                        exact raw_mER_10 (encCounterHalf specL L)
                          (encCounterHalf specR (decTokR .R0 d₂ Rt₂))
                      refine close_arm hacc hvL (validR_push1R 1 hvdec) (by decide) hmd ?_
                      obtain ⟨pR, hchuR0⟩ := chuR_push1R_decTokR_R0 1 d₂ Rt₂
                      have hchuR := chu_prepend_u [(.R1, 0)] hchuR0
                      refine scp_flip_RL (by decide) rfl rfl (chu_id specL L) hchuR
                        (by simp [stackRecordBitLen, recLenR_R1]) (by decide) hmd.2 ?_
                      intro _
                      simp only [cL_mER, cL_mBL, cR_any, sblR_push1R]
                      have hd_eq := sblR_decTokR_R0 d₂ Rt₂
                      simp only [stackRecordBitLen, recLenR_R1, recLenR_R0] at hd_eq ⊢
                      omega
          | succ d' =>
              cases d' with
              | zero =>
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have hvRt : validR Rt = true := validR_tail hvR
                  have hmd : MsDir (evalListCounterCfg ⟨.mER, L, (.R1, 1) :: Rt⟩)
                      (evalListCounterCfg ⟨.mAR, push1L 0 L, Rt⟩) 2 Dir.right := by
                    simp only [evalListCounterCfg, encL_push1L, encR_R1, pow1_one_lb]
                    rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                    exact raw_mER_11 (encCounterHalf specL L) (encCounterHalf specR Rt)
                  refine close_arm hacc (validL_push1L 0 hvL) hvRt (by decide) hmd ?_
                  refine scp_same_R (by decide) rfl rfl (chuL_push1L 0 L)
                    (by simpa [stackRecordBitLen, recLenR_R1] using chu_caseA specR [(.R1, 1)] [] Rt)
                    (by decide) (by decide) ?_
                  right; simp only [cL_mER, cL_mAR, sblL_push1L]; omega
              | succ d'' =>
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have hvR' : validR ((.R1, d'') :: Rt) = true :=
                    validR_decTokR (validR_decTokR hvR)
                  have hvdec : validR (decTokR .R1 d'' Rt) = true := validR_decTokR hvR'
                  have hmd : MsDir (evalListCounterCfg ⟨.mER, L, (.R1, d'' + 2) :: Rt⟩)
                      (evalListCounterCfg ⟨.mDL, push1L 0 L, push00R (decTokR .R1 d'' Rt)⟩)
                      4 Dir.left := by
                    simp only [evalListCounterCfg, encL_push1L, encR_push00R hvdec, pow1_one_lb]
                    rw [encR_decTokR_R1 (d'' + 2) Rt, decTokR, encR_decTokR_R1 (d'' + 1) Rt, decTokR,
                      encR_decTokR_R1 d'' Rt]
                    exact raw_mER_111 (encCounterHalf specL L)
                      (encCounterHalf specR (decTokR .R1 d'' Rt))
                  refine close_arm hacc (validL_push1L 0 hvL) (validR_push00R hvdec) (by decide) hmd ?_
                  have hchuR : ∃ rd wr p,
                      CounterHalfUpdate specR ((.R1, d'' + 2) :: Rt)
                        (push00R (decTokR .R1 d'' Rt)) rd wr p ∧
                      rd ≤ 5 ∧ wr ≤ 4 ∧ (p = true → decTokR .R1 d'' Rt ≠ []) := by
                    cases d'' with
                    | zero =>
                        obtain ⟨rd0, wr0, p0, hc0, hr0, hw0, hp0⟩ :=
                          chuR_push00R (validR_tail hvR)
                        refine ⟨3 + rd0, wr0, p0, ?_, by omega, hw0, hp0⟩
                        simpa [decTokR, stackRecordBitLen, recLenR_R1] using
                          chu_prepend_u [(.R1, 2)] hc0
                    | succ d₃ =>
                        cases d₃ with
                        | zero =>
                            have hc0 := chu_prepend_u [(.R1, 3)] (chuR_push001R 0 Rt)
                            exact ⟨4, 3, false,
                              (by simpa [decTokR, push00R, stackRecordBitLen, recLenR_R1] using hc0),
                              by decide, by decide, fun hf => by cases hf⟩
                        | succ d₄ =>
                            refine ⟨4, 3, decide (d₄ < d₄ + 4 ∧ 2 ≤ d₄ + 4), ?_, by decide,
                              by decide, fun _ => List.cons_ne_nil _ _⟩
                            refine Or.inr ⟨[], [(.R001, 0)], .R1, d₄ + 4, d₄, Rt,
                              rfl, rfl, by decide, ?_, ?_, rfl⟩
                            · simp [stackRecordBitLen, specR]
                            · simp only [stackRecordBitLen, recLenR_R001]; simp [specR]
                  obtain ⟨rdR, wrR, pR, hcR, hrdR, hwrR, hpR⟩ := hchuR
                  refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L) hcR
                    (by omega) (by omega) hmd.2 ?_
                  intro hp
                  have hne := hpR hp
                  simp only [cL_mER, cL_mDL, cR_any, sblL_push1L, sblR_push00R_ne_nil hvdec hne]
                  have hd_eq := sblR_decTokR_R1 d'' Rt
                  simp only [stackRecordBitLen, recLenR_R1] at hd_eq ⊢
                  omega
      | R0 =>
          cases d with
          | zero =>
              cases Rt with
              | nil => simp [validR] at hvR
              | cons r₂ Rt₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R0 => simp [validR] at hvR
                  | R1 =>
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hvdec : validR (decTokR .R1 d₂ Rt₂) = true :=
                        validR_decTokR (validR_tail hvR)
                      have hmd : MsDir (evalListCounterCfg ⟨.mER, L, (.R0, 0) :: (.R1, d₂) :: Rt₂⟩)
                          (evalListCounterCfg ⟨.mBL, push1L 0 L, push1R 0 (decTokR .R1 d₂ Rt₂)⟩)
                          2 Dir.left := by
                        simp only [evalListCounterCfg, encL_push1L, encR_R0_zero, encR_decTokR_R1,
                          encR_push1R, pow1_one_lb]
                        exact raw_mER_01 (encCounterHalf specL L)
                          (encCounterHalf specR (decTokR .R1 d₂ Rt₂))
                      refine close_arm hacc (validL_push1L 0 hvL) (validR_push1R 0 hvdec)
                        (by decide) hmd ?_
                      obtain ⟨rd0, wr0, hc0, hrd0, hwr0⟩ := chuR_push1R_decTokR_R1 0 d₂ Rt₂
                      have hcR := chu_prepend_u [(.R0, 0)] hc0
                      refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L) hcR
                        (by simp only [stackRecordBitLen, recLenR_R0]; omega)
                        (by omega) hmd.2 (fun hf => by cases hf)
                  | R001 =>
                      simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                      have hvdec : validR (decTokR .R001 d₂ Rt₂) = true :=
                        validR_decTokR (validR_tail hvR)
                      have hmd : MsDir (evalListCounterCfg ⟨.mER, L, (.R0, 0) :: (.R001, d₂) :: Rt₂⟩)
                          (evalListCounterCfg ⟨.mBL, push1L 0 L, push1R 2 (decTokR .R001 d₂ Rt₂)⟩)
                          6 Dir.left := by
                        simp only [evalListCounterCfg, encL_push1L, encR_R0_zero, encR_decTokR_R001,
                          encR_push1R, pow1_one_lb]
                        rw [show (2 : ℕ) + 1 = 3 by rfl, pow1_succ_lb 2, pow1_succ_lb 1, pow1_one_lb]
                        exact raw_mER_000 (encCounterHalf specL L)
                          ((1 : Fin 2) >> encCounterHalf specR (decTokR .R001 d₂ Rt₂))
                      refine close_arm hacc (validL_push1L 0 hvL) (validR_push1R 2 hvdec)
                        (by decide) hmd ?_
                      obtain ⟨pR, hc0⟩ := chuR_push1R_decTokR_R001 2 d₂ Rt₂
                      have hcR := chu_prepend_u [(.R0, 0)] hc0
                      refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L) hcR
                        (by simp [stackRecordBitLen, recLenR_R0]) (by decide) hmd.2 ?_
                      intro _
                      simp only [cL_mER, cL_mBL, cR_any, sblL_push1L, sblR_push1R]
                      have hd_eq := sblR_decTokR_R001 d₂ Rt₂
                      simp only [stackRecordBitLen, recLenR_R0, recLenR_R001] at hd_eq ⊢
                      omega
          | succ d' =>
              cases d' with
              | zero =>
                  cases Rt with
                  | nil => simp [validR] at hvR
                  | cons r₂ Rt₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | R0 | R1 => simp [validR] at hvR
                      | R001 =>
                          simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                          have hvdec : validR (decTokR .R001 d₂ Rt₂) = true :=
                            validR_decTokR (validR_tail hvR)
                          have hmd : MsDir
                              (evalListCounterCfg ⟨.mER, L, (.R0, 1) :: (.R001, d₂) :: Rt₂⟩)
                              (evalListCounterCfg ⟨.mBL, push1L 0 L,
                                (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩)
                              6 Dir.left := by
                            simp only [evalListCounterCfg, encL_push1L, encR_R0, encR_decTokR_R001,
                              encR_R1, encR_R0_zero, encR_push1R, pow1_one_lb]
                            rw [show (1 : ℕ) + 1 = 2 by rfl, pow0_succ_lb 1, pow0_one_lb,
                              pow1_succ_lb 1, pow1_one_lb]
                            exact raw_mER_000 (encCounterHalf specL L)
                              ((0 : Fin 2) >> (1 : Fin 2) >> encCounterHalf specR (decTokR .R001 d₂ Rt₂))
                          refine close_arm hacc (validL_push1L 0 hvL) (validR_R1_R0_push1R hvdec)
                            (by decide) hmd ?_
                          obtain ⟨pR, hc0⟩ := chuR_push1R_decTokR_R001 0 d₂ Rt₂
                          have hcR := chu_prepend_v [(.R1, 1), (.R0, 0)]
                            (chu_prepend_u [(.R0, 1)] hc0)
                          refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L) hcR
                            (by simp [stackRecordBitLen, recLenR_R0])
                            (by simp [stackRecordBitLen, recLenR_R1, recLenR_R0]) hmd.2 ?_
                          intro _
                          simp only [cL_mER, cL_mBL, cR_any, sblL_push1L]
                          have hd_eq := sblR_decTokR_R001 d₂ Rt₂
                          simp only [stackRecordBitLen, recLenR_R1, recLenR_R0, recLenR_R001,
                            sblR_push1R] at hd_eq ⊢
                          omega
              | succ d'' =>
                  simp only [stepMacro, Option.some.injEq] at hstep; subst hstep
                  have hvR' : validR ((.R0, d'') :: Rt) = true :=
                    validR_decTokR (validR_decTokR hvR)
                  have hvdec : validR (decTokR .R0 d'' Rt) = true := validR_decTokR hvR'
                  have hmd : MsDir (evalListCounterCfg ⟨.mER, L, (.R0, d'' + 2) :: Rt⟩)
                      (evalListCounterCfg ⟨.mBL, push1L 0 L, push1R 1 (decTokR .R0 d'' Rt)⟩)
                      6 Dir.left := by
                    simp only [evalListCounterCfg, encL_push1L, encR_decTokR_R0, decTokR,
                      encR_push1R, pow1_one_lb]
                    rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
                    exact raw_mER_000 (encCounterHalf specL L)
                      (encCounterHalf specR (decTokR .R0 d'' Rt))
                  refine close_arm hacc (validL_push1L 0 hvL) (validR_push1R 1 hvdec)
                    (by decide) hmd ?_
                  have hchuR : ∃ p, CounterHalfUpdate specR ((.R0, d'' + 2) :: Rt)
                      (push1R 1 (decTokR .R0 d'' Rt)) 3 2 p := by
                    cases d'' with
                    | zero =>
                        refine ⟨false, ?_⟩
                        simpa [decTokR, stackRecordBitLen, recLenR_R0] using
                          chu_prepend_u [(.R0, 2)] (chuR_push1R 1 Rt)
                    | succ d₃ =>
                        refine ⟨decide (d₃ < d₃ + 3 ∧ 2 ≤ d₃ + 3),
                          Or.inr ⟨[], [(.R1, 1)], .R0, d₃ + 3, d₃, Rt, rfl, rfl, by decide,
                            ?_, ?_, rfl⟩⟩
                        · simp [stackRecordBitLen, specR]
                        · simp only [stackRecordBitLen, recLenR_R1]; simp [specR]
                  obtain ⟨pR, hcR⟩ := hchuR
                  refine scp_flip_RL (by decide) rfl rfl (chuL_push1L 0 L) hcR
                    (by decide) (by decide) hmd.2 ?_
                  intro _
                  simp only [cL_mER, cL_mBL, cR_any, sblL_push1L, sblR_push1R]
                  have hd_eq := sblR_decTokR_R0 d'' Rt
                  simp only [stackRecordBitLen, recLenR_R0] at hd_eq ⊢
                  omega

theorem guarded_list_counter_step_sound :
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' →
      sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
          modeIsRight modePfxL modePfxR s s' k_step ∧
        multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  intro s s' hv hstep
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, hvR⟩, hacc⟩
  cases m with
  | mAR => exact step_mAR_sound hvL hvR hacc hstep
  | mBL => exact step_mBL_sound hvL hvR hacc hstep
  | mDL => exact step_mDL_sound hvL hvR hacc hstep
  | mER => exact step_mER_sound hvL hvR hacc hstep

theorem guarded_list_counter_halt_sound :
    ∀ s, sys.validState s = true → sys.stepMacro s = none →
      ∃ k_halt cfg_h,
        k_halt ≤ 64 ∧
        multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
        (step target_tm cfg_h).isNone := by
  intro s hv hnone
  rcases s with ⟨m, L, R⟩
  simp only [sys, validState, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hvL, hvR⟩, _⟩
  cases m with
  | mAR =>
      cases R with
      | nil => simp [sys, stepMacro] at hnone
      | cons r Rt =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 | R001 => simp [sys, stepMacro] at hnone
          | R0 =>
              cases d with
              | succ _ => simp [sys, stepMacro] at hnone
              | zero =>
                  cases Rt with
                  | nil => simp [validR] at hvR
                  | cons r₂ Rt₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | R0 => simp [validR] at hvR
                      | R001 => simp [sys, stepMacro] at hnone
                      | R1 => cases d₂ <;> simp [sys, stepMacro] at hnone
  | mBL =>
      cases L with
      | nil => simp [sys, stepMacro] at hnone
      | cons r Lt =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 | L001 => simp [sys, stepMacro] at hnone
          | L0 =>
              cases d with
              | succ _ => simp [sys, stepMacro] at hnone
              | zero =>
                  cases Lt with
                  | nil => simp [validL] at hvL
                  | cons r₂ Lt₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | L0 => simp [validL] at hvL
                      | L001 => simp [sys, stepMacro] at hnone
                      | L1 => cases d₂ <;> simp [sys, stepMacro] at hnone
  | mDL =>
      cases L with
      | nil => simp [sys, stepMacro] at hnone
      | cons r Lt =>
          rcases r with ⟨t, d⟩
          cases t with
          | L001 | L1 => simp [sys, stepMacro] at hnone
          | L0 =>
              cases d with
              | succ d' => cases d' <;> simp [sys, stepMacro] at hnone
              | zero =>
                  cases Lt with
                  | nil => simp [validL] at hvL
                  | cons r₂ Lt₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | L0 => simp [validL] at hvL
                      | L001 => cases d₂ <;> simp [sys, stepMacro] at hnone
                      | L1 =>
                          cases d₂ with
                          | succ d₂' =>
                              cases d₂' with
                              | zero => simp [sys, stepMacro] at hnone
                              | succ _ => cases R <;> simp [sys, stepMacro] at hnone
                          | zero =>
                              have hhd0 : (encCounterHalf specL Lt₂).head = 0 := by
                                apply encL_head_zero_of_not_L1
                                rintro dm tm rfl
                                have h1 := validL_tail hvL
                                simp [validL] at h1
                              have hlt : encCounterHalf specL Lt₂ =
                                  (0 : Fin 2) >> (encCounterHalf specL Lt₂).tail := by
                                rw [← hhd0]; exact (listblank_cons_head_tail _).symm
                              obtain ⟨cfg_h, hms, hhalt⟩ :=
                                raw_mDL_01_halt (encCounterHalf specL Lt₂).tail
                                  (encCounterHalf specR R)
                              refine ⟨2, cfg_h, by decide, ?_, hhalt⟩
                              simp only [evalListCounterCfg, encL_L0_zero, encL_L1_zero]
                              rw [hlt]
                              exact hms
  | mER =>
      cases R with
      | nil => simp [sys, stepMacro] at hnone
      | cons r Rt =>
          rcases r with ⟨t, d⟩
          cases t with
          | R001 => simp [sys, stepMacro] at hnone
          | R1 =>
              cases d with
              | succ d' => cases d' <;> simp [sys, stepMacro] at hnone
              | zero =>
                  cases Rt with
                  | nil => simp [sys, stepMacro] at hnone
                  | cons r₂ Rt₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | R1 => simp [validR] at hvR
                      | R001 | R0 => simp [sys, stepMacro] at hnone
          | R0 =>
              cases d with
              | zero =>
                  cases Rt with
                  | nil => simp [validR] at hvR
                  | cons r₂ Rt₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | R0 => simp [validR] at hvR
                      | R1 | R001 => simp [sys, stepMacro] at hnone
              | succ d' =>
                  cases d' with
                  | succ _ => simp [sys, stepMacro] at hnone
                  | zero =>
                      cases Rt with
                      | nil => simp [validR] at hvR
                      | cons r₂ Rt₂ =>
                          rcases r₂ with ⟨t₂, d₂⟩
                          cases t₂ with
                          | R0 | R1 => simp [validR] at hvR
                          | R001 => simp [sys, stepMacro] at hnone
-- ============================================================================
-- Section 7: Blank-Tape Entry, Orbit Witnesses, Depth, Parametric Family & Goal
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨3, by decide, ?_⟩
  let z0 : ListBlank (Fin 2) := default
  have h1 : step target_tm (init []) = some (((1 : Fin 2) >> z0) {{1}}> z0) := by
    change step target_tm (z0 {{0}}> ((0 : Fin 2) >> z0)) = _
    exact (step_R 0 1 0 1 z0 z0 rfl).1
  have h2 : step target_tm (((1 : Fin 2) >> z0) {{(1 : Fin 6)}}> z0) =
      some (((1 : Fin 2) >> z0) <{{(2 : Fin 6)}} ((1 : Fin 2) >> z0)) := by
    have hz : (((1 : Fin 2) >> z0) {{(1 : Fin 6)}}> z0) =
        (((1 : Fin 2) >> z0) {{(1 : Fin 6)}}> ((0 : Fin 2) >> z0)) := by
      simp [z0, zero_cons_default_lb]
    rw [hz]
    exact (step_R_L 1 2 0 1 ((1 : Fin 2) >> z0) z0 rfl).1
  have h3 : step target_tm (((1 : Fin 2) >> z0) <{{2}} ((1 : Fin 2) >> z0)) =
      some (z0 <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> z0)) :=
    (step_L 2 1 1 1 z0 ((1 : Fin 2) >> z0) rfl).1
  have hgoal : evalListCounterCfg sys.start =
      (z0 <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> z0)) := by
    simp only [sys, startState, evalListCounterCfg, encL_nil, encR_R1, encR_nil]
    rw [show (1 : ℕ) + 1 = 2 by rfl, pow1_succ_lb 1, pow1_one_lb]
  rw [hgoal, ms_succ, ms_succ, ms_succ, ms_zero, Option.bind_some, h1, Option.bind_some, h2,
    Option.bind_some, h3]

private theorem orbit_0_eq :
    iterGuardedMacro stepMacro 0 startState = some ⟨.mBL, [], [(.R1, 1)]⟩ := rfl
private theorem orbit_1_eq :
    iterGuardedMacro stepMacro 1 startState = some ⟨.mER, [], [(.R1, 1)]⟩ := by decide +kernel
private theorem orbit_2_eq :
    iterGuardedMacro stepMacro 2 startState = some ⟨.mAR, [(.L1, 0)], []⟩ := by decide +kernel
private theorem orbit_5_eq :
    iterGuardedMacro stepMacro 5 startState = some ⟨.mDL, [(.L1, 0)], [(.R001, 0)]⟩ := by decide +kernel

private theorem audit_modes_visited :
    ∀ m : ListCounterMode, ∃ n_m s_m,
      n_m ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧
      s_m.mode = m := by
  intro m
  cases m with
  | mBL => exact ⟨0, ⟨.mBL, [], [(.R1, 1)]⟩, by decide, orbit_0_eq, rfl⟩
  | mER => exact ⟨1, ⟨.mER, [], [(.R1, 1)]⟩, by decide, orbit_1_eq, rfl⟩
  | mAR => exact ⟨2, ⟨.mAR, [(.L1, 0)], []⟩, by decide, orbit_2_eq, rfl⟩
  | mDL => exact ⟨5, ⟨.mDL, [(.L1, 0)], [(.R001, 0)]⟩, by decide, orbit_5_eq, rfl⟩

private def s_nd_target : GLCState ListCounterMode TokL TokR :=
  ⟨.mBL, [(.L1, 0), (.L001, 4)], [(.R1, 1)]⟩

private theorem orbit_61_eq :
    iterGuardedMacro stepMacro 61 startState = some s_nd_target := by decide +kernel

private theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r :=
  ⟨61, s_nd_target, by decide, orbit_61_eq, by decide,
    (.L001, 4), by simp [s_nd_target], by simp [sys, recLenL_L001]⟩

private theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) :=
  ⟨61, s_nd_target, by decide, orbit_61_eq, by decide,
    Or.inl ⟨(.L001, 4), by simp [s_nd_target], by decide, by decide⟩⟩

private def s_sw_target : GLCState ListCounterMode TokL TokR :=
  ⟨.mER, [], [(.R001, 4)]⟩

private def s_sw_next : GLCState ListCounterMode TokL TokR :=
  ⟨.mER, [(.L001, 4)], []⟩

private theorem orbit_59_eq :
    iterGuardedMacro stepMacro 59 startState = some s_sw_target := by decide +kernel

private theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  refine ⟨59, s_sw_target, s_sw_next, 15, by decide, orbit_59_eq, rfl, by decide, ?_, ?_⟩
  · simp only [evalListCounterCfg, s_sw_target, s_sw_next, encL_nil, encL_L001, encR_R001, encR_nil]
    exact (step_mER_R001 4 default default).1
  · refine Or.inr ⟨⟨(.R001, 4), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_sw_target, topRecordBitLen, recLenR_R001]; decide

private def altPairR : ℕ → List (TokR × ℕ)
  | 0 => []
  | n + 1 => (.R001, 0) :: (.R1, 0) :: altPairR n

private theorem validR_altPairR : ∀ n : ℕ, validR (altPairR n) = true
  | 0 => rfl
  | n + 1 => by
      have ih := validR_altPairR n
      cases n with
      | zero => rfl
      | succ n' => simpa [altPairR, validR] using ih

private theorem length_altPairR : ∀ n : ℕ, (altPairR n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [altPairR, length_altPairR n]; omega

private theorem unbounded_valid_depth (D : ℕ) :
    ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  refine ⟨⟨.mER, [], altPairR D⟩, ?_, by simp [length_altPairR D]; omega⟩
  cases D with
  | zero => decide
  | succ D' =>
      have hv : validR (altPairR (D' + 1)) = true := validR_altPairR (D' + 1)
      have hr : rKeyR (altPairR (D' + 1)) = 3 := rfl
      simp only [sys, validState, validL, hv, hr, dfaFoldL]
      decide

private def s_fam (n : ℕ) : GLCState ListCounterMode TokL TokR :=
  ⟨.mER, [], [(.R001, n)]⟩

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
  refine ⟨by simp only [sys, validState, s_fam, validL, validR, rKeyR, dfaFoldL]; decide,
    ⟨.mER, [(.L001, n)], []⟩, 3 * (n + 1), rfl, by omega, ?_, ?_⟩
  · simp only [evalListCounterCfg, s_fam, encL_nil, encL_L001, encR_R001, encR_nil]
    exact (step_mER_R001 n default default).1
  · refine Or.inr ⟨⟨(.R001, n), [], rfl, Or.inl ⟨[], by simp, by simp [stackRecordBitLen], rfl⟩⟩, ?_⟩
    simp only [sys, s_fam, topRecordBitLen, recLenR_R001]
    omega

-- ============================================================================
-- Section 8: Remaining Audit Obligations & Goal Theorem
-- ============================================================================

private theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes :=
  ⟨[.mAR, .mBL, .mDL, .mER], by decide, by decide, by decide, fun m => by cases m <;> simp⟩

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) :=
  ⟨[.L001, .L0, .L1], [.R001, .R0, .R1],
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    fun t => by cases t <;> simp,
    fun t => by cases t <;> simp⟩

private theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

private theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

private theorem audit_modes_oriented :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m with
  | mAR => exact ⟨by decide, by decide, 0, fun _ _ => rfl⟩
  | mBL => exact ⟨by decide, by decide, 1, fun _ _ => rfl⟩
  | mDL => exact ⟨by decide, by decide, 3, fun _ _ => rfl⟩
  | mER => exact ⟨by decide, by decide, 4, fun _ _ => rfl⟩

private theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨mergedL_of_validL hv.1.1, mergedR_of_validR hv.1.2,
    anchoredL_of_validL hv.1.1, anchoredR_of_validR hv.1.2⟩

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
    audit_modes_oriented, audit_canonical, evalListCounterCfg_inj,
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

end BusyBeaver.M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD.PriorGuarded
