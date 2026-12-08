/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import Mathlib.Tactic.Ring

/-!
# Busy Beaver Machine `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` — `has_guarded_list_counter_reduction` (`HasGuardedListCounterReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH.PriorGuarded

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- ============================================================================
-- Section 1: Purely Symbolic Guarded List-Counter System (`sys`)
-- ============================================================================
-- Machine (`1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---`):
-- - 5 nullary modes (`mAL, mEL, mBR, mCR, mDR`), zero mode cushions (`modePfxL = modePfxR = []`),
--   eliminating raw TM state `F = 5`.
-- - ALL 6/6 tokens have `stride = 1` (ZERO `stride = 0` tokens on EITHER side!).
--   Exact canonical prefix-free `{01, 0, 1}` parse on BOTH sides.
-- - Unilateral exact `D = 0` `Post*` 8-state subset-DFA on `L` unconditionally forbids
--   the 6-bit factor `[0, 0, 1, 0, 0, 1]` (`IsTrulyNowhereDenseFamily` on `L`, `Or.inl`).

inductive ListCounterMode
  | mAL
  | mEL
  | mBR
  | mCR
  | mDR
  deriving DecidableEq, Repr

inductive TokL
  | L01
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R01
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L01 => [0, 1]
    | .L0 => [0]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset
    | .L01 => 1
    | .L0 => 2
    | .L1 => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R01 => [0, 1]
    | .R0 => [0]
    | .R1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset
    | .R01 => 1
    | .R0 => 2
    | .R1 => 1

/-- 8-state minimal subset-DFA of the exact `D = 0` `Post*` pushdown automaton on `L`:
    - `s0`: dead sink (`∅`)
    - `s1`: `{B}` (`mBR`)
    - `s2`: `{C}` (`mCR`)
    - `s3`: `{D}` (`mDR`)
    - `s4`: `{BOT, C, D}` (accepting)
    - `s5`: `{B, BOT, C, D}` (accepting)
    - `s6`: `{A, B, BOT, C, D}` (accepting)
    - `s7`: `{A, B, BOT, C, D, E, F}` (`mAL`, `mEL`, accepting) -/
inductive DfaState
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7
  deriving DecidableEq, Repr

def dfaIsAcc : DfaState → Bool
  | .s0 => false
  | .s1 => false
  | .s2 => false
  | .s3 => false
  | .s4 => true
  | .s5 => true
  | .s6 => true
  | .s7 => true

def dfaStep (st : DfaState) (b : Fin 2) : DfaState :=
  if b == 0 then
    match st with
    | .s0 => .s0
    | .s1 => .s2
    | .s2 => .s3
    | .s3 => .s2
    | .s4 => .s4
    | .s5 => .s4
    | .s6 => .s4
    | .s7 => .s5
  else
    match st with
    | .s0 => .s0
    | .s1 => .s6
    | .s2 => .s1
    | .s3 => .s0
    | .s4 => .s1
    | .s5 => .s6
    | .s6 => .s7
    | .s7 => .s7

def modeDfaInit : ListCounterMode → DfaState
  | .mAL => .s7
  | .mEL => .s7
  | .mBR => .s1
  | .mCR => .s2
  | .mDR => .s3

/-- `O(1)` DFA transition across a single encoded `TokL × ℕ` record (pure `d % 2` / `match`). -/
def dfaStepRec (st : DfaState) (r : TokL × ℕ) : DfaState :=
  match r.1 with
  | .L0 =>
      match st with
      | .s0 => .s0
      | .s1 => if r.2 % 2 == 0 then .s3 else .s2
      | .s2 => if r.2 % 2 == 0 then .s2 else .s3
      | .s3 => if r.2 % 2 == 0 then .s3 else .s2
      | .s4 => .s4
      | .s5 => .s4
      | .s6 => .s4
      | .s7 => .s4
  | .L1 =>
      match st with
      | .s0 => .s0
      | .s3 => .s0
      | .s1 => match r.2 with | 0 => .s6 | _ + 1 => .s7
      | .s5 => match r.2 with | 0 => .s6 | _ + 1 => .s7
      | .s2 => match r.2 with | 0 => .s1 | 1 => .s6 | _ + 2 => .s7
      | .s4 => match r.2 with | 0 => .s1 | 1 => .s6 | _ + 2 => .s7
      | .s6 => .s7
      | .s7 => .s7
  | .L01 =>
      match st with
      | .s0 => .s0
      | .s2 => .s0
      | .s1 => .s1
      | .s3 => .s1
      | .s4 => .s1
      | .s5 => .s1
      | .s6 => .s1
      | .s7 => match r.2 with | 0 => .s6 | _ + 1 => .s1

def dfaRunL : DfaState → List (TokL × ℕ) → DfaState
  | st, [] => st
  | st, r :: rs => dfaRunL (dfaStepRec st r) rs

/-- Canonical validity predicate on `L` (explicit constructor matches, ZERO wildcards). -/
def validCanonL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L01, _)] => true
  | [(.L1, _)] => true
  | [(.L0, _)] => false
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L01, _) :: (.L0, d₂) :: rest => validCanonL ((.L0, d₂) :: rest)
  | (.L01, _) :: (.L1, d₂) :: rest => validCanonL ((.L1, d₂) :: rest)
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L1, _) :: (.L0, d₂) :: rest => validCanonL ((.L0, d₂) :: rest)
  | (.L1, _) :: (.L01, d₂) :: rest => validCanonL ((.L01, d₂) :: rest)
  | (.L0, _) :: (.L1, d₂) :: rest => validCanonL ((.L1, d₂) :: rest)
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L0, _) :: (.L01, _) :: _ => false

/-- Canonical validity predicate on `R` (explicit constructor matches, ZERO wildcards). -/
def validCanonR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R01, _)] => true
  | [(.R1, _)] => true
  | [(.R0, _)] => false
  | (.R01, _) :: (.R01, _) :: _ => false
  | (.R01, _) :: (.R0, d₂) :: rest => validCanonR ((.R0, d₂) :: rest)
  | (.R01, _) :: (.R1, d₂) :: rest => validCanonR ((.R1, d₂) :: rest)
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R1, _) :: (.R0, d₂) :: rest => validCanonR ((.R0, d₂) :: rest)
  | (.R1, _) :: (.R01, d₂) :: rest => validCanonR ((.R01, d₂) :: rest)
  | (.R0, _) :: (.R1, d₂) :: rest => validCanonR ((.R1, d₂) :: rest)
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R0, _) :: (.R01, _) :: _ => false

/-- Purely symbolic state validity predicate (completely isolated from `stepMacro`). -/
def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validCanonL s.L && validCanonR s.R && dfaIsAcc (dfaRunL (modeDfaInit s.mode) s.L)

-- O(1) non-recursive canonical push combinators on `L` (ZERO wildcards on `TokL`!)
def push01L (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | n' + 1 =>
      match L with
      | [] => [(.L01, n')]
      | (.L01, d) :: rest => (.L01, d + n' + 1) :: rest
      | (.L0, d) :: rest => (.L01, n') :: (.L0, d) :: rest
      | (.L1, d) :: rest => (.L01, n') :: (.L1, d) :: rest

def push1nL (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | n' + 1 =>
      match L with
      | [] => [(.L1, n')]
      | (.L1, d) :: rest => (.L1, d + n' + 1) :: rest
      | (.L0, d) :: rest => (.L1, n') :: (.L0, d) :: rest
      | (.L01, d) :: rest => (.L1, n') :: (.L01, d) :: rest

def push0_1L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L1, 0) :: rest => push01L 1 rest
  | (.L1, d + 1) :: rest => (.L01, 0) :: (.L1, d) :: rest
  | (.L01, 0) :: rest => (.L0, 0) :: push1nL 1 rest
  | (.L01, d + 1) :: rest => (.L0, 0) :: (.L1, 0) :: (.L01, d) :: rest

def push0nL (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | 1 => push0_1L L
  | m + 2 =>
      match L with
      | [] => []
      | (.L0, d) :: rest => (.L0, d + m + 2) :: rest
      | (.L1, d) :: rest => (.L0, m) :: (.L1, d) :: rest
      | (.L01, 0) :: rest => (.L0, m + 1) :: push1nL 1 rest
      | (.L01, d + 1) :: rest => (.L0, m + 1) :: (.L1, 0) :: (.L01, d) :: rest

-- O(1) non-recursive canonical push combinators on `R` (ZERO wildcards on `TokR`!)
def push01R (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => R
  | n' + 1 =>
      match R with
      | [] => [(.R01, n')]
      | (.R01, d) :: rest => (.R01, d + n' + 1) :: rest
      | (.R0, d) :: rest => (.R01, n') :: (.R0, d) :: rest
      | (.R1, d) :: rest => (.R01, n') :: (.R1, d) :: rest

def push1nR (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => R
  | n' + 1 =>
      match R with
      | [] => [(.R1, n')]
      | (.R1, d) :: rest => (.R1, d + n' + 1) :: rest
      | (.R0, d) :: rest => (.R1, n') :: (.R0, d) :: rest
      | (.R01, d) :: rest => (.R1, n') :: (.R01, d) :: rest

def push0_1R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | (.R1, 0) :: rest => push01R 1 rest
  | (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest
  | (.R01, 0) :: rest => (.R0, 0) :: push1nR 1 rest
  | (.R01, d + 1) :: rest => (.R0, 0) :: (.R1, 0) :: (.R01, d) :: rest

def push0nR (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => R
  | 1 => push0_1R R
  | m + 2 =>
      match R with
      | [] => []
      | (.R0, d) :: rest => (.R0, d + m + 2) :: rest
      | (.R1, d) :: rest => (.R0, m) :: (.R1, d) :: rest
      | (.R01, 0) :: rest => (.R0, m + 1) :: push1nR 1 rest
      | (.R01, d + 1) :: rest => (.R0, m + 1) :: (.R1, 0) :: (.R01, d) :: rest

/-- Purely symbolic guarded list-counter macro step function (`stepMacro`).
    All compound passive `L` writes are in explicit normal form (`r :: ... :: push0_1L / push0nL / push01L`),
    eliminating `_sparseCasesOn` wildcards and making `CounterHalfUpdate` 1-line per branch! -/
def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mEL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], push1nR 1 s.R⟩
      | (.L01, d) :: Ls => some ⟨.mEL, Ls, push01R (d + 1) s.R⟩
      | (.L1, d) :: Ls =>
          if d % 2 == 0 then
            some ⟨.mAL, Ls, push0nR (d + 1) s.R⟩
          else
            some ⟨.mEL, Ls, push0nR (d + 1) s.R⟩
      | (.L0, d) :: Ls =>
          some ⟨.mBR, push1nL 1 (push0nL d Ls), push1nR 1 s.R⟩
  | .mAL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], s.R⟩
      | (.L0, d) :: Ls =>
          some ⟨.mBR, (.L1, 0) :: push0nL (d + 1) Ls, s.R⟩
      | (.L01, 0) :: Ls =>
          some ⟨.mBR, push1nL 2 Ls, s.R⟩
      | (.L01, d + 1) :: Ls =>
          some ⟨.mBR, (.L1, 1) :: (.L01, d) :: Ls, s.R⟩
      | (.L1, d) :: Ls =>
          if d % 2 == 0 then
            some ⟨.mEL, Ls, push0nR (d + 1) s.R⟩
          else
            some ⟨.mAL, Ls, push0nR (d + 1) s.R⟩
  | .mBR =>
      match s.R with
      | [] => some ⟨.mAL, (.L1, 0) :: push01L 1 s.L, [(.R1, 0)]⟩
      | (.R01, d) :: Rs => some ⟨.mBR, push01L (d + 1) s.L, Rs⟩
      | (.R0, 0) :: Rs => some ⟨.mDR, push01L 1 s.L, Rs⟩
      | (.R0, 1) :: (.R1, 0) :: Rs2 =>
          some ⟨.mAL, (.L1, 0) :: push01L 1 s.L, push0_1R Rs2⟩
      | (.R0, 1) :: (.R1, d1 + 1) :: Rs2 =>
          some ⟨.mAL, (.L1, 0) :: push01L 1 s.L, push0_1R ((.R1, d1) :: Rs2)⟩
      | (.R0, 1) :: [] => none
      | (.R0, 1) :: (.R0, _) :: _ => none
      | (.R0, 1) :: (.R01, _) :: _ => none
      | (.R0, d + 2) :: Rs =>
          some ⟨.mAL, (.L1, 0) :: push01L 1 s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R1, _ + 1) :: _ => none
      | (.R1, 0) :: [] => some ⟨.mBR, (.L1, 1) :: push0_1L s.L, []⟩
      | (.R1, 0) :: (.R01, 0) :: Rs2 =>
          some ⟨.mAL, push0_1L s.L, push0nR 2 Rs2⟩
      | (.R1, 0) :: (.R01, d2 + 1) :: Rs2 =>
          some ⟨.mAL, push0_1L s.L, push0nR 2 ((.R01, d2) :: Rs2)⟩
      | (.R1, 0) :: (.R0, 0) :: Rs2 =>
          some ⟨.mBR, (.L1, 1) :: push0_1L s.L, Rs2⟩
      | (.R1, 0) :: (.R0, 1) :: Rs2 =>
          some ⟨.mCR, (.L1, 2) :: push0_1L s.L, Rs2⟩
      | (.R1, 0) :: (.R0, 2) :: Rs2 =>
          some ⟨.mDR, (.L01, 0) :: (.L1, 1) :: push0_1L s.L, Rs2⟩
      | (.R1, 0) :: (.R0, 3) :: (.R1, 0) :: Rs3 =>
          some ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0_1L s.L, push0_1R Rs3⟩
      | (.R1, 0) :: (.R0, 3) :: (.R1, d3 + 1) :: Rs3 =>
          some ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0_1L s.L, push0_1R ((.R1, d3) :: Rs3)⟩
      | (.R1, 0) :: (.R0, 3) :: [] => none
      | (.R1, 0) :: (.R0, 3) :: (.R0, _) :: _ => none
      | (.R1, 0) :: (.R0, 3) :: (.R01, _) :: _ => none
      | (.R1, 0) :: (.R0, d2 + 4) :: Rs2 =>
          some ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0_1L s.L, push1nR 1 (push0nR d2 Rs2)⟩
      | (.R1, 0) :: (.R1, _) :: _ => none
  | .mCR =>
      match s.R with
      | [] => some ⟨.mAL, (.L1, 0) :: push0_1L s.L, [(.R1, 0)]⟩
      | (.R01, d) :: Rs => some ⟨.mCR, push0nL (2 * (d + 1)) s.L, Rs⟩
      | (.R0, 0) :: (.R1, 0) :: Rs2 =>
          some ⟨.mAL, (.L1, 0) :: push0_1L s.L, push0_1R Rs2⟩
      | (.R0, 0) :: (.R1, d1 + 1) :: Rs2 =>
          some ⟨.mAL, (.L1, 0) :: push0_1L s.L, push0_1R ((.R1, d1) :: Rs2)⟩
      | (.R0, 0) :: [] => none
      | (.R0, 0) :: (.R0, _) :: _ => none
      | (.R0, 0) :: (.R01, _) :: _ => none
      | (.R0, d + 1) :: Rs =>
          some ⟨.mAL, (.L1, 0) :: push0_1L s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R1, 0) :: Rs => some ⟨.mBR, push0_1L s.L, Rs⟩
      | (.R1, 1) :: Rs => some ⟨.mBR, push0_1L s.L, (.R1, 0) :: Rs⟩
      | (.R1, _ + 2) :: _ => none
  | .mDR =>
      match s.R with
      | [] => some ⟨.mAL, push1nL 1 s.L, [(.R1, 0)]⟩
      | (.R01, 0) :: Rs => some ⟨.mAL, push1nL 1 s.L, push0_1R Rs⟩
      | (.R01, d + 1) :: Rs => some ⟨.mAL, push1nL 1 s.L, push0_1R ((.R01, d) :: Rs)⟩
      | (.R0, d) :: Rs => some ⟨.mAL, push1nL 1 s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R1, 0) :: Rs => some ⟨.mCR, push0_1L s.L, Rs⟩
      | (.R1, 1) :: Rs => some ⟨.mCR, push0_1L s.L, (.R1, 0) :: Rs⟩
      | (.R1, 2) :: [] => some ⟨.mBR, (.L1, 1) :: push0nL 3 s.L, []⟩
      | (.R1, 2) :: (.R01, 0) :: Rs2 =>
          some ⟨.mAL, push0nL 3 s.L, push0nR 2 Rs2⟩
      | (.R1, 2) :: (.R01, d2 + 1) :: Rs2 =>
          some ⟨.mAL, push0nL 3 s.L, push0nR 2 ((.R01, d2) :: Rs2)⟩
      | (.R1, 2) :: (.R0, 0) :: Rs2 =>
          some ⟨.mBR, (.L1, 1) :: push0nL 3 s.L, Rs2⟩
      | (.R1, 2) :: (.R0, 1) :: Rs2 =>
          some ⟨.mCR, (.L1, 2) :: push0nL 3 s.L, Rs2⟩
      | (.R1, 2) :: (.R0, 2) :: Rs2 =>
          some ⟨.mDR, (.L01, 0) :: (.L1, 1) :: push0nL 3 s.L, Rs2⟩
      | (.R1, 2) :: (.R0, 3) :: (.R1, 0) :: Rs3 =>
          some ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0nL 3 s.L, push0_1R Rs3⟩
      | (.R1, 2) :: (.R0, 3) :: (.R1, d3 + 1) :: Rs3 =>
          some ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0nL 3 s.L, push0_1R ((.R1, d3) :: Rs3)⟩
      | (.R1, 2) :: (.R0, 3) :: [] => none
      | (.R1, 2) :: (.R0, 3) :: (.R0, _) :: _ => none
      | (.R1, 2) :: (.R0, 3) :: (.R01, _) :: _ => none
      | (.R1, 2) :: (.R0, d2 + 4) :: Rs2 =>
          some ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0nL 3 s.L, push1nR 1 (push0nR d2 Rs2)⟩
      | (.R1, 2) :: (.R1, _) :: _ => none
      | (.R1, _ + 3) :: _ => none

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mBR, [(.L1, 0)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def modeIsRight : ListCounterMode → Bool
  | .mAL => false
  | .mEL => false
  | .mBR => true
  | .mCR => true
  | .mDR => true

def modePfxL : ListCounterMode → List (Fin 2)
  | .mAL => []
  | .mEL => []
  | .mBR => []
  | .mCR => []
  | .mDR => []

def modePfxR : ListCounterMode → List (Fin 2)
  | .mAL => []
  | .mEL => []
  | .mBR => []
  | .mCR => []
  | .mDR => []

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAL => (encCounterHalf specL s.L) <{{0}} (encCounterHalf specR s.R)
  | .mEL => (encCounterHalf specL s.L) <{{4}} (encCounterHalf specR s.R)
  | .mBR => (encCounterHalf specL s.L) {{1}}> (encCounterHalf specR s.R)
  | .mCR => (encCounterHalf specL s.L) {{2}}> (encCounterHalf specR s.R)
  | .mDR => (encCounterHalf specL s.L) {{3}}> (encCounterHalf specR s.R)

-- ============================================================================
-- Section 2: `ListBlank` Basics, Bit Lengths, & Encodings
-- ============================================================================

private theorem list_pow_zero (w : List (Fin 2)) : w ^ (0 : ℕ) = [] := rfl
private theorem list_pow_one (w : List (Fin 2)) : w ^ (1 : ℕ) = w := List.append_nil w
private theorem list_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl

private theorem list_pow_add (w : List (Fin 2)) (a b : ℕ) : w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ a ih =>
      rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

private theorem list_pow_len (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero]
  | succ n ih =>
      rw [list_pow_succ_left, List.length_append, ih]
      ring

private theorem append_assoc_lb (u v : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (u ++ v) +> t = u +> (v +> t) := by
  induction u with
  | nil => rfl
  | cons a us ih =>
      change a >> ((us ++ v) +> t) = a >> (us +> (v +> t))
      rw [ih]

private theorem zero_cons_default_lb : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default :=
  zero_cons_default

private theorem zeros_pow_default (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2))) = default
      rw [ih, zero_cons_default_lb]

private theorem cons_inj_lb {a b : Fin 2} {s t : ListBlank (Fin 2)}
    (h : a >> s = b >> t) : a = b ∧ s = t := by
  constructor
  · have h1 := congrArg ListBlank.head h
    simpa [ListBlank.head_cons] using h1
  · have h2 := congrArg ListBlank.tail h
    simpa [ListBlank.tail_cons] using h2

private theorem evalRecL_L01 (d : ℕ) : evalCounterRecord specL (.L01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]
private theorem evalRecL_L0 (d : ℕ) : evalCounterRecord specL (.L0, d) = ([0] : List (Fin 2)) ^ (d + 2) := by
  simp [evalCounterRecord, specL]
private theorem evalRecL_L1 (d : ℕ) : evalCounterRecord specL (.L1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specL]

private theorem evalRecR_R01 (d : ℕ) : evalCounterRecord specR (.R01, d) = ([0, 1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]
private theorem evalRecR_R0 (d : ℕ) : evalCounterRecord specR (.R0, d) = ([0] : List (Fin 2)) ^ (d + 2) := by
  simp [evalCounterRecord, specR]
private theorem evalRecR_R1 (d : ℕ) : evalCounterRecord specR (.R1, d) = ([1] : List (Fin 2)) ^ (d + 1) := by
  simp [evalCounterRecord, specR]

private theorem recLenL_L01 (d : ℕ) : recordBitLen specL (.L01, d) = 2 * (d + 1) := by
  simp [recordBitLen, evalRecL_L01, list_pow_len]; ring
private theorem recLenL_L0 (d : ℕ) : recordBitLen specL (.L0, d) = d + 2 := by
  simp [recordBitLen, evalRecL_L0, list_pow_len]
private theorem recLenL_L1 (d : ℕ) : recordBitLen specL (.L1, d) = d + 1 := by
  simp [recordBitLen, evalRecL_L1, list_pow_len]

private theorem recLenR_R01 (d : ℕ) : recordBitLen specR (.R01, d) = 2 * (d + 1) := by
  simp [recordBitLen, evalRecR_R01, list_pow_len]; ring
private theorem recLenR_R0 (d : ℕ) : recordBitLen specR (.R0, d) = d + 2 := by
  simp [recordBitLen, evalRecR_R0, list_pow_len]
private theorem recLenR_R1 (d : ℕ) : recordBitLen specR (.R1, d) = d + 1 := by
  simp [recordBitLen, evalRecR_R1, list_pow_len]

private theorem strideL_L01 : specL.stride .L01 = 1 := rfl
private theorem strideL_L0  : specL.stride .L0  = 1 := rfl
private theorem strideL_L1  : specL.stride .L1  = 1 := rfl
private theorem bodyLenL_L01 : (specL.body .L01).length = 2 := rfl
private theorem bodyLenL_L0  : (specL.body .L0).length  = 1 := rfl
private theorem bodyLenL_L1  : (specL.body .L1).length  = 1 := rfl

private theorem strideR_R01 : specR.stride .R01 = 1 := rfl
private theorem strideR_R0  : specR.stride .R0  = 1 := rfl
private theorem strideR_R1  : specR.stride .R1  = 1 := rfl
private theorem bodyLenR_R01 : (specR.body .R01).length = 2 := rfl
private theorem bodyLenR_R0  : (specR.body .R0).length  = 1 := rfl
private theorem bodyLenR_R1  : (specR.body .R1).length  = 1 := rfl

private theorem encL_nil : encCounterHalf specL ([] : List (TokL × ℕ)) = default := rfl
private theorem encL_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L01, d) :: Ls) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L01]
private theorem encL_L0 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L0, d) :: Ls) =
      (([0] : List (Fin 2)) ^ (d + 2)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L0]
private theorem encL_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encCounterHalf specL ((.L1, d) :: Ls) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specL Ls := by
  simp [encCounterHalf, evalRecL_L1]

private theorem encR_nil : encCounterHalf specR ([] : List (TokR × ℕ)) = default := rfl
private theorem encR_R01 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.R01, d) :: Rs) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR Rs := by
  simp [encCounterHalf, evalRecR_R01]
private theorem encR_R0 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.R0, d) :: Rs) =
      (([0] : List (Fin 2)) ^ (d + 2)) +> encCounterHalf specR Rs := by
  simp [encCounterHalf, evalRecR_R0]
private theorem encR_R1 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encCounterHalf specR ((.R1, d) :: Rs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encCounterHalf specR Rs := by
  simp [encCounterHalf, evalRecR_R1]

private theorem bitLen_cons {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (r : Tok × ℕ) (xs : List (Tok × ℕ)) :
    stackRecordBitLen spec (r :: xs) = recordBitLen spec r + stackRecordBitLen spec xs := rfl

private theorem bitLen_nil {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) :
    stackRecordBitLen spec [] = 0 := rfl

private theorem glcEffCushionLen_nil {Tok : Type*} (X : List (Tok × ℕ)) :
    glcEffCushionLen ([] : List (Fin 2)) X = 0 := by
  cases X <;> rfl

-- ============================================================================
-- Section 3: Stack Combinator Soundness (`validCanon*`, `enc*`, `bitLen*`)
-- ============================================================================

private theorem validCanonL_tail {r : TokL × ℕ} {Ls : List (TokL × ℕ)}
    (h : validCanonL (r :: Ls) = true) : validCanonL Ls = true := by
  rcases r with ⟨t, d⟩
  cases Ls with
  | nil => rfl
  | cons r₂ rest =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t <;> cases t₂ <;> simp [validCanonL] at h ⊢ <;> exact h

private theorem validCanonL_of_L0_cons {d : ℕ} {Ls : List (TokL × ℕ)}
    (h : validCanonL ((.L0, d) :: Ls) = true) :
    ∃ d₂ rest, Ls = (.L1, d₂) :: rest ∧ validCanonL ((.L1, d₂) :: rest) = true := by
  cases Ls with
  | nil => simp [validCanonL] at h
  | cons r₂ rest =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t₂ with
      | L1 => exact ⟨d₂, rest, rfl, by simpa [validCanonL] using h⟩
      | L0 => simp [validCanonL] at h
      | L01 => simp [validCanonL] at h

private theorem validCanonL_push01L (n : ℕ) {L : List (TokL × ℕ)} (h : validCanonL L = true) :
    validCanonL (push01L n L) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simp [push01L, validCanonL] at h ⊢ <;> exact h
          | L0 => simpa [push01L, validCanonL] using h
          | L1 => simpa [push01L, validCanonL] using h

private theorem encL_push01L (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (push01L n L) =
      (([0, 1] : List (Fin 2)) ^ n) +> encCounterHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => simp [push01L, encL_L01, encL_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              simp only [push01L, encL_L01]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add ([0, 1] : List (Fin 2)), append_assoc_lb]
          | L0 => simp [push01L, encL_L01]
          | L1 => simp [push01L, encL_L01]

private theorem bitLen_push01L (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (push01L n L) = 2 * n + stackRecordBitLen specL L := by
  cases n with
  | zero => simp [push01L]
  | succ n' =>
      cases L with
      | nil => simp [push01L, bitLen_cons, bitLen_nil, recLenL_L01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with | L01 => simp [push01L, bitLen_cons, recLenL_L01]; omega | L0 => simp [push01L, bitLen_cons, recLenL_L01] | L1 => simp [push01L, bitLen_cons, recLenL_L01]

private theorem validCanonL_push1nL (n : ℕ) {L : List (TokL × ℕ)} (h : validCanonL L = true) :
    validCanonL (push1nL n L) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simp [push1nL, validCanonL] at h ⊢ <;> exact h
          | L0 => simpa [push1nL, validCanonL] using h
          | L01 => simpa [push1nL, validCanonL] using h

private theorem encL_push1nL (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (push1nL n L) =
      (([1] : List (Fin 2)) ^ n) +> encCounterHalf specL L := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases L with
      | nil => simp [push1nL, encL_L1, encL_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [push1nL, encL_L1]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add ([1] : List (Fin 2)), append_assoc_lb]
          | L0 => simp [push1nL, encL_L1]
          | L01 => simp [push1nL, encL_L1]

private theorem bitLen_push1nL (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (push1nL n L) = n + stackRecordBitLen specL L := by
  cases n with
  | zero => simp [push1nL]
  | succ n' =>
      cases L with
      | nil => simp [push1nL, bitLen_cons, bitLen_nil, recLenL_L1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with | L1 => simp [push1nL, bitLen_cons, recLenL_L1]; omega | L0 => simp [push1nL, bitLen_cons, recLenL_L1] | L01 => simp [push1nL, bitLen_cons, recLenL_L1]

private theorem push1nL_head_L1 (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ d' rest', push1nL (n + 1) L = (.L1, d') :: rest' := by
  cases L with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact ⟨d + n + 1, rest, rfl⟩
      | L0 => exact ⟨n, (.L0, d) :: rest, rfl⟩
      | L01 => exact ⟨n, (.L01, d) :: rest, rfl⟩

private theorem push01L_head_L01 (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ d' rest', push01L (n + 1) L = (.L01, d') :: rest' := by
  cases L with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 => exact ⟨d + n + 1, rest, rfl⟩
      | L0 => exact ⟨n, (.L0, d) :: rest, rfl⟩
      | L1 => exact ⟨n, (.L1, d) :: rest, rfl⟩

private theorem validCanonL_push0_1L {L : List (TokL × ℕ)} (h : validCanonL L = true) :
    validCanonL (push0_1L L) = true := by
  cases L with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          obtain ⟨d₂, rest₂, rfl, h2⟩ := validCanonL_of_L0_cons h
          simpa [push0_1L, validCanonL] using h2
      | L1 =>
          cases d with
          | zero => exact validCanonL_push01L 1 (validCanonL_tail h)
          | succ d' =>
              have hrest : validCanonL ((.L1, d') :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons r₂ rest₂ =>
                    rcases r₂ with ⟨t₂, d₂⟩
                    cases t₂ <;> simp [validCanonL] at h ⊢ <;> exact h
              simpa [push0_1L, validCanonL] using hrest
      | L01 =>
          cases d with
          | zero =>
              have hv := validCanonL_push1nL 1 (validCanonL_tail h)
              obtain ⟨d', rest', heq⟩ := push1nL_head_L1 0 rest
              simp only [push0_1L, heq]
              simpa [validCanonL, heq] using hv
          | succ d' =>
              have hrest : validCanonL ((.L01, d') :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons r₂ rest₂ =>
                    rcases r₂ with ⟨t₂, d₂⟩
                    cases t₂ <;> simp [validCanonL] at h ⊢ <;> exact h
              simpa [push0_1L, validCanonL] using hrest

private theorem encL_push0_1L (L : List (TokL × ℕ)) :
    encCounterHalf specL (push0_1L L) = (0 : Fin 2) >> encCounterHalf specL L := by
  cases L with
  | nil => exact zero_cons_default_lb.symm
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [push0_1L, encL_L0]
          rw [show d + 1 + 2 = 1 + (d + 2) by omega, list_pow_add ([0] : List (Fin 2)), append_assoc_lb]
          rfl
      | L1 =>
          cases d with
          | zero =>
              simp only [push0_1L, encL_push01L, encL_L1, list_pow_one]
              rfl
          | succ d' =>
              simp only [push0_1L, encL_L01, encL_L1]
              conv_rhs => rw [show d' + 1 + 1 = 1 + (d' + 1) by omega,
                list_pow_add ([1] : List (Fin 2)), append_assoc_lb]
              rfl
      | L01 =>
          cases d with
          | zero =>
              simp only [push0_1L, encL_L0, encL_push1nL, encL_L01, list_pow_one]
              rfl
          | succ d' =>
              simp only [push0_1L, encL_L0, encL_L1, encL_L01]
              conv_rhs => rw [show d' + 1 + 1 = 1 + (d' + 1) by omega,
                list_pow_add ([0, 1] : List (Fin 2)), append_assoc_lb]
              rfl

private theorem bitLen_push0_1L (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (push0_1L L) =
      if L = [] then 0 else 1 + stackRecordBitLen specL L := by
  cases L with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 => simp [push0_1L, bitLen_cons, recLenL_L0]; try omega
      | L1 =>
          cases d with
          | zero => simp [push0_1L, bitLen_push01L, bitLen_cons, recLenL_L1]; try omega
          | succ d' => simp [push0_1L, bitLen_cons, recLenL_L01, recLenL_L1]; try omega
      | L01 =>
          cases d with
          | zero => simp [push0_1L, bitLen_cons, recLenL_L0, recLenL_L01, bitLen_push1nL]; try omega
          | succ d' => simp [push0_1L, bitLen_cons, recLenL_L0, recLenL_L1, recLenL_L01]; try omega

private theorem push0_1L_not_L1 (L : List (TokL × ℕ)) :
    ∀ d rest, push0_1L L ≠ (.L1, d) :: rest := by
  cases L with
  | nil => intro d rest; simp [push0_1L]
  | cons r rs =>
      rcases r with ⟨t, d₀⟩
      cases t with
      | L0 => intro d rest; simp [push0_1L]
      | L1 =>
          cases d₀ with
          | zero =>
              obtain ⟨d', rest', heq⟩ := push01L_head_L01 0 rs
              intro d rest; simp [push0_1L, heq]
          | succ d' => intro d rest; simp [push0_1L]
      | L01 =>
          cases d₀ with
          | zero => intro d rest; simp [push0_1L]
          | succ d' => intro d rest; simp [push0_1L]

private theorem validCanonL_cons_L1_of_not_L1 {k : ℕ} {X : List (TokL × ℕ)}
    (hX : validCanonL X = true) (hnot : ∀ d rest, X ≠ (.L1, d) :: rest) :
    validCanonL ((.L1, k) :: X) = true := by
  cases X with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hnot d rest)
      | L0 => simpa [validCanonL] using hX
      | L01 => simpa [validCanonL] using hX

private theorem validCanonL_push0nL (n : ℕ) {L : List (TokL × ℕ)} (h : validCanonL L = true) :
    validCanonL (push0nL n L) = true := by
  match n with
  | 0 => exact h
  | 1 => exact validCanonL_push0_1L h
  | m + 2 =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              obtain ⟨d₂, rest₂, rfl, h2⟩ := validCanonL_of_L0_cons h
              simpa [push0nL, validCanonL] using h2
          | L1 => simpa [push0nL, validCanonL] using h
          | L01 =>
              cases d with
              | zero =>
                  have hv := validCanonL_push1nL 1 (validCanonL_tail h)
                  obtain ⟨d', rest', heq⟩ := push1nL_head_L1 0 rest
                  simp only [push0nL, heq]
                  simpa [validCanonL, heq] using hv
              | succ d' =>
                  have hrest : validCanonL ((.L01, d') :: rest) = true := by
                    cases rest with
                    | nil => rfl
                    | cons r₂ rest₂ =>
                        rcases r₂ with ⟨t₂, d₂⟩
                        cases t₂ <;> simp [validCanonL] at h ⊢ <;> exact h
                  simpa [push0nL, validCanonL] using hrest

private theorem encL_push0nL (n : ℕ) (L : List (TokL × ℕ)) :
    encCounterHalf specL (push0nL n L) =
      (([0] : List (Fin 2)) ^ n) +> encCounterHalf specL L := by
  match n with
  | 0 => rfl
  | 1 => simpa [push0nL, list_pow_one] using encL_push0_1L L
  | m + 2 =>
      cases L with
      | nil => simp [push0nL, encL_nil, zeros_append_default]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              simp only [push0nL, encL_L0]
              rw [show d + m + 2 + 2 = (m + 2) + (d + 2) by omega,
                list_pow_add ([0] : List (Fin 2)), append_assoc_lb]
          | L1 => simp [push0nL, encL_L0]
          | L01 =>
              cases d with
              | zero =>
                  simp only [push0nL, encL_L0, encL_push1nL, encL_L01, list_pow_one]
                  rw [show m + 1 + 2 = (m + 2) + 1 by omega,
                    list_pow_add ([0] : List (Fin 2)), append_assoc_lb]
                  rfl
              | succ d' =>
                  simp only [push0nL, encL_L0, encL_L1, encL_L01]
                  rw [show m + 1 + 2 = (m + 2) + 1 by omega,
                    list_pow_add ([0] : List (Fin 2)), append_assoc_lb]
                  conv_rhs => rw [show d' + 1 + 1 = 1 + (d' + 1) by omega,
                    list_pow_add ([0, 1] : List (Fin 2)), append_assoc_lb]
                  rfl

private theorem bitLen_push0nL (n : ℕ) (L : List (TokL × ℕ)) :
    stackRecordBitLen specL (push0nL n L) =
      if L = [] then 0 else n + stackRecordBitLen specL L := by
  match n with
  | 0 =>
      cases L with
      | nil => rfl
      | cons _ _ => simp [push0nL]
  | 1 => exact bitLen_push0_1L L
  | m + 2 =>
      cases L with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 => simp [push0nL, bitLen_cons, recLenL_L0]; try omega
          | L1 => simp [push0nL, bitLen_cons, recLenL_L0]
          | L01 =>
              cases d with
              | zero => simp [push0nL, bitLen_cons, recLenL_L0, recLenL_L01, bitLen_push1nL]; try omega
              | succ d' => simp [push0nL, bitLen_cons, recLenL_L0, recLenL_L1, recLenL_L01]; try omega

private theorem push0nL_succ_not_L1 (n : ℕ) (L : List (TokL × ℕ)) :
    ∀ d rest, push0nL (n + 1) L ≠ (.L1, d) :: rest := by
  cases n with
  | zero => exact push0_1L_not_L1 L
  | succ m =>
      cases L with
      | nil => intro d rest; simp [push0nL]
      | cons r rs =>
          rcases r with ⟨t, d₀⟩
          cases t with
          | L0 => intro d rest; simp [push0nL]
          | L1 => intro d rest; simp [push0nL]
          | L01 =>
              cases d₀ with
              | zero => intro d rest; simp [push0nL]
              | succ d' => intro d rest; simp [push0nL]

-- Symmetric combinator soundness on `R`
private theorem validCanonR_tail {r : TokR × ℕ} {Rs : List (TokR × ℕ)}
    (h : validCanonR (r :: Rs) = true) : validCanonR Rs = true := by
  rcases r with ⟨t, d⟩
  cases Rs with
  | nil => rfl
  | cons r₂ rest =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t <;> cases t₂ <;> simp [validCanonR] at h ⊢ <;> exact h

private theorem validCanonR_of_R0_cons {d : ℕ} {Rs : List (TokR × ℕ)}
    (h : validCanonR ((.R0, d) :: Rs) = true) :
    ∃ d₂ rest, Rs = (.R1, d₂) :: rest ∧ validCanonR ((.R1, d₂) :: rest) = true := by
  cases Rs with
  | nil => simp [validCanonR] at h
  | cons r₂ rest =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t₂ with
      | R1 => exact ⟨d₂, rest, rfl, by simpa [validCanonR] using h⟩
      | R0 => simp [validCanonR] at h
      | R01 => simp [validCanonR] at h

private theorem validCanonR_push01R (n : ℕ) {R : List (TokR × ℕ)} (h : validCanonR R = true) :
    validCanonR (push01R n R) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
      cases R with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simp [push01R, validCanonR] at h ⊢ <;> exact h
          | R0 => simpa [push01R, validCanonR] using h
          | R1 => simpa [push01R, validCanonR] using h

private theorem encR_push01R (n : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (push01R n R) =
      (([0, 1] : List (Fin 2)) ^ n) +> encCounterHalf specR R := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases R with
      | nil => simp [push01R, encR_R01, encR_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 =>
              simp only [push01R, encR_R01]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add ([0, 1] : List (Fin 2)), append_assoc_lb]
          | R0 => simp [push01R, encR_R01]
          | R1 => simp [push01R, encR_R01]

private theorem bitLen_push01R (n : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (push01R n R) = 2 * n + stackRecordBitLen specR R := by
  cases n with
  | zero => simp [push01R]
  | succ n' =>
      cases R with
      | nil => simp [push01R, bitLen_cons, bitLen_nil, recLenR_R01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with | R01 => simp [push01R, bitLen_cons, recLenR_R01]; omega | R0 => simp [push01R, bitLen_cons, recLenR_R01] | R1 => simp [push01R, bitLen_cons, recLenR_R01]

private theorem validCanonR_push1nR (n : ℕ) {R : List (TokR × ℕ)} (h : validCanonR R = true) :
    validCanonR (push1nR n R) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
      cases R with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simp [push1nR, validCanonR] at h ⊢ <;> exact h
          | R0 => simpa [push1nR, validCanonR] using h
          | R01 => simpa [push1nR, validCanonR] using h

private theorem encR_push1nR (n : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (push1nR n R) =
      (([1] : List (Fin 2)) ^ n) +> encCounterHalf specR R := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases R with
      | nil => simp [push1nR, encR_R1, encR_nil]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              simp only [push1nR, encR_R1]
              rw [show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega,
                list_pow_add ([1] : List (Fin 2)), append_assoc_lb]
          | R0 => simp [push1nR, encR_R1]
          | R01 => simp [push1nR, encR_R1]

private theorem bitLen_push1nR (n : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (push1nR n R) = n + stackRecordBitLen specR R := by
  cases n with
  | zero => simp [push1nR]
  | succ n' =>
      cases R with
      | nil => simp [push1nR, bitLen_cons, bitLen_nil, recLenR_R1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with | R1 => simp [push1nR, bitLen_cons, recLenR_R1]; omega | R0 => simp [push1nR, bitLen_cons, recLenR_R1] | R01 => simp [push1nR, bitLen_cons, recLenR_R1]

private theorem push1nR_head_R1 (n : ℕ) (R : List (TokR × ℕ)) :
    ∃ d' rest', push1nR (n + 1) R = (.R1, d') :: rest' := by
  cases R with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => exact ⟨d + n + 1, rest, rfl⟩
      | R0 => exact ⟨n, (.R0, d) :: rest, rfl⟩
      | R01 => exact ⟨n, (.R01, d) :: rest, rfl⟩

private theorem validCanonR_push0_1R {R : List (TokR × ℕ)} (h : validCanonR R = true) :
    validCanonR (push0_1R R) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 =>
          obtain ⟨d₂, rest₂, rfl, h2⟩ := validCanonR_of_R0_cons h
          simpa [push0_1R, validCanonR] using h2
      | R1 =>
          cases d with
          | zero => exact validCanonR_push01R 1 (validCanonR_tail h)
          | succ d' =>
              have hrest : validCanonR ((.R1, d') :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons r₂ rest₂ =>
                    rcases r₂ with ⟨t₂, d₂⟩
                    cases t₂ <;> simp [validCanonR] at h ⊢ <;> exact h
              simpa [push0_1R, validCanonR] using hrest
      | R01 =>
          cases d with
          | zero =>
              have hv := validCanonR_push1nR 1 (validCanonR_tail h)
              obtain ⟨d', rest', heq⟩ := push1nR_head_R1 0 rest
              simp only [push0_1R, heq]
              simpa [validCanonR, heq] using hv
          | succ d' =>
              have hrest : validCanonR ((.R01, d') :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons r₂ rest₂ =>
                    rcases r₂ with ⟨t₂, d₂⟩
                    cases t₂ <;> simp [validCanonR] at h ⊢ <;> exact h
              simpa [push0_1R, validCanonR] using hrest

private theorem encR_push0_1R (R : List (TokR × ℕ)) :
    encCounterHalf specR (push0_1R R) = (0 : Fin 2) >> encCounterHalf specR R := by
  cases R with
  | nil => exact zero_cons_default_lb.symm
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 =>
          simp only [push0_1R, encR_R0]
          rw [show d + 1 + 2 = 1 + (d + 2) by omega, list_pow_add ([0] : List (Fin 2)), append_assoc_lb]
          rfl
      | R1 =>
          cases d with
          | zero =>
              simp only [push0_1R, encR_push01R, encR_R1, list_pow_one]
              rfl
          | succ d' =>
              simp only [push0_1R, encR_R01, encR_R1]
              conv_rhs => rw [show d' + 1 + 1 = 1 + (d' + 1) by omega,
                list_pow_add ([1] : List (Fin 2)), append_assoc_lb]
              rfl
      | R01 =>
          cases d with
          | zero =>
              simp only [push0_1R, encR_R0, encR_push1nR, encR_R01, list_pow_one]
              rfl
          | succ d' =>
              simp only [push0_1R, encR_R0, encR_R1, encR_R01]
              conv_rhs => rw [show d' + 1 + 1 = 1 + (d' + 1) by omega,
                list_pow_add ([0, 1] : List (Fin 2)), append_assoc_lb]
              rfl

private theorem bitLen_push0_1R (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (push0_1R R) =
      if R = [] then 0 else 1 + stackRecordBitLen specR R := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 => simp [push0_1R, bitLen_cons, recLenR_R0]; try omega
      | R1 =>
          cases d with
          | zero => simp [push0_1R, bitLen_push01R, bitLen_cons, recLenR_R1]; try omega
          | succ d' => simp [push0_1R, bitLen_cons, recLenR_R01, recLenR_R1]; try omega
      | R01 =>
          cases d with
          | zero => simp [push0_1R, bitLen_cons, recLenR_R0, recLenR_R01, bitLen_push1nR]; try omega
          | succ d' => simp [push0_1R, bitLen_cons, recLenR_R0, recLenR_R1, recLenR_R01]; try omega

private theorem validCanonR_push0nR (n : ℕ) {R : List (TokR × ℕ)} (h : validCanonR R = true) :
    validCanonR (push0nR n R) = true := by
  match n with
  | 0 => exact h
  | 1 => exact validCanonR_push0_1R h
  | m + 2 =>
      cases R with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              obtain ⟨d₂, rest₂, rfl, h2⟩ := validCanonR_of_R0_cons h
              simpa [push0nR, validCanonR] using h2
          | R1 => simpa [push0nR, validCanonR] using h
          | R01 =>
              cases d with
              | zero =>
                  have hv := validCanonR_push1nR 1 (validCanonR_tail h)
                  obtain ⟨d', rest', heq⟩ := push1nR_head_R1 0 rest
                  simp only [push0nR, heq]
                  simpa [validCanonR, heq] using hv
              | succ d' =>
                  have hrest : validCanonR ((.R01, d') :: rest) = true := by
                    cases rest with
                    | nil => rfl
                    | cons r₂ rest₂ =>
                        rcases r₂ with ⟨t₂, d₂⟩
                        cases t₂ <;> simp [validCanonR] at h ⊢ <;> exact h
                  simpa [push0nR, validCanonR] using hrest

private theorem encR_push0nR (n : ℕ) (R : List (TokR × ℕ)) :
    encCounterHalf specR (push0nR n R) =
      (([0] : List (Fin 2)) ^ n) +> encCounterHalf specR R := by
  match n with
  | 0 => rfl
  | 1 => simpa [push0nR, list_pow_one] using encR_push0_1R R
  | m + 2 =>
      cases R with
      | nil => simp [push0nR, encR_nil, zeros_append_default]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              simp only [push0nR, encR_R0]
              rw [show d + m + 2 + 2 = (m + 2) + (d + 2) by omega,
                list_pow_add ([0] : List (Fin 2)), append_assoc_lb]
          | R1 => simp [push0nR, encR_R0]
          | R01 =>
              cases d with
              | zero =>
                  simp only [push0nR, encR_R0, encR_push1nR, encR_R01, list_pow_one]
                  rw [show m + 1 + 2 = (m + 2) + 1 by omega,
                    list_pow_add ([0] : List (Fin 2)), append_assoc_lb]
                  rfl
              | succ d' =>
                  simp only [push0nR, encR_R0, encR_R1, encR_R01]
                  rw [show m + 1 + 2 = (m + 2) + 1 by omega,
                    list_pow_add ([0] : List (Fin 2)), append_assoc_lb]
                  conv_rhs => rw [show d' + 1 + 1 = 1 + (d' + 1) by omega,
                    list_pow_add ([0, 1] : List (Fin 2)), append_assoc_lb]
                  rfl

private theorem bitLen_push0nR (n : ℕ) (R : List (TokR × ℕ)) :
    stackRecordBitLen specR (push0nR n R) =
      if R = [] then 0 else n + stackRecordBitLen specR R := by
  match n with
  | 0 =>
      cases R with
      | nil => rfl
      | cons _ _ => simp [push0nR]
  | 1 => exact bitLen_push0_1R R
  | m + 2 =>
      cases R with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 => simp [push0nR, bitLen_cons, recLenR_R0]; try omega
          | R1 => simp [push0nR, bitLen_cons, recLenR_R0]
          | R01 =>
              cases d with
              | zero => simp [push0nR, bitLen_cons, recLenR_R0, recLenR_R01, bitLen_push1nR]; try omega
              | succ d' => simp [push0nR, bitLen_cons, recLenR_R0, recLenR_R1, recLenR_R01]; try omega

-- ============================================================================
-- Section 4: DFA Engine, `NoFactor [0, 0, 1, 0, 0, 1]`, Canonicality & Injectivity
-- ============================================================================

private def dfaRunBits : DfaState → List (Fin 2) → DfaState
  | st, [] => st
  | st, b :: bs => dfaRunBits (dfaStep st b) bs

private theorem dfaRunBits_append (st : DfaState) (u v : List (Fin 2)) :
    dfaRunBits st (u ++ v) = dfaRunBits (dfaRunBits st u) v := by
  induction u generalizing st with
  | nil => rfl
  | cons a us ih => exact ih (dfaStep st a)

private theorem dfaStep_s0 (b : Fin 2) : dfaStep .s0 b = .s0 := by
  rcases b with ⟨bv, hb⟩
  match bv, hb with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem dfaRunBits_s0 (u : List (Fin 2)) : dfaRunBits .s0 u = .s0 := by
  induction u with
  | nil => rfl
  | cons a us ih =>
      show dfaRunBits (dfaStep .s0 a) us = .s0
      rw [dfaStep_s0]; exact ih

private theorem dfaIsAcc_step0 (st : DfaState) : dfaIsAcc (dfaStep st 0) = dfaIsAcc st := by
  cases st <;> rfl

private theorem dfaIsAcc_of_lb_eq :
    ∀ (st : DfaState) (u v : List (Fin 2)),
      u +> (default : ListBlank (Fin 2)) = v +> (default : ListBlank (Fin 2)) →
      dfaIsAcc (dfaRunBits st u) = dfaIsAcc (dfaRunBits st v)
  | st, [], [], _ => rfl
  | st, [], b :: vs, h => by
      have h0 : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = b >> (vs +> default) := by
        simpa [zero_cons_default_lb] using h
      obtain ⟨hb, htail⟩ := cons_inj_lb h0
      subst hb
      have ih := dfaIsAcc_of_lb_eq (dfaStep st 0) [] vs htail
      simpa [dfaRunBits, dfaIsAcc_step0] using ih
  | st, a :: us, [], h => by
      have h0 : a >> (us +> default) = (0 : Fin 2) >> (default : ListBlank (Fin 2)) := by
        simpa [zero_cons_default_lb] using h
      obtain ⟨ha, htail⟩ := cons_inj_lb h0
      subst ha
      have ih := dfaIsAcc_of_lb_eq (dfaStep st 0) us [] htail
      simpa [dfaRunBits, dfaIsAcc_step0] using ih
  | st, a :: us, b :: vs, h => by
      obtain ⟨hab, htail⟩ := cons_inj_lb h
      subst hab
      exact dfaIsAcc_of_lb_eq (dfaStep st a) us vs htail

private def encBitsL : List (TokL × ℕ) → List (Fin 2)
  | [] => []
  | r :: rs => evalCounterRecord specL r ++ encBitsL rs

private theorem encCounterHalf_eq_bitsL (L : List (TokL × ℕ)) :
    encCounterHalf specL L = encBitsL L +> (default : ListBlank (Fin 2)) := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
      simp only [encCounterHalf, encBitsL, append_assoc_lb, ih]

private theorem dfaRunBits_zeros (st : DfaState) (d : ℕ) :
    dfaRunBits st (([0] : List (Fin 2)) ^ (d + 2)) =
      match st with
      | .s0 => .s0
      | .s1 => if d % 2 == 0 then .s3 else .s2
      | .s2 => if d % 2 == 0 then .s2 else .s3
      | .s3 => if d % 2 == 0 then .s3 else .s2
      | .s4 => .s4 | .s5 => .s4 | .s6 => .s4 | .s7 => .s4 := by
  induction d generalizing st with
  | zero => cases st <;> decide
  | succ d ih =>
      rw [show d + 1 + 2 = 1 + (d + 2) by omega, list_pow_add ([0] : List (Fin 2)),
        dfaRunBits_append]
      have h1 : dfaRunBits st (([0] : List (Fin 2)) ^ 1) = dfaStep st 0 := rfl
      rw [h1, ih]
      cases st <;> simp [dfaStep]
      all_goals (by_cases hm : d % 2 = 0 <;> simp [hm, Nat.succ_mod_two_eq_zero_iff])

private theorem dfaRunBits_ones (st : DfaState) (d : ℕ) :
    dfaRunBits st (([1] : List (Fin 2)) ^ (d + 1)) =
      match st with
      | .s0 => .s0
      | .s3 => .s0
      | .s1 => match d with | 0 => .s6 | _ + 1 => .s7
      | .s5 => match d with | 0 => .s6 | _ + 1 => .s7
      | .s2 => match d with | 0 => .s1 | 1 => .s6 | _ + 2 => .s7
      | .s4 => match d with | 0 => .s1 | 1 => .s6 | _ + 2 => .s7
      | .s6 => .s7
      | .s7 => .s7 := by
  induction d generalizing st with
  | zero => cases st <;> decide
  | succ d ih =>
      rw [show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_add ([1] : List (Fin 2)),
        dfaRunBits_append]
      have h1 : dfaRunBits st (([1] : List (Fin 2)) ^ 1) = dfaStep st 1 := rfl
      rw [h1, ih]
      cases st <;> cases d <;> rfl

private theorem dfaRunBits_01s (st : DfaState) (d : ℕ) :
    dfaRunBits st (([0, 1] : List (Fin 2)) ^ (d + 1)) =
      match st with
      | .s0 => .s0
      | .s2 => .s0
      | .s1 => .s1 | .s3 => .s1 | .s4 => .s1 | .s5 => .s1 | .s6 => .s1
      | .s7 => match d with | 0 => .s6 | _ + 1 => .s1 := by
  induction d generalizing st with
  | zero => cases st <;> decide
  | succ d ih =>
      rw [show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_add ([0, 1] : List (Fin 2)),
        dfaRunBits_append]
      have h1 : dfaRunBits st (([0, 1] : List (Fin 2)) ^ 1) = dfaStep (dfaStep st 0) 1 := rfl
      rw [h1, ih]
      cases st <;> cases d <;> rfl

private theorem dfaStepRec_eq_bits (st : DfaState) (r : TokL × ℕ) :
    dfaStepRec st r = dfaRunBits st (evalCounterRecord specL r) := by
  rcases r with ⟨t, d⟩
  cases t with
  | L0 => rw [evalRecL_L0, dfaRunBits_zeros]; rfl
  | L1 => rw [evalRecL_L1, dfaRunBits_ones]; rfl
  | L01 => rw [evalRecL_L01, dfaRunBits_01s]; rfl

private theorem dfaRunL_eq_bits (st : DfaState) (L : List (TokL × ℕ)) :
    dfaRunL st L = dfaRunBits st (encBitsL L) := by
  induction L generalizing st with
  | nil => rfl
  | cons r rs ih =>
      simp only [dfaRunL, encBitsL, dfaRunBits_append, dfaStepRec_eq_bits]
      exact ih (dfaRunBits st (evalCounterRecord specL r))

private def dfaLe : DfaState → DfaState → Bool
  | .s0, _ => true
  | .s1, .s1 | .s1, .s5 | .s1, .s6 | .s1, .s7 => true
  | .s2, .s2 | .s2, .s4 | .s2, .s5 | .s2, .s6 | .s2, .s7 => true
  | .s3, .s3 | .s3, .s4 | .s3, .s5 | .s3, .s6 | .s3, .s7 => true
  | .s4, .s4 | .s4, .s5 | .s4, .s6 | .s4, .s7 => true
  | .s5, .s5 | .s5, .s6 | .s5, .s7 => true
  | .s6, .s6 | .s6, .s7 => true
  | .s7, .s7 => true
  | _, _ => false

private theorem dfaLe_step {a b : DfaState} (h : dfaLe a b = true) (x : Fin 2) :
    dfaLe (dfaStep a x) (dfaStep b x) = true := by
  rcases x with ⟨xv, hx⟩
  match xv, hx with
  | 0, _ => cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  | 1, _ => cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem dfaLe_acc {a b : DfaState} (h : dfaLe a b = true) (ha : dfaIsAcc a = true) :
    dfaIsAcc b = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide) | exact absurd ha (by decide)

private theorem dfaLe_runBits {a b : DfaState} (h : dfaLe a b = true) (u : List (Fin 2)) :
    dfaLe (dfaRunBits a u) (dfaRunBits b u) = true := by
  induction u generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (dfaLe_step h x)

private theorem dfaIsAcc_mono_lb {a b : DfaState} {L L' : List (TokL × ℕ)} (w : List (Fin 2))
    (hacc : dfaIsAcc (dfaRunL a L) = true)
    (hlb : encCounterHalf specL L' = w +> encCounterHalf specL L)
    (hle : dfaLe a (dfaRunBits b w) = true) :
    dfaIsAcc (dfaRunL b L') = true := by
  rw [dfaRunL_eq_bits] at hacc ⊢
  have heq : encBitsL L' +> (default : ListBlank (Fin 2)) = (w ++ encBitsL L) +> default := by
    rw [append_assoc_lb, ← encCounterHalf_eq_bitsL, ← encCounterHalf_eq_bitsL]
    exact hlb
  rw [dfaIsAcc_of_lb_eq b (encBitsL L') (w ++ encBitsL L) heq, dfaRunBits_append]
  exact dfaLe_acc (dfaLe_runBits hle (encBitsL L)) hacc

private theorem dfaIsAcc_mono_pop {a b : DfaState} {L L' : List (TokL × ℕ)} (w₁ w₂ : List (Fin 2))
    (hacc : dfaIsAcc (dfaRunL a L) = true)
    (hlb : encCounterHalf specL L = w₁ +> encCounterHalf specL L')
    (hle : dfaLe (dfaRunBits a w₁) (dfaRunBits b w₂) = true)
    {L'' : List (TokL × ℕ)}
    (hlb' : encCounterHalf specL L'' = w₂ +> encCounterHalf specL L') :
    dfaIsAcc (dfaRunL b L'') = true := by
  rw [dfaRunL_eq_bits] at hacc ⊢
  have h1 : encBitsL L +> (default : ListBlank (Fin 2)) = (w₁ ++ encBitsL L') +> default := by
    rw [append_assoc_lb, ← encCounterHalf_eq_bitsL, ← encCounterHalf_eq_bitsL]; exact hlb
  have h2 : encBitsL L'' +> (default : ListBlank (Fin 2)) = (w₂ ++ encBitsL L') +> default := by
    rw [append_assoc_lb, ← encCounterHalf_eq_bitsL, ← encCounterHalf_eq_bitsL]; exact hlb'
  rw [dfaIsAcc_of_lb_eq a (encBitsL L) (w₁ ++ encBitsL L') h1, dfaRunBits_append] at hacc
  rw [dfaIsAcc_of_lb_eq b (encBitsL L'') (w₂ ++ encBitsL L') h2, dfaRunBits_append]
  exact dfaLe_acc (dfaLe_runBits hle (encBitsL L')) hacc

private theorem dfa_forbids_001001 (st : DfaState) :
    dfaRunBits st [0, 0, 1, 0, 0, 1] = .s0 := by
  cases st <;> rfl

-- `lbTake` for `IsTrulyNowhereDenseFamily` (`NoFactor [0, 0, 1, 0, 0, 1]`)
private def lbTake : ℕ → ListBlank (Fin 2) → List (Fin 2)
  | 0, _ => []
  | n + 1, t => t.head :: lbTake n t.tail

private theorem lb_eq_take_append (n : ℕ) (u : List (Fin 2)) :
    ∃ tail : List (Fin 2),
      u +> (default : ListBlank (Fin 2)) =
        (lbTake n (u +> default) ++ tail) +> (default : ListBlank (Fin 2)) := by
  induction n generalizing u with
  | zero => exact ⟨u, rfl⟩
  | succ n ih =>
      cases u with
      | nil =>
          obtain ⟨tail, ht⟩ := ih []
          refine ⟨tail, ?_⟩
          simp only [lbTake, ListBlank.append, List.cons_append] at ht ⊢
          have hhd : (default : ListBlank (Fin 2)).head = 0 := default_head
          have htl : (default : ListBlank (Fin 2)).tail = default := default_tail
          rw [hhd, htl]
          change default = (0 : Fin 2) >> ((lbTake n default ++ tail) +> default)
          rw [← ht, zero_cons_default_lb]
      | cons a us =>
          obtain ⟨tail, ht⟩ := ih us
          refine ⟨tail, ?_⟩
          change a >> (us +> default) =
            ((a >> (us +> default)).head :: lbTake n (a >> (us +> default)).tail ++ tail) +> default
          simp only [ListBlank.head_cons, ListBlank.tail_cons, List.cons_append]
          exact congrArg (a >> ·) ht

private theorem lbTake_add_eq (n : ℕ) (t : ListBlank (Fin 2)) (ext : List (Fin 2))
    (h : ∀ j (hj : j < ext.length), t.nth (n + j) = ext[j]) :
    lbTake (n + ext.length) t = lbTake n t ++ ext := by
  induction n generalizing t with
  | zero =>
      simp only [Nat.zero_add, lbTake, List.nil_append]
      induction ext generalizing t with
      | nil => rfl
      | cons e es ihe =>
          simp only [List.length_cons, lbTake]
          have h0 : t.head = e := by
            have := h 0 (by simp)
            simpa [ListBlank.nth_zero] using this
          rw [h0]
          congr 1
          apply ihe t.tail
          intro j hj
          have := h (j + 1) (by simp; omega)
          simpa [ListBlank.nth_succ] using this
  | succ n ih =>
      rw [Nat.succ_add]
      simp only [lbTake, List.cons_append]
      congr 1
      apply ih t.tail
      intro j hj
      have := h j hj
      rw [show n + 1 + j = (n + j) + 1 by omega] at this
      simpa [ListBlank.nth_succ] using this

private theorem left_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GLCState ListCounterMode TokL TokR => sys.validState s = true)
      (fun s => encCounterHalf sys.specL s.L) := by
  intro s _ n
  refine ⟨[0, 0, 1, 0, 0, 1], by decide, ?_⟩
  intro s' hv' ⟨_, hmatch⟩
  have hacc : dfaIsAcc (dfaRunL (modeDfaInit s'.mode) s'.L) = true := by
    simp only [sys, validState, Bool.and_eq_true] at hv'
    exact hv'.2
  rw [dfaRunL_eq_bits] at hacc
  set t := encCounterHalf specL s'.L
  have ht_bits : t = encBitsL s'.L +> (default : ListBlank (Fin 2)) := encCounterHalf_eq_bitsL s'.L
  obtain ⟨tail, htail⟩ := lb_eq_take_append (n + 6) (encBitsL s'.L)
  have htake : lbTake (n + 6) t = lbTake n t ++ [0, 0, 1, 0, 0, 1] := by
    exact lbTake_add_eq n t [0, 0, 1, 0, 0, 1] hmatch
  have hlb : encBitsL s'.L +> (default : ListBlank (Fin 2)) =
      (lbTake n t ++ [0, 0, 1, 0, 0, 1] ++ tail) +> default := by
    rw [htail, ← ht_bits, htake, List.append_assoc]
  have hbad := dfaIsAcc_of_lb_eq (modeDfaInit s'.mode) (encBitsL s'.L)
    (lbTake n t ++ [0, 0, 1, 0, 0, 1] ++ tail) hlb
  rw [dfaRunBits_append, dfaRunBits_append, dfa_forbids_001001, dfaRunBits_s0] at hbad
  have hf : dfaIsAcc .s0 = false := rfl
  rw [hf] at hbad
  rw [hbad] at hacc
  cases hacc

-- Canonical `MergedCounterSide` and `AnchoredCounterSide` for `L` and `R`
private theorem mergedL_of_validCanonL :
    ∀ {L : List (TokL × ℕ)}, validCanonL L = true → MergedCounterSide specL L
  | [], _ => trivial
  | [(_t, _d)], _ => by simp [MergedCounterSide, specL]
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      have htail := mergedL_of_validCanonL (validCanonL_tail h)
      refine ⟨by simp [specL], by simp [specL], ?_, ?_, htail⟩
      · cases t₁ <;> cases t₂ <;> simp [validCanonL] at h <;> simp [specL]
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [validCanonL] at h <;> simp [specL]

private theorem mergedR_of_validCanonR :
    ∀ {R : List (TokR × ℕ)}, validCanonR R = true → MergedCounterSide specR R
  | [], _ => trivial
  | [(_t, _d)], _ => by simp [MergedCounterSide, specR]
  | (t₁, d₁) :: (t₂, d₂) :: rest, h => by
      have htail := mergedR_of_validCanonR (validCanonR_tail h)
      refine ⟨by simp [specR], by simp [specR], ?_, ?_, htail⟩
      · cases t₁ <;> cases t₂ <;> simp [validCanonR] at h <;> simp [specR]
      · cases rest with
        | nil => trivial
        | cons r₃ _ =>
            rcases r₃ with ⟨t₃, _⟩
            cases t₁ <;> cases t₂ <;> cases t₃ <;> simp [validCanonR] at h <;> simp [specR]

private theorem anchoredL_of_validCanonL :
    ∀ {L : List (TokL × ℕ)}, validCanonL L = true → AnchoredCounterSide specL L
  | [], _ => trivial
  | [(t, d)], h => by
      cases t with
      | L01 => exact ⟨1, by rw [evalRecL_L01, list_pow_succ_left]; simp, by decide⟩
      | L1 => exact ⟨1, by rw [evalRecL_L1, list_pow_succ_left]; simp, by decide⟩
      | L0 => simp [validCanonL] at h
  | _ :: r₂ :: rest, h => by
      change AnchoredCounterSide specL (r₂ :: rest)
      exact anchoredL_of_validCanonL (validCanonL_tail h)

private theorem anchoredR_of_validCanonR :
    ∀ {R : List (TokR × ℕ)}, validCanonR R = true → AnchoredCounterSide specR R
  | [], _ => trivial
  | [(t, d)], h => by
      cases t with
      | R01 => exact ⟨1, by rw [evalRecR_R01, list_pow_succ_left]; simp, by decide⟩
      | R1 => exact ⟨1, by rw [evalRecR_R1, list_pow_succ_left]; simp, by decide⟩
      | R0 => simp [validCanonR] at h
  | _ :: r₂ :: rest, h => by
      change AnchoredCounterSide specR (r₂ :: rest)
      exact anchoredR_of_validCanonR (validCanonR_tail h)

-- Global injectivity of `encCounterHalf specL`, `encCounterHalf specR`, and `evalListCounterCfg`
private theorem encL_ne_default {r : TokL × ℕ} {Ls : List (TokL × ℕ)}
    (h : validCanonL (r :: Ls) = true) :
    encCounterHalf specL (r :: Ls) ≠ default := by
  induction Ls generalizing r with
  | nil =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 => simp [validCanonL] at h
      | L1 =>
          intro heq
          have hh := congrArg ListBlank.head heq
          rw [encL_L1, list_pow_succ_left, append_assoc_lb] at hh
          simp [ListBlank.append, ListBlank.head_cons, default_head] at hh
      | L01 =>
          intro heq
          have hh := congrArg (fun x => x.tail.head) heq
          rw [encL_L01, list_pow_succ_left, append_assoc_lb] at hh
          simp [ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at hh
  | cons r₂ rest ih =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          intro heq
          have hh := congrArg ListBlank.head heq
          rw [encL_L1, list_pow_succ_left, append_assoc_lb] at hh
          simp [ListBlank.append, ListBlank.head_cons, default_head] at hh
      | L01 =>
          intro heq
          have hh := congrArg (fun x => x.tail.head) heq
          rw [encL_L01, list_pow_succ_left, append_assoc_lb] at hh
          simp [ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons, default_tail, default_head] at hh
      | L0 =>
          obtain ⟨d1, Ls2, hEq, h1⟩ := validCanonL_of_L0_cons h
          injection hEq with hr1 hr2
          subst hr1; subst hr2
          intro heq
          rw [encL_L0] at heq
          have hpop : ∀ k : ℕ,
              (([0] : List (Fin 2)) ^ k) +> encCounterHalf specL ((.L1, d1) :: rest) = default →
              encCounterHalf specL ((.L1, d1) :: rest) = default := by
            intro k hk
            induction k with
            | zero => exact hk
            | succ k ihk =>
                rw [list_pow_succ_left, append_assoc_lb] at hk
                have ht := congrArg ListBlank.tail hk
                simp only [ListBlank.append, ListBlank.tail_cons, default_tail] at ht
                exact ihk ht
          exact ih h1 (hpop (d + 2) heq)

private theorem encL_head_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L1, d) :: Ls)).head = 1 := by
  rw [encL_L1, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons]

private theorem encL_head_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L01, d) :: Ls)).head = 0 ∧
    (encCounterHalf specL ((.L01, d) :: Ls)).tail.head = 1 := by
  rw [encL_L01, list_pow_succ_left, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons]

private theorem encL_head_L0 (d : ℕ) (Ls : List (TokL × ℕ)) :
    (encCounterHalf specL ((.L0, d) :: Ls)).head = 0 ∧
    (encCounterHalf specL ((.L0, d) :: Ls)).tail.head = 0 := by
  rw [encL_L0, show d + 2 = 2 + d by omega, list_pow_add, append_assoc_lb]
  simp [ListBlank.append, ListBlank.head_cons, ListBlank.tail_cons, list_pow_succ_left, list_pow_zero]

private theorem encL_not_L1_head {L : List (TokL × ℕ)}
    (hne : ∀ d rest, L ≠ (.L1, d) :: rest) : (encCounterHalf specL L).head = 0 := by
  cases L with
  | nil => rfl
  | cons r Ls =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hne d Ls)
      | L01 => exact (encL_head_L01 d Ls).1
      | L0 => exact (encL_head_L0 d Ls).1

private theorem encL_not_L01_bits {L : List (TokL × ℕ)}
    (hne : ∀ d rest, L ≠ (.L01, d) :: rest) :
    ¬((encCounterHalf specL L).head = 0 ∧ (encCounterHalf specL L).tail.head = 1) := by
  cases L with
  | nil => simp [encL_nil, default_head, default_tail]
  | cons r Ls =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 => exact absurd rfl (hne d Ls)
      | L1 =>
          have hh := encL_head_L1 d Ls
          intro ⟨h0, _⟩; rw [hh] at h0; cases h0
      | L0 =>
          have ⟨_, h0⟩ := encL_head_L0 d Ls
          intro ⟨_, h1⟩; rw [h0] at h1; cases h1

private theorem pow_zero_eq_of_head_one : ∀ (d₁ d₂ : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    t₁.head = 1 → t₂.head = 1 →
    (([0] : List (Fin 2)) ^ d₁) +> t₁ = (([0] : List (Fin 2)) ^ d₂) +> t₂ →
    d₁ = d₂ ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, d₂ + 1, t₁, t₂, h1, _, heq => by
      have hh := congrArg ListBlank.head heq
      rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at hh
      simp only [ListBlank.append, ListBlank.head_cons, h1] at hh
      cases hh
  | d₁ + 1, 0, t₁, t₂, _, h2, heq => by
      have hh := congrArg ListBlank.head heq
      rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at hh
      simp only [ListBlank.append, ListBlank.head_cons, h2] at hh
      cases hh
  | d₁ + 1, d₂ + 1, t₁, t₂, h1, h2, heq => by
      rw [list_pow_succ_left, list_pow_succ_left, append_assoc_lb, append_assoc_lb] at heq
      have ht := (cons_inj_lb heq).2
      obtain ⟨hd, hts⟩ := pow_zero_eq_of_head_one d₁ d₂ h1 h2 ht
      exact ⟨congrArg Nat.succ hd, hts⟩

private theorem pow_one_eq_of_head_zero : ∀ (d₁ d₂ : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    t₁.head = 0 → t₂.head = 0 →
    (([1] : List (Fin 2)) ^ d₁) +> t₁ = (([1] : List (Fin 2)) ^ d₂) +> t₂ →
    d₁ = d₂ ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, d₂ + 1, t₁, t₂, h1, _, heq => by
      have hh := congrArg ListBlank.head heq
      rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at hh
      simp only [ListBlank.append, ListBlank.head_cons, h1] at hh
      cases hh
  | d₁ + 1, 0, t₁, t₂, _, h2, heq => by
      have hh := congrArg ListBlank.head heq
      rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at hh
      simp only [ListBlank.append, ListBlank.head_cons, h2] at hh
      cases hh
  | d₁ + 1, d₂ + 1, t₁, t₂, h1, h2, heq => by
      rw [list_pow_succ_left, list_pow_succ_left, append_assoc_lb, append_assoc_lb] at heq
      have ht := (cons_inj_lb heq).2
      obtain ⟨hd, hts⟩ := pow_one_eq_of_head_zero d₁ d₂ h1 h2 ht
      exact ⟨congrArg Nat.succ hd, hts⟩

private theorem pow_01_eq_of_not_01 : ∀ (d₁ d₂ : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    ¬(t₁.head = 0 ∧ t₁.tail.head = 1) → ¬(t₂.head = 0 ∧ t₂.tail.head = 1) →
    (([0, 1] : List (Fin 2)) ^ d₁) +> t₁ = (([0, 1] : List (Fin 2)) ^ d₂) +> t₂ →
    d₁ = d₂ ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, d₂ + 1, t₁, t₂, hn1, _, heq => by
      have h0 : t₁.head = 0 := by
        have := congrArg ListBlank.head heq
        rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at this
        simpa [ListBlank.append, ListBlank.head_cons] using this
      have h1 : t₁.tail.head = 1 := by
        have := congrArg (fun x => x.tail.head) heq
        rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at this
        simpa [ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons] using this
      exact absurd ⟨h0, h1⟩ hn1
  | d₁ + 1, 0, t₁, t₂, _, hn2, heq => by
      have h0 : t₂.head = 0 := by
        have := congrArg ListBlank.head heq
        rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at this
        simpa [ListBlank.append, ListBlank.head_cons] using this.symm
      have h1 : t₂.tail.head = 1 := by
        have := congrArg (fun x => x.tail.head) heq
        rw [list_pow_zero, list_pow_succ_left, append_assoc_lb] at this
        simpa [ListBlank.append, ListBlank.tail_cons, ListBlank.head_cons] using this.symm
      exact absurd ⟨h0, h1⟩ hn2
  | d₁ + 1, d₂ + 1, t₁, t₂, hn1, hn2, heq => by
      rw [list_pow_succ_left, list_pow_succ_left, append_assoc_lb, append_assoc_lb] at heq
      have ht1 := (cons_inj_lb heq).2
      have ht2 := (cons_inj_lb ht1).2
      obtain ⟨hd, hts⟩ := pow_01_eq_of_not_01 d₁ d₂ hn1 hn2 ht2
      exact ⟨congrArg Nat.succ hd, hts⟩

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validCanonL L₁ = true → validCanonL L₂ = true →
    encCounterHalf specL L₁ = encCounterHalf specL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], r :: Ls, _, hv₂, heq => absurd heq.symm (encL_ne_default hv₂)
  | r :: Ls, [], hv₁, _, heq => absurd heq (encL_ne_default hv₁)
  | (t₁, d₁) :: Ls₁, (t₂, d₂) :: Ls₂, hv₁, hv₂, heq => by
      cases t₁ with
      | L1 =>
          cases t₂ with
          | L1 =>
              have hne1 : ∀ d r, Ls₁ ≠ (.L1, d) :: r := by
                intro d r h; subst h; simp [validCanonL] at hv₁
              have hne2 : ∀ d r, Ls₂ ≠ (.L1, d) :: r := by
                intro d r h; subst h; simp [validCanonL] at hv₂
              rw [encL_L1, encL_L1] at heq
              obtain ⟨hd, htail⟩ := pow_one_eq_of_head_zero (d₁ + 1) (d₂ + 1)
                (encL_not_L1_head hne1) (encL_not_L1_head hne2) heq
              have hd' : d₁ = d₂ := by omega
              subst hd'
              rw [encL_inj (validCanonL_tail hv₁) (validCanonL_tail hv₂) htail]
          | L01 =>
              have h1 := encL_head_L1 d₁ Ls₁
              have h2 := (encL_head_L01 d₂ Ls₂).1
              have hh := congrArg ListBlank.head heq
              rw [h1, h2] at hh; cases hh
          | L0 =>
              have h1 := encL_head_L1 d₁ Ls₁
              have h2 := (encL_head_L0 d₂ Ls₂).1
              have hh := congrArg ListBlank.head heq
              rw [h1, h2] at hh; cases hh
      | L01 =>
          cases t₂ with
          | L1 =>
              have h1 := (encL_head_L01 d₁ Ls₁).1
              have h2 := encL_head_L1 d₂ Ls₂
              have hh := congrArg ListBlank.head heq
              rw [h1, h2] at hh; cases hh
          | L0 =>
              have h1 := (encL_head_L01 d₁ Ls₁).2
              have h2 := (encL_head_L0 d₂ Ls₂).2
              have hh := congrArg (fun x => x.tail.head) heq
              rw [h1, h2] at hh; cases hh
          | L01 =>
              have hne1 : ∀ d r, Ls₁ ≠ (.L01, d) :: r := by
                intro d r h; subst h; simp [validCanonL] at hv₁
              have hne2 : ∀ d r, Ls₂ ≠ (.L01, d) :: r := by
                intro d r h; subst h; simp [validCanonL] at hv₂
              rw [encL_L01, encL_L01] at heq
              obtain ⟨hd, htail⟩ := pow_01_eq_of_not_01 (d₁ + 1) (d₂ + 1)
                (encL_not_L01_bits hne1) (encL_not_L01_bits hne2) heq
              have hd' : d₁ = d₂ := by omega
              subst hd'
              rw [encL_inj (validCanonL_tail hv₁) (validCanonL_tail hv₂) htail]
      | L0 =>
          cases t₂ with
          | L1 =>
              have h1 := (encL_head_L0 d₁ Ls₁).1
              have h2 := encL_head_L1 d₂ Ls₂
              have hh := congrArg ListBlank.head heq
              rw [h1, h2] at hh; cases hh
          | L01 =>
              have h1 := (encL_head_L0 d₁ Ls₁).2
              have h2 := (encL_head_L01 d₂ Ls₂).2
              have hh := congrArg (fun x => x.tail.head) heq
              rw [h1, h2] at hh; cases hh
          | L0 =>
              obtain ⟨d1', r1, hL1, _⟩ := validCanonL_of_L0_cons hv₁
              obtain ⟨d2', r2, hL2, _⟩ := validCanonL_of_L0_cons hv₂
              subst hL1; subst hL2
              rw [encL_L0, encL_L0] at heq
              obtain ⟨hd, htail⟩ := pow_zero_eq_of_head_one (d₁ + 2) (d₂ + 2)
                (encL_head_L1 d1' r1) (encL_head_L1 d2' r2) heq
              have hd' : d₁ = d₂ := by omega
              subst hd'
              have := encL_inj (validCanonL_tail hv₁) (validCanonL_tail hv₂) htail
              rw [this]

private def tokRToL : TokR → TokL
  | .R01 => .L01
  | .R0 => .L0
  | .R1 => .L1

private theorem tokRToL_inj : Function.Injective tokRToL := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private def mapRToL (R : List (TokR × ℕ)) : List (TokL × ℕ) :=
  R.map (fun r => (tokRToL r.1, r.2))

private theorem validCanonL_mapRToL : ∀ R, validCanonL (mapRToL R) = validCanonR R
  | [] => rfl
  | [(t, d)] => by cases t <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
      cases t₁ with
      | R01 =>
          cases t₂ with
          | R01 => rfl
          | R0 => exact validCanonL_mapRToL ((.R0, d₂) :: rest)
          | R1 => exact validCanonL_mapRToL ((.R1, d₂) :: rest)
      | R1 =>
          cases t₂ with
          | R1 => rfl
          | R0 => exact validCanonL_mapRToL ((.R0, d₂) :: rest)
          | R01 => exact validCanonL_mapRToL ((.R01, d₂) :: rest)
      | R0 =>
          cases t₂ with
          | R1 => exact validCanonL_mapRToL ((.R1, d₂) :: rest)
          | R0 => rfl
          | R01 => rfl

private theorem encL_mapRToL : ∀ R, encCounterHalf specL (mapRToL R) = encCounterHalf specR R
  | [] => rfl
  | (t, d) :: rest => by
      cases t with
      | R01 =>
          show encCounterHalf specL ((.L01, d) :: mapRToL rest) = encCounterHalf specR ((.R01, d) :: rest)
          rw [encL_L01, encR_R01, encL_mapRToL rest]
      | R0 =>
          show encCounterHalf specL ((.L0, d) :: mapRToL rest) = encCounterHalf specR ((.R0, d) :: rest)
          rw [encL_L0, encR_R0, encL_mapRToL rest]
      | R1 =>
          show encCounterHalf specL ((.L1, d) :: mapRToL rest) = encCounterHalf specR ((.R1, d) :: rest)
          rw [encL_L1, encR_R1, encL_mapRToL rest]

private theorem encR_inj {R₁ R₂ : List (TokR × ℕ)}
    (hv₁ : validCanonR R₁ = true) (hv₂ : validCanonR R₂ = true)
    (heq : encCounterHalf specR R₁ = encCounterHalf specR R₂) : R₁ = R₂ := by
  have h1 : validCanonL (mapRToL R₁) = true := by rw [validCanonL_mapRToL]; exact hv₁
  have h2 : validCanonL (mapRToL R₂) = true := by rw [validCanonL_mapRToL]; exact hv₂
  have heq' : encCounterHalf specL (mapRToL R₁) = encCounterHalf specL (mapRToL R₂) := by
    rw [encL_mapRToL, encL_mapRToL]; exact heq
  have hm := encL_inj h1 h2 heq'
  have hinj : Function.Injective (fun r : TokR × ℕ => (tokRToL r.1, r.2)) := by
    intro a b hab
    injection hab with h1 h2
    exact Prod.ext (tokRToL_inj h1) h2
  exact (List.map_injective_iff.mpr hinj) hm

theorem evalListCounterCfg_inj (s₁ s₂ : GLCState ListCounterMode TokL TokR)
    (hv₁ : sys.validState s₁ = true) (hv₂ : sys.validState s₂ = true)
    (heq : evalListCounterCfg s₁ = evalListCounterCfg s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  simp only [sys, validState, Bool.and_eq_true] at hv₁ hv₂
  have hq := congrArg Cfg.q heq
  have hm : m₁ = m₂ := by
    cases m₁ <;> cases m₂ <;> simp [evalListCounterCfg] at hq <;> rfl
  subst hm
  have hL : encCounterHalf specL L₁ = encCounterHalf specL L₂ := by
    cases m₁ with
    | mAL | mEL =>
        simp [evalListCounterCfg] at heq
        rw [← ListBlank.cons_head_tail (encCounterHalf specL L₁),
            ← ListBlank.cons_head_tail (encCounterHalf specL L₂), heq.1, heq.2.1]
    | mBR | mCR | mDR =>
        simp [evalListCounterCfg] at heq
        exact heq.2.1
  have hR : encCounterHalf specR R₁ = encCounterHalf specR R₂ := by
    cases m₁ with
    | mAL | mEL =>
        simp [evalListCounterCfg] at heq
        exact heq.2.2
    | mBR | mCR | mDR =>
        simp [evalListCounterCfg] at heq
        rw [← ListBlank.cons_head_tail (encCounterHalf specR R₁),
            ← ListBlank.cons_head_tail (encCounterHalf specR R₂), heq.1, heq.2.2]
  have hL_eq : L₁ = L₂ := encL_inj hv₁.1.1 hv₂.1.1 hL
  have hR_eq : R₁ = R₂ := encR_inj hv₁.1.2 hv₂.1.2 hR
  subst hL_eq; subst hR_eq; rfl

-- ============================================================================
-- Section 5: Raw TM Multi-Step Lemmas, Inductive Sweeps, & `GLCFinalStepDir`
-- ============================================================================

private theorem ms_zero (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c := rfl

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h₁ : multiStep target_tm c₁ m = some c₂)
    (h₂ : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  cases hm : (Option.bind · (step target_tm))^[m] (some c₁) with
  | none => rw [hm] at h₁; cases h₁
  | some cx => rw [hm] at h₁; injection h₁ with hcx; subst hcx; exact h₂

private theorem multiStep_succ_decomp {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (h : multiStep target_tm c (k + 1) = some c') :
    ∃ cp, multiStep target_tm c k = some cp ∧ step target_tm cp = some c' := by
  have hiter : multiStep target_tm c (k + 1) =
      Option.bind (multiStep target_tm c k) (step target_tm) := by
    simp only [multiStep, Function.iterate_succ_apply']
  rw [hiter] at h
  cases hk : multiStep target_tm c k with
  | none => rw [hk] at h; cases h
  | some cp => rw [hk] at h; exact ⟨cp, rfl, h⟩

/-- Every raw TM transition entering state `B = 1` moves `Dir.right` (`A(0)→1RB`, `C(1)→0RB`). -/
private theorem step_moveDir_to_B {cp c' : Cfg (Fin 2) (Fin 6)}
    (hs : step target_tm cp = some c') (hq : c'.q = some 1) :
    glcStepMoveDir target_tm cp = some Dir.right := by
  rcases cp with ⟨mq, T⟩
  cases mq with
  | none => simp [step] at hs
  | some q =>
      rcases q with ⟨qv, hqlt⟩
      have hb : T.head = 0 ∨ T.head = 1 := by
        rcases h : T.head with ⟨bv, hblt⟩
        match bv, hblt with
        | 0, _ => exact Or.inl rfl
        | 1, _ => exact Or.inr rfl
      rcases hb with hb | hb
      · match qv, hqlt with
        | 0, _ => simp [glcStepMoveDir, target_tm, hb]
        | 1, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
        | 2, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
        | 3, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
        | 4, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
        | 5, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
      · match qv, hqlt with
        | 0, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
        | 1, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
        | 2, _ => simp [glcStepMoveDir, target_tm, hb]
        | 3, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
        | 4, _ => simp [step, target_tm, hb] at hs; rw [← hs] at hq; simp at hq
        | 5, _ => simp [step, target_tm, hb] at hs

private theorem finalDir_to_B {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hms : multiStep target_tm c k = some c') (hq : c'.q = some 1) :
    GLCFinalStepDir target_tm c k Dir.right := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨cp, hcp, hs⟩ := multiStep_succ_decomp hms
  exact ⟨cp, by simpa using hcp, step_moveDir_to_B hs hq⟩


private theorem finalDir_of_E_last {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {k : ℕ}
    (hprev : multiStep target_tm c k = some (l {{4}}> r)) :
    GLCFinalStepDir target_tm c (k + 1) Dir.left := by
  refine ⟨l {{4}}> r, by simpa using hprev, ?_⟩
  rcases h : r.head with ⟨bv, hblt⟩
  match bv, hblt with
  | 0, _ => simp [glcStepMoveDir, target_tm]
  | 1, _ => simp [glcStepMoveDir, target_tm]

private theorem finalDir_of_EL_last {c : Cfg (Fin 2) (Fin 6)} {l r : ListBlank (Fin 2)} {k : ℕ}
    (hprev : multiStep target_tm c k = some (l <{{4}} r)) :
    GLCFinalStepDir target_tm c (k + 1) Dir.left := by
  refine ⟨l <{{4}} r, by simpa using hprev, ?_⟩
  rcases h : l.head with ⟨bv, hblt⟩
  match bv, hblt with
  | 0, _ => simp [glcStepMoveDir, target_tm]
  | 1, _ => simp [glcStepMoveDir, target_tm]

-- Single-step raw transitions
private theorem raw_mAL_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{0}} r) 1 = some (((1 : Fin 2) >> l) {{1}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mAL_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{0}} r) 1 = some (l <{{4}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mEL_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((0 : Fin 2) >> l) <{{4}} r) 1 = some (l <{{0}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mEL_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) <{{4}} r) 1 = some (l <{{0}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mBR_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{1}}> ((0 : Fin 2) >> r)) 1 = some (((1 : Fin 2) >> l) {{2}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mBR_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{1}}> ((1 : Fin 2) >> r)) 1 = some (((0 : Fin 2) >> l) {{5}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mCR_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{2}}> ((0 : Fin 2) >> r)) 1 = some (((0 : Fin 2) >> l) {{3}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mCR_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{2}}> ((1 : Fin 2) >> r)) 1 = some (((0 : Fin 2) >> l) {{1}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mDR_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{3}}> ((0 : Fin 2) >> r)) 1 = some (((1 : Fin 2) >> l) {{4}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mDR_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{3}}> ((1 : Fin 2) >> r)) 1 = some (((0 : Fin 2) >> l) {{2}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mER_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{4}}> ((0 : Fin 2) >> r)) 1 = some (l <{{0}} ((1 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mER_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{4}}> ((1 : Fin 2) >> r)) 1 = some (l <{{0}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mFR_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{5}}> ((0 : Fin 2) >> r)) 1 = some (((1 : Fin 2) >> l) {{0}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mFR_1_halt (l r : ListBlank (Fin 2)) :
    (step target_tm (l {{5}}> ((1 : Fin 2) >> r))).isNone = true := by
  simp [step, target_tm, ListBlank.head_cons]

private theorem raw_mAR_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((0 : Fin 2) >> r)) 1 = some (((1 : Fin 2) >> l) {{1}}> r) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_mAR_1 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{0}}> ((1 : Fin 2) >> r)) 1 = some (l <{{4}} ((0 : Fin 2) >> r)) := by
  simp [multiStep, step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Inductive multi-step sweeps (live `Nat.rec` theorems for Comparator Check 8i!)
private theorem sweep_mEL_01 (n : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep target_tm ((([0, 1] : List (Fin 2)) ^ n +> l) <{{4}} r) (2 * n) =
        some (l <{{4}} (([0, 1] : List (Fin 2)) ^ n +> r)) := by
  induction n with
  | zero => intro l r; exact ms_zero _
  | succ n ih =>
      intro l r
      have h1 : multiStep target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ n +> l))) <{{4}} r) 2 =
          some ((([0, 1] : List (Fin 2)) ^ n +> l) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> r))) :=
        ms_add (raw_mEL_0 _ _) (raw_mAL_1 _ _)
      have h2 := ih l ((0 : Fin 2) >> ((1 : Fin 2) >> r))
      have hcomb := ms_add h1 h2
      have hpow : (([0, 1] : List (Fin 2)) ^ (n + 1)) +> r =
          (([0, 1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> ((1 : Fin 2) >> r)) := by
        rw [show n + 1 = n + 1 from rfl, list_pow_add ([0, 1] : List (Fin 2)) n 1,
          list_pow_one, append_assoc_lb]
        rfl
      rw [hpow, show 2 * (n + 1) = 2 + 2 * n by omega, list_pow_succ_left, append_assoc_lb]
      exact hcomb

private theorem sweep_mBR_01 (n : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep target_tm (l {{1}}> (([0, 1] : List (Fin 2)) ^ n +> r)) (2 * n) =
        some ((([0, 1] : List (Fin 2)) ^ n +> l) {{1}}> r) := by
  induction n with
  | zero => intro l r; exact ms_zero _
  | succ n ih =>
      intro l r
      have h1 : multiStep target_tm (l {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ n +> r)))) 2 =
          some (((0 : Fin 2) >> ((1 : Fin 2) >> l)) {{1}}> (([0, 1] : List (Fin 2)) ^ n +> r)) :=
        ms_add (raw_mBR_0 _ _) (raw_mCR_1 _ _)
      have h2 := ih ((0 : Fin 2) >> ((1 : Fin 2) >> l)) r
      have hcomb := ms_add h1 h2
      have hpow : (([0, 1] : List (Fin 2)) ^ (n + 1)) +> l =
          (([0, 1] : List (Fin 2)) ^ n) +> ((0 : Fin 2) >> ((1 : Fin 2) >> l)) := by
        rw [list_pow_add ([0, 1] : List (Fin 2)) n 1, list_pow_one, append_assoc_lb]
        rfl
      rw [hpow, show 2 * (n + 1) = 2 + 2 * n by omega, list_pow_succ_left, append_assoc_lb]
      exact hcomb

private theorem sweep_mCR_01 (n : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep target_tm (l {{2}}> (([0, 1] : List (Fin 2)) ^ n +> r)) (2 * n) =
        some ((([0] : List (Fin 2)) ^ (2 * n) +> l) {{2}}> r) := by
  induction n with
  | zero => intro l r; exact ms_zero _
  | succ n ih =>
      intro l r
      have h1 : multiStep target_tm (l {{2}}> ((0 : Fin 2) >> ((1 : Fin 2) >> (([0, 1] : List (Fin 2)) ^ n +> r)))) 2 =
          some (((0 : Fin 2) >> ((0 : Fin 2) >> l)) {{2}}> (([0, 1] : List (Fin 2)) ^ n +> r)) :=
        ms_add (raw_mCR_0 _ _) (raw_mDR_1 _ _)
      have h2 := ih ((0 : Fin 2) >> ((0 : Fin 2) >> l)) r
      have hcomb := ms_add h1 h2
      have hpow : (([0] : List (Fin 2)) ^ (2 * (n + 1))) +> l =
          (([0] : List (Fin 2)) ^ (2 * n)) +> ((0 : Fin 2) >> ((0 : Fin 2) >> l)) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, list_pow_add ([0] : List (Fin 2)) (2 * n) 2,
          append_assoc_lb]
        rfl
      rw [hpow, show 2 * (n + 1) = 2 + 2 * n by omega, list_pow_succ_left, append_assoc_lb]
      exact hcomb

private theorem sweep_mEL_ones_pair (q : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep target_tm ((([1] : List (Fin 2)) ^ (2 * q) +> l) <{{4}} r) (2 * q) =
        some (l <{{4}} (([0] : List (Fin 2)) ^ (2 * q) +> r)) := by
  induction q with
  | zero => intro l r; exact ms_zero _
  | succ q ih =>
      intro l r
      have h1 : multiStep target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> (([1] : List (Fin 2)) ^ (2 * q) +> l))) <{{4}} r) 2 =
          some ((([1] : List (Fin 2)) ^ (2 * q) +> l) <{{4}} ((0 : Fin 2) >> ((0 : Fin 2) >> r))) :=
        ms_add (raw_mEL_1 _ _) (raw_mAL_1 _ _)
      have h2 := ih l ((0 : Fin 2) >> ((0 : Fin 2) >> r))
      have hcomb := ms_add h1 h2
      have hpowL : (([1] : List (Fin 2)) ^ (2 * (q + 1))) +> l =
          (1 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> l)) := by
        rw [show 2 * (q + 1) = 2 + 2 * q by omega, list_pow_add ([1] : List (Fin 2)) 2 (2 * q),
          append_assoc_lb]
        rfl
      have hpowR : (([0] : List (Fin 2)) ^ (2 * (q + 1))) +> r =
          (([0] : List (Fin 2)) ^ (2 * q)) +> ((0 : Fin 2) >> ((0 : Fin 2) >> r)) := by
        rw [show 2 * (q + 1) = 2 * q + 2 by omega, list_pow_add ([0] : List (Fin 2)) (2 * q) 2,
          append_assoc_lb]
        rfl
      rw [hpowL, hpowR, show 2 * (q + 1) = 2 + 2 * q by omega]
      exact hcomb

private theorem sweep_mAL_ones_pair (q : ℕ) :
    ∀ (l r : ListBlank (Fin 2)),
      multiStep target_tm ((([1] : List (Fin 2)) ^ (2 * q) +> l) <{{0}} r) (2 * q) =
        some (l <{{0}} (([0] : List (Fin 2)) ^ (2 * q) +> r)) := by
  induction q with
  | zero => intro l r; exact ms_zero _
  | succ q ih =>
      intro l r
      have h1 : multiStep target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> (([1] : List (Fin 2)) ^ (2 * q) +> l))) <{{0}} r) 2 =
          some ((([1] : List (Fin 2)) ^ (2 * q) +> l) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> r))) :=
        ms_add (raw_mAL_1 _ _) (raw_mEL_1 _ _)
      have h2 := ih l ((0 : Fin 2) >> ((0 : Fin 2) >> r))
      have hcomb := ms_add h1 h2
      have hpowL : (([1] : List (Fin 2)) ^ (2 * (q + 1))) +> l =
          (1 : Fin 2) >> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> l)) := by
        rw [show 2 * (q + 1) = 2 + 2 * q by omega, list_pow_add ([1] : List (Fin 2)) 2 (2 * q),
          append_assoc_lb]
        rfl
      have hpowR : (([0] : List (Fin 2)) ^ (2 * (q + 1))) +> r =
          (([0] : List (Fin 2)) ^ (2 * q)) +> ((0 : Fin 2) >> ((0 : Fin 2) >> r)) := by
        rw [show 2 * (q + 1) = 2 * q + 2 by omega, list_pow_add ([0] : List (Fin 2)) (2 * q) 2,
          append_assoc_lb]
        rfl
      rw [hpowL, hpowR, show 2 * (q + 1) = 2 + 2 * q by omega]
      exact hcomb

private theorem sweep_mEL_ones_odd (q : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm ((([1] : List (Fin 2)) ^ (2 * q + 1) +> l) <{{4}} r) (2 * q + 1) =
      some (l <{{0}} (([0] : List (Fin 2)) ^ (2 * q + 1) +> r)) := by
  have h1 : (([1] : List (Fin 2)) ^ (2 * q + 1)) +> l =
      (([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> l) := by
    rw [list_pow_add ([1] : List (Fin 2)) (2 * q) 1, list_pow_one, append_assoc_lb]; rfl
  have h2 : (([0] : List (Fin 2)) ^ (2 * q + 1)) +> r =
      (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (2 * q)) +> r) := by
    rw [show 2 * q + 1 = 1 + 2 * q by omega, list_pow_add ([0] : List (Fin 2)) 1 (2 * q),
      list_pow_one, append_assoc_lb]; rfl
  rw [h1, h2]
  exact ms_add (sweep_mEL_ones_pair q ((1 : Fin 2) >> l) r) (raw_mEL_1 l _)

private theorem sweep_mAL_ones_odd (q : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm ((([1] : List (Fin 2)) ^ (2 * q + 1) +> l) <{{0}} r) (2 * q + 1) =
      some (l <{{4}} (([0] : List (Fin 2)) ^ (2 * q + 1) +> r)) := by
  have h1 : (([1] : List (Fin 2)) ^ (2 * q + 1)) +> l =
      (([1] : List (Fin 2)) ^ (2 * q)) +> ((1 : Fin 2) >> l) := by
    rw [list_pow_add ([1] : List (Fin 2)) (2 * q) 1, list_pow_one, append_assoc_lb]; rfl
  have h2 : (([0] : List (Fin 2)) ^ (2 * q + 1)) +> r =
      (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (2 * q)) +> r) := by
    rw [show 2 * q + 1 = 1 + 2 * q by omega, list_pow_add ([0] : List (Fin 2)) 1 (2 * q),
      list_pow_one, append_assoc_lb]; rfl
  rw [h1, h2]
  exact ms_add (sweep_mAL_ones_pair q ((1 : Fin 2) >> l) r) (raw_mAL_1 l _)

-- ============================================================================
-- Section 6: `CounterHalfUpdate` & `StrictCounterProgress` Toolkit
-- ============================================================================

private theorem hu_refl {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok) (X : List (Tok × ℕ)) :
    CounterHalfUpdate spec X X 0 0 false :=
  Or.inl ⟨[], [], X, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_cons_push {Tok : Type*} {spec : CounterRecordSpec (Fin 2) Tok}
    {X X' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : CounterHalfUpdate spec X X' rd wr p) (r : Tok × ℕ) :
    CounterHalfUpdate spec X (r :: X') rd (recordBitLen spec r + wr) p := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨u, r :: v, rest, h1, by simp [h2], hrd, by simp [bitLen_cons, hwr], hp⟩
  · exact Or.inr ⟨u, r :: v, t, d, d', rest, h1, by simp [h2], hst, hrd,
      by simp [bitLen_cons, hwr]; omega, hp⟩

private theorem hu_cons_pop {Tok : Type*} {spec : CounterRecordSpec (Fin 2) Tok}
    {X X' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : CounterHalfUpdate spec X X' rd wr p) (r : Tok × ℕ) :
    CounterHalfUpdate spec (r :: X) X' (recordBitLen spec r + rd) wr p := by
  rcases h with ⟨u, v, rest, h1, h2, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, h1, h2, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨r :: u, v, rest, by simp [h1], h2, by simp [bitLen_cons, hrd], hwr, hp⟩
  · exact Or.inr ⟨r :: u, v, t, d, d', rest, by simp [h1], h2, hst,
      by simp [bitLen_cons, hrd]; omega, hwr, hp⟩

private theorem hu_pop_top {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (u : List (Tok × ℕ)) (rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec (u ++ rest) rest (stackRecordBitLen spec u) 0 false :=
  Or.inl ⟨u, [], rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_push_top {Tok : Type*} (spec : CounterRecordSpec (Fin 2) Tok)
    (v : List (Tok × ℕ)) (rest : List (Tok × ℕ)) :
    CounterHalfUpdate spec rest (v ++ rest) 0 (stackRecordBitLen spec v) false :=
  Or.inl ⟨[], v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_push01L (n : ℕ) (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (push01L n L) 0 (2 * n) false := by
  cases n with
  | zero => exact hu_refl specL L
  | succ n' =>
      cases L with
      | nil =>
          refine Or.inl ⟨[], [(.L01, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, recLenL_L01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              refine Or.inr ⟨[], [], .L01, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [strideL_L01, bodyLenL_L01, bitLen_nil]; try omega
              · simp [strideL_L01, bodyLenL_L01, bitLen_nil]; try omega
              · have : ¬(d + n' + 1 < d) := by omega
                simp [this]
          | L0 =>
              refine Or.inl ⟨[], [(.L01, n')], (.L0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, recLenL_L01]
          | L1 =>
              refine Or.inl ⟨[], [(.L01, n')], (.L1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, recLenL_L01]

private theorem hu_push1nL (n : ℕ) (L : List (TokL × ℕ)) :
    CounterHalfUpdate specL L (push1nL n L) 0 n false := by
  cases n with
  | zero => exact hu_refl specL L
  | succ n' =>
      cases L with
      | nil =>
          refine Or.inl ⟨[], [(.L1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, recLenL_L1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              refine Or.inr ⟨[], [], .L1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [strideL_L1, bodyLenL_L1, bitLen_nil]; try omega
              · simp [strideL_L1, bodyLenL_L1, bitLen_nil]; try omega
              · have : ¬(d + n' + 1 < d) := by omega
                simp [this]
          | L0 =>
              refine Or.inl ⟨[], [(.L1, n')], (.L0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, recLenL_L1]
          | L01 =>
              refine Or.inl ⟨[], [(.L1, n')], (.L01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, recLenL_L1]

private theorem hu_push0_1L (L : List (TokL × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specL L (push0_1L L) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧
      (p = true → stackRecordBitLen specL L < stackRecordBitLen specL (push0_1L L)) := by
  cases L with
  | nil => exact ⟨0, 0, false, hu_refl specL [], by omega, by omega, by simp⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨0, 1, false,
            Or.inr ⟨[], [], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, by simp⟩
          · simp [strideL_L0, bodyLenL_L0, bitLen_nil]; try omega
          · simp [strideL_L0, bodyLenL_L0, bitLen_nil]; try omega
          · have : ¬(d + 1 < d) := by omega
            simp [this]
      | L1 =>
          cases d with
          | zero =>
              have h := hu_cons_pop (hu_push01L 1 rest) (.L1, 0)
              rw [recLenL_L1] at h
              exact ⟨1, 2, false, h, by omega, by omega, by simp⟩
          | succ d' =>
              refine ⟨1, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.L01, 0)], .L1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · simp [strideL_L1, bodyLenL_L1, bitLen_nil]; try omega
              · simp [strideL_L1, bodyLenL_L1, bitLen_cons, bitLen_nil, recLenL_L01]
              · intro _; simp [bitLen_push0_1L]
      | L01 =>
          cases d with
          | zero =>
              have h1 := hu_cons_push (hu_push1nL 1 rest) (.L0, 0)
              have h2 := hu_cons_pop h1 (.L01, 0)
              rw [recLenL_L0, recLenL_L01] at h2
              exact ⟨2, 3, false, h2, by omega, by omega, by simp⟩
          | succ d' =>
              refine ⟨2, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.L0, 0), (.L1, 0)], .L01, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · simp [strideL_L01, bodyLenL_L01, bitLen_nil]; try omega
              · simp [strideL_L01, bodyLenL_L01, bitLen_cons, bitLen_nil, recLenL_L0, recLenL_L1]
              · intro _; simp [bitLen_push0_1L]

private theorem hu_push0nL (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specL L (push0nL n L) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ n + 2 ∧
      (p = true → stackRecordBitLen specL L < stackRecordBitLen specL (push0nL n L)) := by
  match n with
  | 0 => exact ⟨0, 0, false, hu_refl specL L, by omega, by omega, by simp⟩
  | 1 =>
      obtain ⟨rd, wr, p, hu, hrd, hwr, hp⟩ := hu_push0_1L L
      exact ⟨rd, wr, p, hu, hrd, by omega, hp⟩
  | m + 2 =>
      cases L with
      | nil => exact ⟨0, 0, false, hu_refl specL [], by omega, by omega, by simp⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              refine ⟨0, m + 2, false,
                Or.inr ⟨[], [], .L0, d, d + m + 2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, by simp⟩
              · simp [strideL_L0, bodyLenL_L0, bitLen_nil]; try omega
              · simp [strideL_L0, bodyLenL_L0, bitLen_nil]; try omega
              · have : ¬(d + m + 2 < d) := by omega
                simp [this]
          | L1 =>
              refine ⟨0, m + 2, false,
                Or.inl ⟨[], [(.L0, m)], (.L1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, by simp⟩
              simp [bitLen_cons, bitLen_nil, recLenL_L0]
          | L01 =>
              cases d with
              | zero =>
                  have h1 := hu_cons_push (hu_push1nL 1 rest) (.L0, m + 1)
                  have h2 := hu_cons_pop h1 (.L01, 0)
                  rw [recLenL_L0, recLenL_L01] at h2
                  exact ⟨2, m + 4, false, by simpa [push0nL] using h2, by omega, by omega, by simp⟩
              | succ d' =>
                  refine ⟨2, m + 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                    Or.inr ⟨[], [(.L0, m + 1), (.L1, 0)], .L01, d' + 1, d', rest, rfl, rfl,
                      by decide, ?_, ?_, rfl⟩,
                    by omega, by omega, ?_⟩
                  · simp [strideL_L01, bodyLenL_L01, bitLen_nil]; try omega
                  · simp [strideL_L01, bodyLenL_L01, bitLen_cons, bitLen_nil, recLenL_L0, recLenL_L1]
                  · intro _; simp [bitLen_push0nL]

-- Symmetric `CounterHalfUpdate` helpers on `R`
private theorem hu_push01R (n : ℕ) (R : List (TokR × ℕ)) :
    CounterHalfUpdate specR R (push01R n R) 0 (2 * n) false := by
  cases n with
  | zero => exact hu_refl specR R
  | succ n' =>
      cases R with
      | nil =>
          refine Or.inl ⟨[], [(.R01, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, recLenR_R01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 =>
              refine Or.inr ⟨[], [], .R01, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [strideR_R01, bodyLenR_R01, bitLen_nil]; try omega
              · simp [strideR_R01, bodyLenR_R01, bitLen_nil]; try omega
              · have : ¬(d + n' + 1 < d) := by omega
                simp [this]
          | R0 =>
              refine Or.inl ⟨[], [(.R01, n')], (.R0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, recLenR_R01]
          | R1 =>
              refine Or.inl ⟨[], [(.R01, n')], (.R1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, recLenR_R01]

private theorem hu_push1nR (n : ℕ) (R : List (TokR × ℕ)) :
    CounterHalfUpdate specR R (push1nR n R) 0 n false := by
  cases n with
  | zero => exact hu_refl specR R
  | succ n' =>
      cases R with
      | nil =>
          refine Or.inl ⟨[], [(.R1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          simp [bitLen_cons, bitLen_nil, recLenR_R1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              refine Or.inr ⟨[], [], .R1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · simp [strideR_R1, bodyLenR_R1, bitLen_nil]; try omega
              · simp [strideR_R1, bodyLenR_R1, bitLen_nil]; try omega
              · have : ¬(d + n' + 1 < d) := by omega
                simp [this]
          | R0 =>
              refine Or.inl ⟨[], [(.R1, n')], (.R0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, recLenR_R1]
          | R01 =>
              refine Or.inl ⟨[], [(.R1, n')], (.R01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              simp [bitLen_cons, bitLen_nil, recLenR_R1]

private theorem hu_push0_1R (R : List (TokR × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specR R (push0_1R R) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 3 ∧
      (p = true → stackRecordBitLen specR R < stackRecordBitLen specR (push0_1R R)) := by
  cases R with
  | nil => exact ⟨0, 0, false, hu_refl specR [], by omega, by omega, by simp⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 =>
          refine ⟨0, 1, false,
            Or.inr ⟨[], [], .R0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, by simp⟩
          · simp [strideR_R0, bodyLenR_R0, bitLen_nil]; try omega
          · simp [strideR_R0, bodyLenR_R0, bitLen_nil]; try omega
          · have : ¬(d + 1 < d) := by omega
            simp [this]
      | R1 =>
          cases d with
          | zero =>
              have h := hu_cons_pop (hu_push01R 1 rest) (.R1, 0)
              rw [recLenR_R1] at h
              exact ⟨1, 2, false, h, by omega, by omega, by simp⟩
          | succ d' =>
              refine ⟨1, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.R01, 0)], .R1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · simp [strideR_R1, bodyLenR_R1, bitLen_nil]; try omega
              · simp [strideR_R1, bodyLenR_R1, bitLen_cons, bitLen_nil, recLenR_R01]
              · intro _; simp [bitLen_push0_1R]
      | R01 =>
          cases d with
          | zero =>
              have h1 := hu_cons_push (hu_push1nR 1 rest) (.R0, 0)
              have h2 := hu_cons_pop h1 (.R01, 0)
              rw [recLenR_R0, recLenR_R01] at h2
              exact ⟨2, 3, false, h2, by omega, by omega, by simp⟩
          | succ d' =>
              refine ⟨2, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                Or.inr ⟨[], [(.R0, 0), (.R1, 0)], .R01, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, rfl⟩,
                by omega, by omega, ?_⟩
              · simp [strideR_R01, bodyLenR_R01, bitLen_nil]; try omega
              · simp [strideR_R01, bodyLenR_R01, bitLen_cons, bitLen_nil, recLenR_R0, recLenR_R1]
              · intro _; simp [bitLen_push0_1R]

private theorem hu_push0nR (n : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specR R (push0nR n R) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ n + 2 ∧
      (p = true → stackRecordBitLen specR R < stackRecordBitLen specR (push0nR n R)) := by
  match n with
  | 0 => exact ⟨0, 0, false, hu_refl specR R, by omega, by omega, by simp⟩
  | 1 =>
      obtain ⟨rd, wr, p, hu, hrd, hwr, hp⟩ := hu_push0_1R R
      exact ⟨rd, wr, p, hu, hrd, by omega, hp⟩
  | m + 2 =>
      cases R with
      | nil => exact ⟨0, 0, false, hu_refl specR [], by omega, by omega, by simp⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              refine ⟨0, m + 2, false,
                Or.inr ⟨[], [], .R0, d, d + m + 2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, by simp⟩
              · simp [strideR_R0, bodyLenR_R0, bitLen_nil]; try omega
              · simp [strideR_R0, bodyLenR_R0, bitLen_nil]; try omega
              · have : ¬(d + m + 2 < d) := by omega
                simp [this]
          | R1 =>
              refine ⟨0, m + 2, false,
                Or.inl ⟨[], [(.R0, m)], (.R1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, by simp⟩
              simp [bitLen_cons, bitLen_nil, recLenR_R0]
          | R01 =>
              cases d with
              | zero =>
                  have h1 := hu_cons_push (hu_push1nR 1 rest) (.R0, m + 1)
                  have h2 := hu_cons_pop h1 (.R01, 0)
                  rw [recLenR_R0, recLenR_R01] at h2
                  exact ⟨2, m + 4, false, by simpa [push0nR] using h2, by omega, by omega, by simp⟩
              | succ d' =>
                  refine ⟨2, m + 4, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
                    Or.inr ⟨[], [(.R0, m + 1), (.R1, 0)], .R01, d' + 1, d', rest, rfl, rfl,
                      by decide, ?_, ?_, rfl⟩,
                    by omega, by omega, ?_⟩
                  · simp [strideR_R01, bodyLenR_R01, bitLen_nil]; try omega
                  · simp [strideR_R01, bodyLenR_R01, bitLen_cons, bitLen_nil, recLenR_R0, recLenR_R1]
                  · intro _; simp [bitLen_push0nR]

-- Active-side `R0` shrink helper (requires `Rs = (.R1, d1) :: Rs2` from `validCanonR`)
private theorem hu_active_R0_shrink (delta d d1 : ℕ) (Rs2 : List (TokR × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specR ((.R0, d + delta) :: (.R1, d1) :: Rs2)
        (push1nR 1 (push0nR d ((.R1, d1) :: Rs2))) rd wr p ∧
      rd ≤ delta + 4 ∧ wr ≤ 3 := by
  match d with
  | 0 =>
      refine ⟨delta + 2, 1, false,
        Or.inr ⟨[(.R0, 0 + delta)], [], .R1, d1, d1 + 1, Rs2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega⟩
      · simp [bitLen_cons, bitLen_nil, recLenR_R0, strideR_R1, bodyLenR_R1]
      · simp [bitLen_nil, strideR_R1, bodyLenR_R1]
      · have : ¬(d1 + 1 < d1) := by omega
        simp [this]
  | 1 =>
      cases d1 with
      | zero =>
          have h1 := hu_cons_push (hu_push01R 1 Rs2) (.R1, 0)
          have h2 := hu_cons_pop h1 (.R1, 0)
          have h3 := hu_cons_pop h2 (.R0, 1 + delta)
          rw [recLenR_R0, recLenR_R1] at h3
          have heq : push1nR 1 (push0nR 1 ((.R1, 0) :: Rs2)) = (.R1, 0) :: push01R 1 Rs2 := by
            cases Rs2 with
            | nil => rfl
            | cons r rest => rcases r with ⟨t, d0⟩; cases t <;> rfl
          refine ⟨(1 + delta + 2) + (0 + 1) + 0, 1 + 2, false, ?_, by omega, by omega⟩
          simpa [heq] using h3
      | succ d1' =>
          refine ⟨(1 + delta + 2) + 1, 3, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1),
            Or.inr ⟨[(.R0, 1 + delta)], [(.R1, 0), (.R01, 0)], .R1, d1' + 1, d1', Rs2,
              rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · simp [bitLen_cons, bitLen_nil, recLenR_R0, strideR_R1, bodyLenR_R1]
          · simp [bitLen_cons, bitLen_nil, recLenR_R1, recLenR_R01, strideR_R1, bodyLenR_R1]
  | m + 2 =>
      refine ⟨delta + 2, 1, decide (m < m + 2 + delta ∧ 2 ≤ m + 2 + delta),
        Or.inr ⟨[], [(.R1, 0)], .R0, (m + 2) + delta, m, (.R1, d1) :: Rs2,
          rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideR_R0, bodyLenR_R0]; try omega
      · simp [bitLen_cons, bitLen_nil, recLenR_R1, strideR_R0, bodyLenR_R0]; try omega

-- Active-side `L0` shrink helpers (for `mEL` and `mAL` bouncing right to `mBR`)
private theorem hu_active_L0_mEL (d d1 : ℕ) (Ls2 : List (TokL × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specL ((.L0, d) :: (.L1, d1) :: Ls2)
        (push1nL 1 (push0nL d ((.L1, d1) :: Ls2))) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 3 := by
  match d with
  | 0 =>
      refine ⟨2, 1, false,
        Or.inr ⟨[(.L0, 0)], [], .L1, d1, d1 + 1, Ls2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega⟩
      · simp [bitLen_cons, bitLen_nil, recLenL_L0, strideL_L1, bodyLenL_L1]
      · simp [bitLen_nil, strideL_L1, bodyLenL_L1]
      · have : ¬(d1 + 1 < d1) := by omega
        simp [this]
  | 1 =>
      cases d1 with
      | zero =>
          have h1 := hu_cons_push (hu_push01L 1 Ls2) (.L1, 0)
          have h2 := hu_cons_pop h1 (.L1, 0)
          have h3 := hu_cons_pop h2 (.L0, 1)
          rw [recLenL_L0, recLenL_L1] at h3
          have heq : push1nL 1 (push0nL 1 ((.L1, 0) :: Ls2)) = (.L1, 0) :: push01L 1 Ls2 := by
            cases Ls2 with
            | nil => rfl
            | cons r rest => rcases r with ⟨t, d0⟩; cases t <;> rfl
          refine ⟨4, 3, false, ?_, by omega, by omega⟩
          simpa [heq] using h3
      | succ d1' =>
          refine ⟨4, 3, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1),
            Or.inr ⟨[(.L0, 1)], [(.L1, 0), (.L01, 0)], .L1, d1' + 1, d1', Ls2,
              rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · simp [bitLen_cons, bitLen_nil, recLenL_L0, strideL_L1, bodyLenL_L1]
          · simp [bitLen_cons, bitLen_nil, recLenL_L1, recLenL_L01, strideL_L1, bodyLenL_L1]
  | m + 2 =>
      refine ⟨2, 1, decide (m < m + 2 ∧ 2 ≤ m + 2),
        Or.inr ⟨[], [(.L1, 0)], .L0, m + 2, m, (.L1, d1) :: Ls2,
          rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideL_L0, bodyLenL_L0]
      · simp [bitLen_cons, bitLen_nil, recLenL_L1, strideL_L0, bodyLenL_L0]

private theorem hu_active_L0_mAL (d d1 : ℕ) (Ls2 : List (TokL × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specL ((.L0, d) :: (.L1, d1) :: Ls2)
        ((.L1, 0) :: push0nL (d + 1) ((.L1, d1) :: Ls2)) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 3 := by
  match d with
  | 0 =>
      cases d1 with
      | zero =>
          have h1 := hu_cons_push (hu_push01L 1 Ls2) (.L1, 0)
          have h2 := hu_cons_pop h1 (.L1, 0)
          have h3 := hu_cons_pop h2 (.L0, 0)
          rw [recLenL_L0, recLenL_L1] at h3
          exact ⟨3, 3, false, by simpa [push0nL, push0_1L] using h3, by omega, by omega⟩
      | succ d1' =>
          refine ⟨3, 3, decide (d1' < d1' + 1 ∧ 2 ≤ d1' + 1),
            Or.inr ⟨[(.L0, 0)], [(.L1, 0), (.L01, 0)], .L1, d1' + 1, d1', Ls2,
              rfl, rfl, by decide, ?_, ?_, rfl⟩,
            by omega, by omega⟩
          · simp [bitLen_cons, bitLen_nil, recLenL_L0, strideL_L1, bodyLenL_L1]
          · simp [bitLen_cons, bitLen_nil, recLenL_L1, recLenL_L01, strideL_L1, bodyLenL_L1]
  | m + 1 =>
      refine ⟨1, 1, decide (m < m + 1 ∧ 2 ≤ m + 1),
        Or.inr ⟨[], [(.L1, 0)], .L0, m + 1, m, (.L1, d1) :: Ls2,
          rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideL_L0, bodyLenL_L0]
      · simp [bitLen_cons, bitLen_nil, recLenL_L1, strideL_L0, bodyLenL_L0]

-- Active-side `push0nR 2 ((.R01, d2) :: Rs2)` from `(.R01, d2 + 1) :: Rs2`
private theorem hu_active_R01_push0n2 (d2 : ℕ) (Rs2 : List (TokR × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specR ((.R01, d2 + 1) :: Rs2)
        (push0nR 2 ((.R01, d2) :: Rs2)) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 4 := by
  cases d2 with
  | zero =>
      have h1 := hu_cons_push (hu_push1nR 1 Rs2) (.R0, 1)
      have h2 := hu_cons_pop h1 (.R01, 1)
      rw [recLenR_R0, recLenR_R01] at h2
      exact ⟨4, 4, false, by simpa [push0nR] using h2, by omega, by omega⟩
  | succ d2' =>
      refine ⟨4, 4, decide (d2' < d2' + 2 ∧ 2 ≤ d2' + 2),
        Or.inr ⟨[], [(.R0, 1), (.R1, 0)], .R01, d2' + 2, d2', Rs2,
          rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideR_R01, bodyLenR_R01]; try omega
      · simp [bitLen_cons, bitLen_nil, recLenR_R0, recLenR_R1, strideR_R01, bodyLenR_R01]

-- Active-side `push0_1R ((.R01, d) :: Rs)` from `(.R01, d + 1) :: Rs`
private theorem hu_active_R01_push0_1 (d : ℕ) (Rs : List (TokR × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specR ((.R01, d + 1) :: Rs)
        (push0_1R ((.R01, d) :: Rs)) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 3 := by
  cases d with
  | zero =>
      have h1 := hu_cons_push (hu_push1nR 1 Rs) (.R0, 0)
      have h2 := hu_cons_pop h1 (.R01, 1)
      rw [recLenR_R0, recLenR_R01] at h2
      exact ⟨4, 3, false, by simpa [push0_1R] using h2, by omega, by omega⟩
  | succ d' =>
      refine ⟨4, 3, decide (d' < d' + 2 ∧ 2 ≤ d' + 2),
        Or.inr ⟨[], [(.R0, 0), (.R1, 0)], .R01, d' + 2, d', Rs,
          rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideR_R01, bodyLenR_R01]; try omega
      · simp [bitLen_cons, bitLen_nil, recLenR_R0, recLenR_R1, strideR_R01, bodyLenR_R01]

-- Active-side `push0_1R ((.R1, d1) :: Rs2)` from `(.R1, d1 + 1) :: Rs2`
private theorem hu_active_R1_push0_1 (d1 : ℕ) (Rs2 : List (TokR × ℕ)) :
    ∃ rd wr p,
      CounterHalfUpdate specR ((.R1, d1 + 1) :: Rs2)
        (push0_1R ((.R1, d1) :: Rs2)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 2 := by
  cases d1 with
  | zero =>
      have h := hu_cons_pop (hu_push01R 1 Rs2) (.R1, 1)
      rw [recLenR_R1] at h
      exact ⟨2, 2, false, by simpa [push0_1R] using h, by omega, by omega⟩
  | succ d1' =>
      refine ⟨2, 2, decide (d1' < d1' + 2 ∧ 2 ≤ d1' + 2),
        Or.inr ⟨[], [(.R01, 0)], .R1, d1' + 2, d1', Rs2, rfl, rfl, by decide, ?_, ?_, rfl⟩,
        by omega, by omega⟩
      · simp [bitLen_nil, strideR_R1, bodyLenR_R1]
      · simp [bitLen_cons, bitLen_nil, recLenR_R01, strideR_R1, bodyLenR_R1]

private theorem L_ne_nil_of_nonacc {m : ListCounterMode} {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hv : validState ⟨m, L, R⟩ = true) (hm : dfaIsAcc (modeDfaInit m) = false) :
    L ≠ [] := by
  intro h; subst h; simp [validState, dfaRunL, hm] at hv

-- Unified `StrictCounterProgress` constructors (ZERO mode cushions!)
private theorem jblu_same_R {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = true)
    (hk : 1 ≤ k)
    (huL : CounterHalfUpdate specL s.L s'.L rdL wrL pL)
    (huR : CounterHalfUpdate specR s.R s'.R rdR wrR false)
    (hgrowL : s'.L = [] ∨ stackRecordBitLen specL s.L ≤ stackRecordBitLen specL s'.L)
    (hstrictL : pL = true → stackRecordBitLen specL s.L < stackRecordBitLen specL s'.L)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  have hcL : glcEffCushionLen (modePfxL s.mode) s.L = 0 := by cases s.mode <;> exact glcEffCushionLen_nil _
  have hcR : glcEffCushionLen (modePfxR s.mode) s.R = 0 := by cases s.mode <;> exact glcEffCushionLen_nil _
  have hcL' : glcEffCushionLen (modePfxL s'.mode) s'.L = 0 := by cases s'.mode <;> exact glcEffCushionLen_nil _
  have hcR' : glcEffCushionLen (modePfxR s'.mode) s'.R = 0 := by cases s'.mode <;> exact glcEffCushionLen_nil _
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, false, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro ⟨_, h1, _⟩; cases h1
  · intro _; simp only [hm, ↓reduceIte, hcL, hcL', Nat.zero_add]; exact ⟨hgrowL, trivial⟩
  · intro hp; rw [hcL, hcL']; simp only [Nat.zero_add]; exact Or.inl (hstrictL hp)
  · intro hp; cases hp
  · intro _ h; rw [hm'] at h; cases h
  · intro h _; rw [hm] at h; cases h

private theorem jblu_same_L {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (huL : CounterHalfUpdate specL s.L s'.L rdL wrL false)
    (huR : CounterHalfUpdate specR s.R s'.R rdR wrR pR)
    (hgrowR : s'.R = [] ∨ stackRecordBitLen specR s.R ≤ stackRecordBitLen specR s'.R)
    (hstrictR : pR = true → stackRecordBitLen specR s.R < stackRecordBitLen specR s'.R)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  have hcL : glcEffCushionLen (modePfxL s.mode) s.L = 0 := by cases s.mode <;> exact glcEffCushionLen_nil _
  have hcR : glcEffCushionLen (modePfxR s.mode) s.R = 0 := by cases s.mode <;> exact glcEffCushionLen_nil _
  have hcL' : glcEffCushionLen (modePfxL s'.mode) s'.L = 0 := by cases s'.mode <;> exact glcEffCushionLen_nil _
  have hcR' : glcEffCushionLen (modePfxR s'.mode) s'.R = 0 := by cases s'.mode <;> exact glcEffCushionLen_nil _
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, false, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro ⟨⟨h1, _⟩, _⟩; cases h1
  · intro _; simp only [hm, Bool.false_eq_true, ↓reduceIte, hcR, hcR', Nat.zero_add]; exact ⟨hgrowR, trivial⟩
  · intro hp; cases hp
  · intro hp; rw [hcR, hcR']; simp only [Nat.zero_add]; exact Or.inl (hstrictR hp)
  · intro h _; rw [hm] at h; cases h
  · intro _ h; rw [hm'] at h; cases h

private theorem jblu_flip_RL {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm : modeIsRight s.mode = true) (hm' : modeIsRight s'.mode = false)
    (hk : 1 ≤ k)
    (huL : CounterHalfUpdate specL s.L s'.L rdL wrL pL)
    (huR : CounterHalfUpdate specR s.R s'.R rdR wrR pR)
    (hstrictL : pL = true → stackRecordBitLen specL s.L < stackRecordBitLen specL s'.L)
    (hcons : pR = true →
      stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.left) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  have hcL : glcEffCushionLen (modePfxL s.mode) s.L = 0 := by cases s.mode <;> exact glcEffCushionLen_nil _
  have hcR : glcEffCushionLen (modePfxR s.mode) s.R = 0 := by cases s.mode <;> exact glcEffCushionLen_nil _
  have hcL' : glcEffCushionLen (modePfxL s'.mode) s'.L = 0 := by cases s'.mode <;> exact glcEffCushionLen_nil _
  have hcR' : glcEffCushionLen (modePfxR s'.mode) s'.R = 0 := by cases s'.mode <;> exact glcEffCushionLen_nil _
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro ⟨⟨hpL, hnot⟩, _⟩
    rw [hcL, hcL'] at hnot; simp only [Nat.zero_add] at hnot
    exact hnot (hstrictL hpL)
  · intro heq; rw [hm, hm'] at heq; cases heq
  · intro hp; rw [hcL, hcL']; simp only [Nat.zero_add]; exact Or.inl (hstrictL hp)
  · intro hp
    rw [hcL, hcR, hcL', hcR']; simp only [Nat.zero_add]
    exact Or.inr ⟨hm, hm', hcons hp⟩
  · intro _ _; exact hdir
  · intro h _; rw [hm] at h; cases h

private theorem jblu_flip_LR {s s' : GLCState ListCounterMode TokL TokR} {k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm : modeIsRight s.mode = false) (hm' : modeIsRight s'.mode = true)
    (hk : 1 ≤ k)
    (huL : CounterHalfUpdate specL s.L s'.L rdL wrL pL)
    (huR : CounterHalfUpdate specR s.R s'.R rdR wrR pR)
    (hstrictR : pR = true → stackRecordBitLen specR s.R < stackRecordBitLen specR s'.R)
    (hcons : pL = true →
      stackRecordBitLen specL s.L + stackRecordBitLen specR s.R ≤
        stackRecordBitLen specL s'.L + stackRecordBitLen specR s'.R)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hdir : GLCFinalStepDir target_tm (evalListCounterCfg s) k Dir.right) :
    StrictCounterProgress target_tm specL specR evalListCounterCfg
      modeIsRight modePfxL modePfxR s s' k := by
  have hcL : glcEffCushionLen (modePfxL s.mode) s.L = 0 := by cases s.mode <;> exact glcEffCushionLen_nil _
  have hcR : glcEffCushionLen (modePfxR s.mode) s.R = 0 := by cases s.mode <;> exact glcEffCushionLen_nil _
  have hcL' : glcEffCushionLen (modePfxL s'.mode) s'.L = 0 := by cases s'.mode <;> exact glcEffCushionLen_nil _
  have hcR' : glcEffCushionLen (modePfxR s'.mode) s'.R = 0 := by cases s'.mode <;> exact glcEffCushionLen_nil _
  refine ⟨⟨hk, rdL, wrL, rdR, wrR, pL, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro ⟨_, ⟨hpR, hnot⟩⟩
    rw [hcR, hcR'] at hnot; simp only [Nat.zero_add] at hnot
    exact hnot (hstrictR hpR)
  · intro heq; rw [hm, hm'] at heq; cases heq
  · intro hp
    rw [hcL, hcR, hcL', hcR']; simp only [Nat.zero_add]
    exact Or.inr ⟨hm, hm', hcons hp⟩
  · intro hp; rw [hcR, hcR']; simp only [Nat.zero_add]; exact Or.inl (hstrictR hp)
  · intro h _; rw [hm] at h; cases h
  · intro _ _; exact hdir

-- ============================================================================
-- Section 7: Per-Mode Step Soundness & Bounded Halting Fidelity (`GLC-1` / `GLC-2`)
-- ============================================================================

-- Helper: `encCounterHalf specL ((.L1, k) :: X)` in `ListBlank` form
private theorem validState_mk {m : ListCounterMode} {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hL : validCanonL L = true) (hR : validCanonR R = true)
    (hdfa : dfaIsAcc (dfaRunL (modeDfaInit m) L) = true) :
    sys.validState ⟨m, L, R⟩ = true := by
  simp [sys, validState, hL, hR, hdfa]

private theorem validCanonL_cons_01_1_of_not_L1 {k : ℕ} {X : List (TokL × ℕ)}
    (hX : validCanonL X = true) (hnot : ∀ d rest, X ≠ (.L1, d) :: rest) :
    validCanonL ((.L01, 0) :: (.L1, k) :: X) = true := by
  have h1 := validCanonL_cons_L1_of_not_L1 (k := k) hX hnot
  simpa [validCanonL] using h1

private theorem validCanonL_cons_1_01_1_of_not_L1 {k : ℕ} {X : List (TokL × ℕ)}
    (hX : validCanonL X = true) (hnot : ∀ d rest, X ≠ (.L1, d) :: rest) :
    validCanonL ((.L1, 0) :: (.L01, 0) :: (.L1, k) :: X) = true := by
  have h1 := validCanonL_cons_01_1_of_not_L1 (k := k) hX hnot
  simpa [validCanonL] using h1

-- Factoring the common `mBR` / `mDR` push-block tails from `l {{5}}> r` (`F` reading `Rs`!)
private theorem raw_mFR_nil (l : ListBlank (Fin 2)) :
    multiStep target_tm (l {{5}}> (default : ListBlank (Fin 2))) 2 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> l)) {{1}}> default) := by
  have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := zero_cons_default_lb.symm
  conv_lhs => rw [h0]
  have h1 := raw_mFR_0 l default
  have h2 := raw_mAR_0 ((1 : Fin 2) >> l) default
  rw [← h0] at h2
  exact ms_add h1 h2

private theorem raw_mFR_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{5}}> ((0 : Fin 2) >> ((1 : Fin 2) >> r))) 3 =
      some (l <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> r))) := by
  have h1 := raw_mFR_0 l ((1 : Fin 2) >> r)
  have h2 := raw_mAR_1 ((1 : Fin 2) >> l) r
  have h3 := raw_mEL_1 l ((0 : Fin 2) >> r)
  exact ms_add (ms_add h1 h2) h3

private theorem raw_mFR_01_dir (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir target_tm (l {{5}}> ((0 : Fin 2) >> ((1 : Fin 2) >> r))) 3 Dir.left :=
  finalDir_of_EL_last (ms_add (raw_mFR_0 l ((1 : Fin 2) >> r)) (raw_mAR_1 ((1 : Fin 2) >> l) r))

private theorem raw_mFR_00 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> r))) 2 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> l)) {{1}}> r) :=
  ms_add (raw_mFR_0 l ((0 : Fin 2) >> r)) (raw_mAR_0 ((1 : Fin 2) >> l) r)

private theorem raw_mFR_000 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r)))) 3 =
      some (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))) {{2}}> r) :=
  ms_add (raw_mFR_00 l ((0 : Fin 2) >> r)) (raw_mBR_0 _ _)

private theorem raw_mFR_0000 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r))))) 4 =
      some (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l)))) {{3}}> r) :=
  ms_add (raw_mFR_000 l ((0 : Fin 2) >> r)) (raw_mCR_0 _ _)

private theorem raw_mFR_000001 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))))))) 6 =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))))) <{{0}} ((0 : Fin 2) >> r)) :=
  ms_add (ms_add (raw_mFR_0000 l ((0 : Fin 2) >> ((1 : Fin 2) >> r))) (raw_mDR_0 _ _)) (raw_mER_1 _ _)

private theorem raw_mFR_000001_dir (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir target_tm (l {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> r))))))) 6 Dir.left :=
  finalDir_of_E_last (ms_add (raw_mFR_0000 l ((0 : Fin 2) >> ((1 : Fin 2) >> r))) (raw_mDR_0 _ _))

private theorem raw_mFR_000000 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r))))))) 6 =
      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> l))))) <{{0}} ((1 : Fin 2) >> r)) :=
  ms_add (ms_add (raw_mFR_0000 l ((0 : Fin 2) >> ((0 : Fin 2) >> r))) (raw_mDR_0 _ _)) (raw_mER_0 _ _)

private theorem raw_mFR_000000_dir (l r : ListBlank (Fin 2)) :
    GLCFinalStepDir target_tm (l {{5}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> r))))))) 6 Dir.left :=
  finalDir_of_E_last (ms_add (raw_mFR_0000 l ((0 : Fin 2) >> ((0 : Fin 2) >> r))) (raw_mDR_0 _ _))

private theorem finalDir_comp {c c₁ : Cfg (Fin 2) (Fin 6)} {m k : ℕ} {d : Dir}
    (h1 : multiStep target_tm c m = some c₁) (hk : 1 ≤ k)
    (h2 : GLCFinalStepDir target_tm c₁ k d) :
    GLCFinalStepDir target_tm c (m + k) d := by
  rcases h2 with ⟨cp, hcp, hd⟩
  refine ⟨cp, ?_, hd⟩
  rw [show m + k - 1 = m + (k - 1) by omega]
  exact ms_add h1 hcp

-- Mode 1: `mEL` (`<E`, `isRight = false`)
private theorem mEL_step_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState ⟨.mEL, L, R⟩ = true)
    (hs : sys.stepMacro ⟨.mEL, L, R⟩ = some s') :
    sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm specL specR evalListCounterCfg
          modeIsRight modePfxL modePfxR ⟨.mEL, L, R⟩ s' k_step ∧
        multiStep target_tm (evalListCounterCfg ⟨.mEL, L, R⟩) k_step =
          some (evalListCounterCfg s') := by
  have hv' := hv
  simp only [sys, validState, Bool.and_eq_true] at hv'
  rcases hv' with ⟨⟨hL, hR⟩, hdfa⟩
  cases L with
  | nil =>
      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
      refine ⟨validState_mk rfl (validCanonR_push1nR 1 hR) (by decide), 2, ?_, ?_⟩
      · have hms : multiStep target_tm (evalListCounterCfg ⟨.mEL, [], R⟩) 2 =
            some (evalListCounterCfg ⟨.mBR, [(.L1, 0)], push1nR 1 R⟩) := by
          simp only [evalListCounterCfg, encL_nil, encL_L1, list_pow_one, encR_push1nR]
          have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := zero_cons_default_lb.symm
          have h1 := raw_mEL_0 default (encCounterHalf specR R)
          have h2 := raw_mAL_0 default ((1 : Fin 2) >> encCounterHalf specR R)
          rw [← h0] at h1 h2
          exact ms_add h1 h2
        refine jblu_flip_LR rfl rfl (by decide)
          (hu_push_top specL [(.L1, 0)] []) (hu_push1nR 1 R)
          (by simp) (by simp) (by decide)
          (by decide)
          (finalDir_to_B (by decide) hms rfl)
      · simp only [evalListCounterCfg, encL_nil, encL_L1, list_pow_one, encR_push1nR]
        have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := zero_cons_default_lb.symm
        have h1 := raw_mEL_0 default (encCounterHalf specR R)
        have h2 := raw_mAL_0 default ((1 : Fin 2) >> encCounterHalf specR R)
        rw [← h0] at h1 h2
        exact ms_add h1 h2
  | cons r Ls =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          have hdfa' : dfaIsAcc (dfaRunL .s7 Ls) = true := by
            have hle : dfaLe (dfaRunBits .s7 (([0, 1] : List (Fin 2)) ^ (d + 1))) (dfaRunBits .s7 []) = true := by
              rw [dfaRunBits_01s]; cases d with | zero => rfl | succ _ => rfl
            exact dfaIsAcc_mono_pop (([0, 1] : List (Fin 2)) ^ (d + 1)) [] hdfa (encL_L01 d Ls) hle rfl
          refine ⟨validState_mk (validCanonL_tail hL) (validCanonR_push01R (d + 1) hR) hdfa',
            2 * (d + 1), ?_, ?_⟩
          · have huL := hu_pop_top specL [(.L01, d)] Ls
            rw [show stackRecordBitLen specL [(.L01, d)] = 2 * (d + 1) by simp [bitLen_cons, bitLen_nil, recLenL_L01]] at huL
            refine jblu_same_L rfl rfl (by omega) huL (hu_push01R (d + 1) R)
              (Or.inr (by dsimp only; rw [bitLen_push01R]; omega)) (by simp) (by omega) (by omega)
          · simp only [evalListCounterCfg, encL_L01, encR_push01R]
            exact sweep_mEL_01 (d + 1) (encCounterHalf specL Ls) (encCounterHalf specR R)
      | L1 =>
          have hdfa' : dfaIsAcc (dfaRunL .s7 Ls) = true := by
            have hle : dfaLe (dfaRunBits .s7 (([1] : List (Fin 2)) ^ (d + 1))) (dfaRunBits .s7 []) = true := by
              rw [dfaRunBits_ones]; dsimp only; decide
            exact dfaIsAcc_mono_pop (([1] : List (Fin 2)) ^ (d + 1)) [] hdfa (encL_L1 d Ls) hle rfl
          by_cases hmod : d % 2 = 0
          · have hmb : (d % 2 == 0) = true := by simp [hmod]
            simp only [sys, stepMacro, hmb, ↓reduceIte, Option.some.injEq] at hs; subst hs
            refine ⟨validState_mk (validCanonL_tail hL) (validCanonR_push0nR (d + 1) hR) hdfa',
              d + 1, ?_, ?_⟩
            · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0nR (d + 1) R
              have huL := hu_pop_top specL [(.L1, d)] Ls
              rw [show stackRecordBitLen specL [(.L1, d)] = d + 1 by simp [bitLen_cons, bitLen_nil, recLenL_L1]] at huL
              have hgrowR : push0nR (d + 1) R = [] ∨
                  stackRecordBitLen specR R ≤ stackRecordBitLen specR (push0nR (d + 1) R) := by
                cases R with
                | nil => exact Or.inl (by cases d <;> rfl)
                | cons _ _ => exact Or.inr (by rw [bitLen_push0nR]; simp)
              refine jblu_same_L rfl rfl (by omega) huL huR hgrowR hpR (by omega) (by omega)
            · set q := d / 2
              have hd : d + 1 = 2 * q + 1 := by omega
              simp only [evalListCounterCfg, encL_L1, encR_push0nR, hd]
              exact sweep_mEL_ones_odd q (encCounterHalf specL Ls) (encCounterHalf specR R)
          · have hmb : (d % 2 == 0) = false := by simp [hmod]
            simp only [sys, stepMacro, hmb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
            refine ⟨validState_mk (validCanonL_tail hL) (validCanonR_push0nR (d + 1) hR) hdfa',
              d + 1, ?_, ?_⟩
            · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0nR (d + 1) R
              have huL := hu_pop_top specL [(.L1, d)] Ls
              rw [show stackRecordBitLen specL [(.L1, d)] = d + 1 by simp [bitLen_cons, bitLen_nil, recLenL_L1]] at huL
              have hgrowR : push0nR (d + 1) R = [] ∨
                  stackRecordBitLen specR R ≤ stackRecordBitLen specR (push0nR (d + 1) R) := by
                cases R with
                | nil => exact Or.inl (by cases d <;> rfl)
                | cons _ _ => exact Or.inr (by rw [bitLen_push0nR]; simp)
              refine jblu_same_L rfl rfl (by omega) huL huR hgrowR hpR (by omega) (by omega)
            · set q := d / 2 + 1
              have hd : d + 1 = 2 * q := by omega
              simp only [evalListCounterCfg, encL_L1, encR_push0nR, hd]
              exact sweep_mEL_ones_pair q (encCounterHalf specL Ls) (encCounterHalf specR R)
      | L0 =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          obtain ⟨d1, Ls2, hLsEq, h1⟩ := validCanonL_of_L0_cons hL
          subst hLsEq
          have hL' : validCanonL (push1nL 1 (push0nL d ((.L1, d1) :: Ls2))) = true :=
            validCanonL_push1nL 1 (validCanonL_push0nL d h1)
          have hdfa' : dfaIsAcc (dfaRunL .s1 (push1nL 1 (push0nL d ((.L1, d1) :: Ls2)))) = true := by
            have hlb1 : encCounterHalf specL ((.L0, d) :: (.L1, d1) :: Ls2) =
                ([0, 0] : List (Fin 2)) +> encCounterHalf specL (push0nL d ((.L1, d1) :: Ls2)) := by
              rw [encL_L0, encL_push0nL, ← append_assoc_lb,
                show d + 2 = 2 + d by omega, list_pow_add ([0] : List (Fin 2)) 2 d]; rfl
            have hlb2 : encCounterHalf specL (push1nL 1 (push0nL d ((.L1, d1) :: Ls2))) =
                ([1] : List (Fin 2)) +> encCounterHalf specL (push0nL d ((.L1, d1) :: Ls2)) := by
              rw [encL_push1nL, list_pow_one]
            exact dfaIsAcc_mono_pop [0, 0] [1] hdfa hlb1 (by decide) hlb2
          have hms : multiStep target_tm (evalListCounterCfg ⟨.mEL, (.L0, d) :: (.L1, d1) :: Ls2, R⟩) 2 =
              some (evalListCounterCfg ⟨.mBR, push1nL 1 (push0nL d ((.L1, d1) :: Ls2)), push1nR 1 R⟩) := by
            simp only [evalListCounterCfg, encL_L0, encL_push1nL, encL_push0nL, encR_push1nR, list_pow_one]
            rw [show d + 2 = 2 + d by omega, list_pow_add ([0] : List (Fin 2)) 2 d, append_assoc_lb]
            exact ms_add (raw_mEL_0 _ _) (raw_mAL_0 _ _)
          refine ⟨validState_mk hL' (validCanonR_push1nR 1 hR) hdfa', 2, ?_, hms⟩
          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L0_mEL d d1 Ls2
          refine jblu_flip_LR rfl rfl (by decide) huL (hu_push1nR 1 R) (by simp)
            (by
              intro _
              simp only [bitLen_cons, recLenL_L0, bitLen_push1nL, bitLen_push0nL, bitLen_push1nR]
              simp; omega)
            (by omega) (by omega) (finalDir_to_B (by decide) hms rfl)

-- Mode 2: `mAL` (`<A`, `isRight = false`)
private theorem mAL_step_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState ⟨.mAL, L, R⟩ = true)
    (hs : sys.stepMacro ⟨.mAL, L, R⟩ = some s') :
    sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm specL specR evalListCounterCfg
          modeIsRight modePfxL modePfxR ⟨.mAL, L, R⟩ s' k_step ∧
        multiStep target_tm (evalListCounterCfg ⟨.mAL, L, R⟩) k_step =
          some (evalListCounterCfg s') := by
  have hv' := hv
  simp only [sys, validState, Bool.and_eq_true] at hv'
  rcases hv' with ⟨⟨hL, hR⟩, hdfa⟩
  cases L with
  | nil =>
      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
      have hms : multiStep target_tm (evalListCounterCfg ⟨.mAL, [], R⟩) 1 =
          some (evalListCounterCfg ⟨.mBR, [(.L1, 0)], R⟩) := by
        simp only [evalListCounterCfg, encL_nil, encL_L1]
        have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := zero_cons_default_lb.symm
        conv_lhs => rw [h0]
        exact raw_mAL_0 default (encCounterHalf specR R)
      refine ⟨validState_mk rfl hR (by decide), 1, ?_, hms⟩
      refine jblu_flip_LR rfl rfl (by decide)
        (hu_push_top specL [(.L1, 0)] []) (hu_refl specR R)
        (by simp) (by simp) (by decide)
        (by decide)
        (finalDir_to_B (by decide) hms rfl)
  | cons r Ls =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          obtain ⟨d1, Ls2, hLsEq, h1⟩ := validCanonL_of_L0_cons hL
          subst hLsEq
          have hL' : validCanonL ((.L1, 0) :: push0nL (d + 1) ((.L1, d1) :: Ls2)) = true :=
            validCanonL_cons_L1_of_not_L1 (validCanonL_push0nL (d + 1) h1) (push0nL_succ_not_L1 d _)
          have hdfa' : dfaIsAcc (dfaRunL .s1 ((.L1, 0) :: push0nL (d + 1) ((.L1, d1) :: Ls2))) = true := by
            have hlb1 : encCounterHalf specL ((.L0, d) :: (.L1, d1) :: Ls2) =
                ([0] : List (Fin 2)) +> encCounterHalf specL (push0nL (d + 1) ((.L1, d1) :: Ls2)) := by
              rw [encL_L0, encL_push0nL, ← append_assoc_lb,
                show d + 2 = 1 + (d + 1) by omega, list_pow_add ([0] : List (Fin 2)) 1 (d + 1)]; rfl
            have hlb2 : encCounterHalf specL ((.L1, 0) :: push0nL (d + 1) ((.L1, d1) :: Ls2)) =
                ([1] : List (Fin 2)) +> encCounterHalf specL (push0nL (d + 1) ((.L1, d1) :: Ls2)) := by
              rw [encL_L1, list_pow_one]
            exact dfaIsAcc_mono_pop [0] [1] hdfa hlb1 (by decide) hlb2
          have hms : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L0, d) :: (.L1, d1) :: Ls2, R⟩) 1 =
              some (evalListCounterCfg ⟨.mBR, (.L1, 0) :: push0nL (d + 1) ((.L1, d1) :: Ls2), R⟩) := by
            simp only [evalListCounterCfg, encL_L0, encL_L1, encL_push0nL]
            rw [show d + 2 = 1 + (d + 1) by omega, list_pow_add ([0] : List (Fin 2)) 1 (d + 1), append_assoc_lb]
            exact raw_mAL_0 _ _
          refine ⟨validState_mk hL' hR hdfa', 1, ?_, hms⟩
          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hu_active_L0_mAL d d1 Ls2
          refine jblu_flip_LR rfl rfl (by decide) huL (hu_refl specR R) (by simp)
            (by
              intro _
              simp only [bitLen_cons, recLenL_L0, recLenL_L1, bitLen_push0nL]
              simp; omega)
            (by omega) (by omega) (finalDir_to_B (by decide) hms rfl)
      | L01 =>
          cases d with
          | zero =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hdfa' : dfaIsAcc (dfaRunL .s1 (push1nL 2 Ls)) = true := by
                have hlb1 : encCounterHalf specL ((.L01, 0) :: Ls) =
                    ([0, 1] : List (Fin 2)) +> encCounterHalf specL Ls := by
                  rw [encL_L01, list_pow_one]
                have hlb2 : encCounterHalf specL (push1nL 2 Ls) =
                    ([1, 1] : List (Fin 2)) +> encCounterHalf specL Ls := by
                  rw [encL_push1nL]; rfl
                exact dfaIsAcc_mono_pop [0, 1] [1, 1] hdfa hlb1 (by decide) hlb2
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L01, 0) :: Ls, R⟩) 1 =
                  some (evalListCounterCfg ⟨.mBR, push1nL 2 Ls, R⟩) := by
                simp only [evalListCounterCfg, encL_L01, encL_push1nL]
                exact raw_mAL_0 _ _
              refine ⟨validState_mk (validCanonL_push1nL 2 (validCanonL_tail hL)) hR hdfa', 1, ?_, hms⟩
              have huL := hu_cons_pop (hu_push1nL 2 Ls) (.L01, 0)
              rw [recLenL_L01] at huL
              refine jblu_flip_LR rfl rfl (by decide) huL (hu_refl specR R) (by simp) (by simp)
                (by omega) (by omega) (finalDir_to_B (by decide) hms rfl)
          | succ d' =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hrest : validCanonL ((.L01, d') :: Ls) = true := by
                cases Ls with
                | nil => rfl
                | cons r₂ rest₂ =>
                    rcases r₂ with ⟨t₂, d₂⟩
                    cases t₂ <;> simp [validCanonL] at hL ⊢ <;> exact hL
              have hL' : validCanonL ((.L1, 1) :: (.L01, d') :: Ls) = true := by
                simpa [validCanonL] using hrest
              have hdfa' : dfaIsAcc (dfaRunL .s1 ((.L1, 1) :: (.L01, d') :: Ls)) = true := by
                have hlb1 : encCounterHalf specL ((.L01, d' + 1) :: Ls) =
                    ([0, 1] : List (Fin 2)) +> encCounterHalf specL ((.L01, d') :: Ls) := by
                  rw [encL_L01, encL_L01, show d' + 1 + 1 = 1 + (d' + 1) by omega,
                    list_pow_add ([0, 1] : List (Fin 2)) 1 (d' + 1), list_pow_one, append_assoc_lb]
                have hlb2 : encCounterHalf specL ((.L1, 1) :: (.L01, d') :: Ls) =
                    ([1, 1] : List (Fin 2)) +> encCounterHalf specL ((.L01, d') :: Ls) := by
                  rw [encL_L1]; rfl
                exact dfaIsAcc_mono_pop [0, 1] [1, 1] hdfa hlb1 (by decide) hlb2
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mAL, (.L01, d' + 1) :: Ls, R⟩) 1 =
                  some (evalListCounterCfg ⟨.mBR, (.L1, 1) :: (.L01, d') :: Ls, R⟩) := by
                simp only [evalListCounterCfg, encL_L01, encL_L1]
                rw [show d' + 1 + 1 = 1 + (d' + 1) by omega,
                  list_pow_add ([0, 1] : List (Fin 2)) 1 (d' + 1), list_pow_one, append_assoc_lb]
                exact raw_mAL_0 _ _
              refine ⟨validState_mk hL' hR hdfa', 1, ?_, hms⟩
              have huL : CounterHalfUpdate specL ((.L01, d' + 1) :: Ls) ((.L1, 1) :: (.L01, d') :: Ls)
                  2 2 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
                refine Or.inr ⟨[], [(.L1, 1)], .L01, d' + 1, d', Ls, rfl, rfl, by decide, ?_, ?_, rfl⟩
                · simp [bitLen_nil, strideL_L01, bodyLenL_L01]
                · simp [bitLen_cons, bitLen_nil, recLenL_L1, strideL_L01, bodyLenL_L01]
              refine jblu_flip_LR rfl rfl (by decide) huL (hu_refl specR R) (by simp)
                (by
                  intro _
                  simp only [bitLen_cons, recLenL_L01, recLenL_L1]; omega)
                (by omega) (by omega) (finalDir_to_B (by decide) hms rfl)
      | L1 =>
          have hdfa' : dfaIsAcc (dfaRunL .s7 Ls) = true := by
            have hle : dfaLe (dfaRunBits .s7 (([1] : List (Fin 2)) ^ (d + 1))) (dfaRunBits .s7 []) = true := by
              rw [dfaRunBits_ones]; dsimp only; decide
            exact dfaIsAcc_mono_pop (([1] : List (Fin 2)) ^ (d + 1)) [] hdfa (encL_L1 d Ls) hle rfl
          by_cases hmod : d % 2 = 0
          · have hmb : (d % 2 == 0) = true := by simp [hmod]
            simp only [sys, stepMacro, hmb, ↓reduceIte, Option.some.injEq] at hs; subst hs
            refine ⟨validState_mk (validCanonL_tail hL) (validCanonR_push0nR (d + 1) hR) hdfa',
              d + 1, ?_, ?_⟩
            · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0nR (d + 1) R
              have huL := hu_pop_top specL [(.L1, d)] Ls
              rw [show stackRecordBitLen specL [(.L1, d)] = d + 1 by simp [bitLen_cons, bitLen_nil, recLenL_L1]] at huL
              have hgrowR : push0nR (d + 1) R = [] ∨
                  stackRecordBitLen specR R ≤ stackRecordBitLen specR (push0nR (d + 1) R) := by
                cases R with
                | nil => exact Or.inl (by cases d <;> rfl)
                | cons _ _ => exact Or.inr (by rw [bitLen_push0nR]; simp)
              refine jblu_same_L rfl rfl (by omega) huL huR hgrowR hpR (by omega) (by omega)
            · set q := d / 2
              have hd : d + 1 = 2 * q + 1 := by omega
              simp only [evalListCounterCfg, encL_L1, encR_push0nR, hd]
              exact sweep_mAL_ones_odd q (encCounterHalf specL Ls) (encCounterHalf specR R)
          · have hmb : (d % 2 == 0) = false := by simp [hmod]
            simp only [sys, stepMacro, hmb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
            refine ⟨validState_mk (validCanonL_tail hL) (validCanonR_push0nR (d + 1) hR) hdfa',
              d + 1, ?_, ?_⟩
            · obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0nR (d + 1) R
              have huL := hu_pop_top specL [(.L1, d)] Ls
              rw [show stackRecordBitLen specL [(.L1, d)] = d + 1 by simp [bitLen_cons, bitLen_nil, recLenL_L1]] at huL
              have hgrowR : push0nR (d + 1) R = [] ∨
                  stackRecordBitLen specR R ≤ stackRecordBitLen specR (push0nR (d + 1) R) := by
                cases R with
                | nil => exact Or.inl (by cases d <;> rfl)
                | cons _ _ => exact Or.inr (by rw [bitLen_push0nR]; simp)
              refine jblu_same_L rfl rfl (by omega) huL huR hgrowR hpR (by omega) (by omega)
            · set q := d / 2 + 1
              have hd : d + 1 = 2 * q := by omega
              simp only [evalListCounterCfg, encL_L1, encR_push0nR, hd]
              exact sweep_mAL_ones_pair q (encCounterHalf specL Ls) (encCounterHalf specR R)

-- Mode 3: `mCR` (`C>`, `isRight = true`)
private theorem mCR_step_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState ⟨.mCR, L, R⟩ = true)
    (hs : sys.stepMacro ⟨.mCR, L, R⟩ = some s') :
    sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm specL specR evalListCounterCfg
          modeIsRight modePfxL modePfxR ⟨.mCR, L, R⟩ s' k_step ∧
        multiStep target_tm (evalListCounterCfg ⟨.mCR, L, R⟩) k_step =
          some (evalListCounterCfg s') := by
  have hLne : L ≠ [] := L_ne_nil_of_nonacc hv rfl
  have hv' := hv
  simp only [sys, validState, Bool.and_eq_true] at hv'
  rcases hv' with ⟨⟨hL, hR⟩, hdfa⟩
  have hL10_ok : validCanonL ((.L1, 0) :: push0_1L L) = true :=
    validCanonL_cons_L1_of_not_L1 (validCanonL_push0_1L hL) (push0_1L_not_L1 L)
  have hL10_dfa : dfaIsAcc (dfaRunL .s7 ((.L1, 0) :: push0_1L L)) = true :=
    dfaIsAcc_mono_lb [1, 0] hdfa (by rw [encL_L1, list_pow_one, encL_push0_1L]; rfl) (by decide)
  cases R with
  | nil =>
      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
      have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := zero_cons_default_lb.symm
      have hprev : multiStep target_tm (encCounterHalf specL L {{2}}> default) 2 =
          some (((1 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L)) {{4}}> default) := by
        have h1 := raw_mCR_0 (encCounterHalf specL L) default
        have h2 := raw_mDR_0 ((0 : Fin 2) >> encCounterHalf specL L) default
        rw [← h0] at h1 h2; exact ms_add h1 h2
      have hms : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, []⟩) 3 =
          some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: push0_1L L, [(.R1, 0)]⟩) := by
        simp only [evalListCounterCfg, encR_nil, encL_L1, encL_push0_1L, encR_R1]
        have h3 := raw_mER_0 ((1 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L)) default
        rw [← h0] at h3; exact ms_add hprev h3
      refine ⟨validState_mk hL10_ok rfl hL10_dfa, 3, ?_, hms⟩
      obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
      have huL' := hu_cons_push huL (.L1, 0)
      rw [recLenL_L1] at huL'
      refine jblu_flip_RL rfl rfl (by decide) huL' (hu_push_top specR [(.R1, 0)] [])
        (by intro _; simp [bitLen_cons, recLenL_L1, bitLen_push0_1L, hLne]; omega)
        (by simp) (by omega) (by simp [bitLen_cons, bitLen_nil, recLenR_R1]; omega)
        (finalDir_of_E_last hprev)
  | cons r Rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R01 =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          have hdfa' : dfaIsAcc (dfaRunL .s2 (push0nL (2 * (d + 1)) L)) = true := by
            have hle : dfaLe .s2 (dfaRunBits .s2 (([0] : List (Fin 2)) ^ (2 * (d + 1)))) = true := by
              rw [show 2 * (d + 1) = 2 * d + 2 by omega, dfaRunBits_zeros]
              have : (2 * d) % 2 = 0 := by omega
              simp [this]; decide
            exact dfaIsAcc_mono_lb (([0] : List (Fin 2)) ^ (2 * (d + 1))) hdfa (encL_push0nL _ L) hle
          refine ⟨validState_mk (validCanonL_push0nL _ hL) (validCanonR_tail hR) hdfa',
            2 * (d + 1), ?_, ?_⟩
          · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0nL (2 * (d + 1)) L
            have huR := hu_pop_top specR [(.R01, d)] Rs
            rw [show stackRecordBitLen specR [(.R01, d)] = 2 * (d + 1) by simp [bitLen_cons, bitLen_nil, recLenR_R01]] at huR
            refine jblu_same_R rfl rfl (by omega) huL huR
              (Or.inr (by dsimp only; rw [bitLen_push0nL]; simp [hLne])) hpL (by omega) (by omega)
          · simp only [evalListCounterCfg, encL_push0nL, encR_R01]
            exact sweep_mCR_01 (d + 1) (encCounterHalf specL L) (encCounterHalf specR Rs)
      | R0 =>
          obtain ⟨d1, Rs2, hRsEq, hR1⟩ := validCanonR_of_R0_cons hR
          subst hRsEq
          cases d with
          | zero =>
              cases d1 with
              | zero =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hprev : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.R0, 0) :: (.R1, 0) :: Rs2⟩) 2 =
                      some (((1 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L)) {{4}}> ((1 : Fin 2) >> encCounterHalf specR Rs2)) := by
                    simp only [evalListCounterCfg, encR_R0, encR_R1]
                    exact ms_add (raw_mCR_0 _ _) (raw_mDR_0 _ _)
                  have hms : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.R0, 0) :: (.R1, 0) :: Rs2⟩) 3 =
                      some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: push0_1L L, push0_1R Rs2⟩) := by
                    have h3 := raw_mER_1 ((1 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L)) (encCounterHalf specR Rs2)
                    simpa [evalListCounterCfg, encL_L1, encL_push0_1L, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                      ms_add hprev h3
                  refine ⟨validState_mk hL10_ok (validCanonR_push0_1R (validCanonR_tail hR1)) hL10_dfa, 3, ?_, hms⟩
                  obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
                  have huL' := hu_cons_push huL (.L1, 0); rw [recLenL_L1] at huL'
                  obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0_1R Rs2
                  have huR1 := hu_cons_pop huR (.R1, 0)
                  have huR2 := hu_cons_pop huR1 (.R0, 0)
                  rw [recLenR_R0, recLenR_R1] at huR2
                  refine jblu_flip_RL rfl rfl (by decide) huL' huR2
                    (by intro _; simp [bitLen_cons, recLenL_L1, bitLen_push0_1L, hLne]; omega)
                    (by
                      intro hp
                      have hlt := hpR hp
                      have hne : Rs2 ≠ [] := by intro h; subst h; simp [bitLen_push0_1R] at hlt
                      simp [bitLen_cons, recLenL_L1, recLenR_R0, recLenR_R1, bitLen_push0_1L, bitLen_push0_1R, hLne, hne]
                      omega)
                    (by omega) (by omega) (finalDir_of_E_last hprev)
              | succ d1' =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hR1' : validCanonR ((.R1, d1') :: Rs2) = true := by
                    cases Rs2 with
                    | nil => rfl
                    | cons r₂ _ => rcases r₂ with ⟨t₂, _⟩; cases t₂ <;> simp [validCanonR] at hR1 ⊢ <;> exact hR1
                  have hprev : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.R0, 0) :: (.R1, d1' + 1) :: Rs2⟩) 2 =
                      some (((1 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L)) {{4}}>
                        ((1 : Fin 2) >> encCounterHalf specR ((.R1, d1') :: Rs2))) := by
                    simp only [evalListCounterCfg, encR_R0, encR_R1]
                    rw [show d1' + 1 + 1 = 1 + (d1' + 1) by omega, list_pow_add ([1] : List (Fin 2)) 1 (d1' + 1),
                      list_pow_one, append_assoc_lb]
                    exact ms_add (raw_mCR_0 _ _) (raw_mDR_0 _ _)
                  have hms : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.R0, 0) :: (.R1, d1' + 1) :: Rs2⟩) 3 =
                      some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: push0_1L L, push0_1R ((.R1, d1') :: Rs2)⟩) := by
                    have h3 := raw_mER_1 ((1 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L)) (encCounterHalf specR ((.R1, d1') :: Rs2))
                    simpa [evalListCounterCfg, encL_L1, encL_push0_1L, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                      ms_add hprev h3
                  refine ⟨validState_mk hL10_ok (validCanonR_push0_1R hR1') hL10_dfa, 3, ?_, hms⟩
                  obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
                  have huL' := hu_cons_push huL (.L1, 0); rw [recLenL_L1] at huL'
                  obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R1_push0_1 d1' Rs2
                  have huR' := hu_cons_pop huR (.R0, 0); rw [recLenR_R0] at huR'
                  refine jblu_flip_RL rfl rfl (by decide) huL' huR'
                    (by intro _; simp [bitLen_cons, recLenL_L1, bitLen_push0_1L, hLne]; omega)
                    (by
                      intro _
                      simp only [bitLen_cons, recLenL_L1, recLenR_R0, recLenR_R1, bitLen_push0_1L, bitLen_push0_1R, hLne]
                      simp; omega)
                    (by omega) (by omega) (finalDir_of_E_last hprev)
          | succ d' =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hprev : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.R0, d' + 1) :: (.R1, d1) :: Rs2⟩) 2 =
                  some (((1 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L)) {{4}}>
                    ((0 : Fin 2) >> encCounterHalf specR (push0nR d' ((.R1, d1) :: Rs2)))) := by
                simp only [evalListCounterCfg, encR_R0, encR_push0nR]
                rw [show d' + 1 + 2 = 3 + d' by omega, list_pow_add ([0] : List (Fin 2)) 3 d', append_assoc_lb]
                exact ms_add (raw_mCR_0 _ _) (raw_mDR_0 _ _)
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mCR, L, (.R0, d' + 1) :: (.R1, d1) :: Rs2⟩) 3 =
                  some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: push0_1L L, push1nR 1 (push0nR d' ((.R1, d1) :: Rs2))⟩) := by
                have h3 := raw_mER_0 ((1 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L))
                  (encCounterHalf specR (push0nR d' ((.R1, d1) :: Rs2)))
                simpa [evalListCounterCfg, encL_L1, encL_push0_1L, encR_push1nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                  ms_add hprev h3
              refine ⟨validState_mk hL10_ok (validCanonR_push1nR 1 (validCanonR_push0nR d' hR1)) hL10_dfa, 3, ?_, hms⟩
              obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
              have huL' := hu_cons_push huL (.L1, 0); rw [recLenL_L1] at huL'
              obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R0_shrink 1 d' d1 Rs2
              refine jblu_flip_RL rfl rfl (by decide) huL' huR
                (by intro _; simp [bitLen_cons, recLenL_L1, bitLen_push0_1L, hLne]; omega)
                (by
                  intro _
                  simp only [bitLen_cons, recLenL_L1, recLenR_R0, bitLen_push0_1L, bitLen_push1nR, bitLen_push0nR, hLne]
                  simp; omega)
                (by omega) (by omega) (finalDir_of_E_last hprev)
      | R1 =>
          have hL0_dfa : dfaIsAcc (dfaRunL .s1 (push0_1L L)) = true :=
            dfaIsAcc_mono_lb [0] hdfa (encL_push0_1L L) (by decide)
          cases d with
          | zero =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              refine ⟨validState_mk (validCanonL_push0_1L hL) (validCanonR_tail hR) hL0_dfa, 1, ?_, ?_⟩
              · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0_1L L
                have huR := hu_pop_top specR [(.R1, 0)] Rs
                rw [show stackRecordBitLen specR [(.R1, 0)] = 1 by simp [bitLen_cons, bitLen_nil, recLenR_R1]] at huR
                refine jblu_same_R rfl rfl (by decide) huL huR
                  (Or.inr (by dsimp only; rw [bitLen_push0_1L]; simp [hLne])) hpL (by omega) (by omega)
              · simp only [evalListCounterCfg, encL_push0_1L, encR_R1]
                exact raw_mCR_1 _ _
          | succ d' =>
              cases d' with
              | zero =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hR' : validCanonR ((.R1, 0) :: Rs) = true := by
                    cases Rs with
                    | nil => rfl
                    | cons r₂ _ => rcases r₂ with ⟨t₂, _⟩; cases t₂ <;> simp [validCanonR] at hR ⊢ <;> exact hR
                  refine ⟨validState_mk (validCanonL_push0_1L hL) hR' hL0_dfa, 1, ?_, ?_⟩
                  · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0_1L L
                    have huR : CounterHalfUpdate specR ((.R1, 1) :: Rs) ((.R1, 0) :: Rs) 1 0 false := by
                      refine Or.inr ⟨[], [], .R1, 1, 0, Rs, rfl, rfl, by decide, ?_, ?_, rfl⟩
                      · simp [bitLen_nil, strideR_R1, bodyLenR_R1]
                      · simp [bitLen_nil, strideR_R1, bodyLenR_R1]
                    refine jblu_same_R rfl rfl (by decide) huL huR
                      (Or.inr (by dsimp only; rw [bitLen_push0_1L]; simp [hLne])) hpL (by omega) (by omega)
                  · simp only [evalListCounterCfg, encL_push0_1L, encR_R1]
                    exact raw_mCR_1 _ _
              | succ _ => simp [sys, stepMacro] at hs

-- Shared tail helper for `mBR (.R1, 0) :: Rs` (`k0 = 1`, `z = 1`, `Lbase = push0_1L L`)
-- and `mDR (.R1, 2) :: Rs` (`k0 = 3`, `z = 3`, `Lbase = push0nL 3 L`)!
private theorem mFR_branch_nil {m : ListCounterMode} {L Lbase : List (TokL × ℕ)} {k0 r1d : ℕ}
    (hm : modeIsRight m = true) (hLbase_ok : validCanonL Lbase = true)
    (hLbase_not : ∀ d rest, Lbase ≠ (.L1, d) :: rest)
    (hLbase_len : stackRecordBitLen specL Lbase = k0 + stackRecordBitLen specL L)
    (hr1 : r1d + 1 = k0) (_hk0 : 1 ≤ k0)
    (hhu : ∃ rdL wrL pL, CounterHalfUpdate specL L Lbase rdL wrL pL ∧ rdL ≤ 2 ∧ wrL ≤ k0 + 2)
    (hdfa_br : dfaIsAcc (dfaRunL .s1 ((.L1, 1) :: Lbase)) = true)
    (hpre : multiStep target_tm (evalListCounterCfg ⟨m, L, [(.R1, r1d)]⟩) k0 =
      some (encCounterHalf specL Lbase {{5}}> default)) :
    sys.validState ⟨.mBR, (.L1, 1) :: Lbase, []⟩ = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm specL specR evalListCounterCfg
          modeIsRight modePfxL modePfxR ⟨m, L, [(.R1, r1d)]⟩ ⟨.mBR, (.L1, 1) :: Lbase, []⟩ k_step ∧
        multiStep target_tm (evalListCounterCfg ⟨m, L, [(.R1, r1d)]⟩) k_step =
          some (evalListCounterCfg ⟨.mBR, (.L1, 1) :: Lbase, []⟩) := by
  refine ⟨validState_mk (validCanonL_cons_L1_of_not_L1 hLbase_ok hLbase_not) rfl hdfa_br, k0 + 2, ?_, ?_⟩
  · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL⟩ := hhu
    have huL' := hu_cons_push huL (.L1, 1); rw [recLenL_L1] at huL'
    have huR := hu_pop_top specR [(.R1, r1d)] []
    rw [show stackRecordBitLen specR [(.R1, r1d)] = r1d + 1 by simp [bitLen_cons, bitLen_nil, recLenR_R1]] at huR
    refine jblu_same_R hm rfl (by omega) huL' huR
      (Or.inr (by simp [bitLen_cons, recLenL_L1, hLbase_len]; omega))
      (by intro _; simp [bitLen_cons, recLenL_L1, hLbase_len]; omega)
      (by omega) (by omega)
  · have h2 := raw_mFR_nil (encCounterHalf specL Lbase)
    simpa [evalListCounterCfg, encL_L1, encR_nil, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre h2

-- Mode 4: `mBR` (`B>`, `isRight = true`)
private theorem mBR_step_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState ⟨.mBR, L, R⟩ = true)
    (hs : sys.stepMacro ⟨.mBR, L, R⟩ = some s') :
    sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm specL specR evalListCounterCfg
          modeIsRight modePfxL modePfxR ⟨.mBR, L, R⟩ s' k_step ∧
        multiStep target_tm (evalListCounterCfg ⟨.mBR, L, R⟩) k_step =
          some (evalListCounterCfg s') := by
  have hLne : L ≠ [] := L_ne_nil_of_nonacc hv rfl
  have hv' := hv
  simp only [sys, validState, Bool.and_eq_true] at hv'
  rcases hv' with ⟨⟨hL, hR⟩, hdfa⟩
  have hL101_ok : validCanonL ((.L1, 0) :: push01L 1 L) = true := by
    obtain ⟨d', rest', heq⟩ := push01L_head_L01 0 L
    have hv1 := validCanonL_push01L 1 hL
    rw [heq] at hv1 ⊢; simpa [validCanonL] using hv1
  have hL101_dfa : dfaIsAcc (dfaRunL .s7 ((.L1, 0) :: push01L 1 L)) = true :=
    dfaIsAcc_mono_lb [1, 0, 1] hdfa (by rw [encL_L1, encL_push01L, list_pow_one, list_pow_one]; rfl) (by decide)
  have hL0_ok : validCanonL (push0_1L L) = true := validCanonL_push0_1L hL
  have hL0_not : ∀ d rest, push0_1L L ≠ (.L1, d) :: rest := push0_1L_not_L1 L
  have hL0_len : stackRecordBitLen specL (push0_1L L) = 1 + stackRecordBitLen specL L := by
    rw [bitLen_push0_1L]; simp [hLne]
  cases R with
  | nil =>
      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
      have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := zero_cons_default_lb.symm
      have hprev : multiStep target_tm (encCounterHalf specL L {{1}}> default) 3 =
          some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L))) {{4}}> default) := by
        have h1 := raw_mBR_0 (encCounterHalf specL L) default
        have h2 := raw_mCR_0 ((1 : Fin 2) >> encCounterHalf specL L) default
        have h3 := raw_mDR_0 ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L)) default
        rw [← h0] at h1 h2 h3; exact ms_add (ms_add h1 h2) h3
      have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, []⟩) 4 =
          some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: push01L 1 L, [(.R1, 0)]⟩) := by
        simp only [evalListCounterCfg, encR_nil, encL_L1, encL_push01L, encR_R1, list_pow_one]
        have h4 := raw_mER_0 ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L))) default
        rw [← h0] at h4; exact ms_add hprev h4
      refine ⟨validState_mk hL101_ok rfl hL101_dfa, 4, ?_, hms⟩
      have huL := hu_cons_push (hu_push01L 1 L) (.L1, 0); rw [recLenL_L1] at huL
      refine jblu_flip_RL rfl rfl (by decide) huL (hu_push_top specR [(.R1, 0)] [])
        (by simp) (by simp) (by omega)
        (by decide)
        (finalDir_of_E_last hprev)
  | cons r Rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R01 =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          have hdfa' : dfaIsAcc (dfaRunL .s1 (push01L (d + 1) L)) = true := by
            have hle : dfaLe .s1 (dfaRunBits .s1 (([0, 1] : List (Fin 2)) ^ (d + 1))) = true := by
              rw [dfaRunBits_01s]; dsimp only; decide
            exact dfaIsAcc_mono_lb (([0, 1] : List (Fin 2)) ^ (d + 1)) hdfa (encL_push01L _ L) hle
          refine ⟨validState_mk (validCanonL_push01L _ hL) (validCanonR_tail hR) hdfa',
            2 * (d + 1), ?_, ?_⟩
          · have huR := hu_pop_top specR [(.R01, d)] Rs
            rw [show stackRecordBitLen specR [(.R01, d)] = 2 * (d + 1) by simp [bitLen_cons, bitLen_nil, recLenR_R01]] at huR
            refine jblu_same_R rfl rfl (by omega) (hu_push01L (d + 1) L) huR
              (Or.inr (by dsimp only; rw [bitLen_push01L]; omega)) (by simp) (by omega) (by omega)
          · simp only [evalListCounterCfg, encL_push01L, encR_R01]
            exact sweep_mBR_01 (d + 1) (encCounterHalf specL L) (encCounterHalf specR Rs)
      | R0 =>
          obtain ⟨d1, Rs2, hRsEq, hR1⟩ := validCanonR_of_R0_cons hR
          subst hRsEq
          match d with
          | 0 =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hdfa' : dfaIsAcc (dfaRunL .s3 (push01L 1 L)) = true :=
                dfaIsAcc_mono_lb [0, 1] hdfa (by rw [encL_push01L, list_pow_one]) (by decide)
              refine ⟨validState_mk (validCanonL_push01L 1 hL) hR1 hdfa', 2, ?_, ?_⟩
              · have huR := hu_pop_top specR [(.R0, 0)] ((.R1, d1) :: Rs2)
                rw [show stackRecordBitLen specR [(.R0, 0)] = 2 by simp [bitLen_cons, bitLen_nil, recLenR_R0]] at huR
                refine jblu_same_R rfl rfl (by decide) (hu_push01L 1 L) huR
                  (Or.inr (by dsimp only; rw [bitLen_push01L]; omega)) (by simp) (by omega) (by omega)
              · simp only [evalListCounterCfg, encL_push01L, encR_R0, list_pow_one]
                exact ms_add (raw_mBR_0 _ _) (raw_mCR_0 _ _)
          | 1 =>
              cases d1 with
              | zero =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hprev : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R0, 1) :: (.R1, 0) :: Rs2⟩) 3 =
                      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L))) {{4}}> ((1 : Fin 2) >> encCounterHalf specR Rs2)) := by
                    simp only [evalListCounterCfg, encR_R0, encR_R1]
                    exact ms_add (ms_add (raw_mBR_0 _ _) (raw_mCR_0 _ _)) (raw_mDR_0 _ _)
                  have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R0, 1) :: (.R1, 0) :: Rs2⟩) 4 =
                      some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: push01L 1 L, push0_1R Rs2⟩) := by
                    have h4 := raw_mER_1 ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L))) (encCounterHalf specR Rs2)
                    simpa [evalListCounterCfg, encL_L1, encL_push01L, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                      ms_add hprev h4
                  refine ⟨validState_mk hL101_ok (validCanonR_push0_1R (validCanonR_tail hR1)) hL101_dfa, 4, ?_, hms⟩
                  have huL := hu_cons_push (hu_push01L 1 L) (.L1, 0); rw [recLenL_L1] at huL
                  obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0_1R Rs2
                  have huR1 := hu_cons_pop huR (.R1, 0)
                  have huR2 := hu_cons_pop huR1 (.R0, 1)
                  rw [recLenR_R0, recLenR_R1] at huR2
                  refine jblu_flip_RL rfl rfl (by decide) huL huR2 (by simp)
                    (by
                      intro hp
                      have hlt := hpR hp
                      have hne : Rs2 ≠ [] := by intro h; subst h; simp [bitLen_push0_1R] at hlt
                      simp [bitLen_cons, recLenL_L1, recLenR_R0, recLenR_R1, bitLen_push01L, bitLen_push0_1R, hne]
                      omega)
                    (by omega) (by omega) (finalDir_of_E_last hprev)
              | succ d1' =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hR1' : validCanonR ((.R1, d1') :: Rs2) = true := by
                    cases Rs2 with
                    | nil => rfl
                    | cons r₂ _ => rcases r₂ with ⟨t₂, _⟩; cases t₂ <;> simp [validCanonR] at hR1 ⊢ <;> exact hR1
                  have hprev : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R0, 1) :: (.R1, d1' + 1) :: Rs2⟩) 3 =
                      some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L))) {{4}}>
                        ((1 : Fin 2) >> encCounterHalf specR ((.R1, d1') :: Rs2))) := by
                    simp only [evalListCounterCfg, encR_R0, encR_R1]
                    rw [show d1' + 1 + 1 = 1 + (d1' + 1) by omega, list_pow_add ([1] : List (Fin 2)) 1 (d1' + 1),
                      list_pow_one, append_assoc_lb]
                    exact ms_add (ms_add (raw_mBR_0 _ _) (raw_mCR_0 _ _)) (raw_mDR_0 _ _)
                  have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R0, 1) :: (.R1, d1' + 1) :: Rs2⟩) 4 =
                      some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: push01L 1 L, push0_1R ((.R1, d1') :: Rs2)⟩) := by
                    have h4 := raw_mER_1 ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L)))
                      (encCounterHalf specR ((.R1, d1') :: Rs2))
                    simpa [evalListCounterCfg, encL_L1, encL_push01L, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                      ms_add hprev h4
                  refine ⟨validState_mk hL101_ok (validCanonR_push0_1R hR1') hL101_dfa, 4, ?_, hms⟩
                  have huL := hu_cons_push (hu_push01L 1 L) (.L1, 0); rw [recLenL_L1] at huL
                  obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R1_push0_1 d1' Rs2
                  have huR' := hu_cons_pop huR (.R0, 1); rw [recLenR_R0] at huR'
                  refine jblu_flip_RL rfl rfl (by decide) huL huR' (by simp)
                    (by
                      intro _
                      simp only [bitLen_cons, recLenL_L1, recLenR_R0, recLenR_R1, bitLen_push01L, bitLen_push0_1R]
                      simp; omega)
                    (by omega) (by omega) (finalDir_of_E_last hprev)
          | d' + 2 =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hprev : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R0, d' + 2) :: (.R1, d1) :: Rs2⟩) 3 =
                  some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L))) {{4}}>
                    ((0 : Fin 2) >> encCounterHalf specR (push0nR d' ((.R1, d1) :: Rs2)))) := by
                simp only [evalListCounterCfg, encR_R0, encR_push0nR]
                rw [show d' + 2 + 2 = 4 + d' by omega, list_pow_add ([0] : List (Fin 2)) 4 d', append_assoc_lb]
                exact ms_add (ms_add (raw_mBR_0 _ _) (raw_mCR_0 _ _)) (raw_mDR_0 _ _)
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R0, d' + 2) :: (.R1, d1) :: Rs2⟩) 4 =
                  some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: push01L 1 L, push1nR 1 (push0nR d' ((.R1, d1) :: Rs2))⟩) := by
                have h4 := raw_mER_0 ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specL L)))
                  (encCounterHalf specR (push0nR d' ((.R1, d1) :: Rs2)))
                simpa [evalListCounterCfg, encL_L1, encL_push01L, encR_push1nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                  ms_add hprev h4
              refine ⟨validState_mk hL101_ok (validCanonR_push1nR 1 (validCanonR_push0nR d' hR1)) hL101_dfa,
                4, ?_, hms⟩
              have huL := hu_cons_push (hu_push01L 1 L) (.L1, 0); rw [recLenL_L1] at huL
              obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R0_shrink 2 d' d1 Rs2
              refine jblu_flip_RL rfl rfl (by decide) huL huR (by simp)
                (by
                  intro _
                  simp only [bitLen_cons, recLenL_L1, recLenR_R0, bitLen_push01L, bitLen_push1nR, bitLen_push0nR]
                  simp; omega)
                (by omega) (by omega) (finalDir_of_E_last hprev)
      | R1 =>
          cases d with
          | succ _ => simp [sys, stepMacro] at hs
          | zero =>
              have hpre_raw : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: Rs⟩) 1 =
                  some (encCounterHalf specL (push0_1L L) {{5}}> encCounterHalf specR Rs) := by
                simp only [evalListCounterCfg, encL_push0_1L, encR_R1]
                exact raw_mBR_1 _ _
              cases Rs with
              | nil =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hdfa_br : dfaIsAcc (dfaRunL .s1 ((.L1, 1) :: push0_1L L)) = true :=
                    dfaIsAcc_mono_lb [1, 1, 0] hdfa (by rw [encL_L1, encL_push0_1L]; rfl) (by decide)
                  exact mFR_branch_nil rfl hL0_ok hL0_not hL0_len rfl (by decide)
                    (by obtain ⟨rd, wr, p, hu, hrd, hwr, _⟩ := hu_push0_1L L; exact ⟨rd, wr, p, hu, hrd, hwr⟩)
                    hdfa_br hpre_raw
              | cons r₂ Rs2 =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R1 => simp [validCanonR] at hR
                  | R01 =>
                      have hdfa_al : dfaIsAcc (dfaRunL .s7 (push0_1L L)) = true :=
                        dfaIsAcc_mono_lb [0] hdfa (encL_push0_1L L) (by decide)
                      cases d₂ with
                      | zero =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have h2 := raw_mFR_01 (encCounterHalf specL (push0_1L L)) (encCounterHalf specR Rs2)
                          have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R01, 0) :: Rs2⟩) 4 =
                              some (evalListCounterCfg ⟨.mAL, push0_1L L, push0nR 2 Rs2⟩) := by
                            have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R01, 0) :: Rs2⟩) 1 =
                                some (encCounterHalf specL (push0_1L L) {{5}}> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR Rs2))) := by
                              simpa [encR_R01, list_pow_one] using hpre_raw
                            simpa [evalListCounterCfg, encR_push0nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' h2
                          have hdir : GLCFinalStepDir target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R01, 0) :: Rs2⟩) 4 Dir.left := by
                            have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R01, 0) :: Rs2⟩) 1 =
                                some (encCounterHalf specL (push0_1L L) {{5}}> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR Rs2))) := by
                              simpa [encR_R01, list_pow_one] using hpre_raw
                            exact finalDir_comp hpre' (by decide) (raw_mFR_01_dir _ _)
                          refine ⟨validState_mk hL0_ok (validCanonR_push0nR 2 (validCanonR_tail (validCanonR_tail hR))) hdfa_al, 4, ?_, hms⟩
                          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0_1L L
                          obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0nR 2 Rs2
                          have huR1 := hu_cons_pop huR (.R01, 0)
                          have huR2 := hu_cons_pop huR1 (.R1, 0)
                          rw [recLenR_R01, recLenR_R1] at huR2
                          refine jblu_flip_RL rfl rfl (by decide) huL huR2 hpL
                            (by
                              intro hp
                              have hlt := hpR hp
                              have hne : Rs2 ≠ [] := by intro h; subst h; simp [bitLen_push0nR] at hlt
                              simp [bitLen_cons, recLenR_R1, recLenR_R01, hL0_len, bitLen_push0nR, hne]
                              omega)
                            (by omega) (by omega) hdir
                      | succ d2' =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hR' : validCanonR ((.R01, d2') :: Rs2) = true := by
                            have ht := validCanonR_tail hR
                            cases Rs2 with
                            | nil => rfl
                            | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [validCanonR] at ht ⊢ <;> exact ht
                          have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R01, d2' + 1) :: Rs2⟩) 1 =
                              some (encCounterHalf specL (push0_1L L) {{5}}>
                                ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR ((.R01, d2') :: Rs2)))) := by
                            have he : encCounterHalf specR ((.R01, d2' + 1) :: Rs2) =
                                (0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR ((.R01, d2') :: Rs2)) := by
                              rw [encR_R01, encR_R01, show d2' + 1 + 1 = 1 + (d2' + 1) by omega,
                                list_pow_add ([0, 1] : List (Fin 2)) 1 (d2' + 1), list_pow_one, append_assoc_lb]; rfl
                            simpa [he] using hpre_raw
                          have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R01, d2' + 1) :: Rs2⟩) 4 =
                              some (evalListCounterCfg ⟨.mAL, push0_1L L, push0nR 2 ((.R01, d2') :: Rs2)⟩) := by
                            simpa [evalListCounterCfg, encR_push0nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_01 _ _)
                          have hdir := finalDir_comp hpre' (by decide) (raw_mFR_01_dir _ _)
                          refine ⟨validState_mk hL0_ok (validCanonR_push0nR 2 hR') hdfa_al, 4, ?_, hms⟩
                          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0_1L L
                          obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R01_push0n2 d2' Rs2
                          have huR' := hu_cons_pop huR (.R1, 0); rw [recLenR_R1] at huR'
                          refine jblu_flip_RL rfl rfl (by decide) huL huR' hpL
                            (by
                              intro _
                              simp only [bitLen_cons, recLenR_R1, recLenR_R01, hL0_len, bitLen_push0nR]
                              simp; omega)
                            (by omega) (by omega) hdir
                  | R0 =>
                      obtain ⟨d3, Rs3, hRs2Eq, hR3⟩ := validCanonR_of_R0_cons (validCanonR_tail hR)
                      subst hRs2Eq
                      match d₂ with
                      | 0 =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hdfa' : dfaIsAcc (dfaRunL .s1 ((.L1, 1) :: push0_1L L)) = true :=
                            dfaIsAcc_mono_lb [1, 1, 0] hdfa (by rw [encL_L1, encL_push0_1L]; rfl) (by decide)
                          refine ⟨validState_mk (validCanonL_cons_L1_of_not_L1 hL0_ok hL0_not) hR3 hdfa', 3, ?_, ?_⟩
                          · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
                            have huL' := hu_cons_push huL (.L1, 1); rw [recLenL_L1] at huL'
                            have huR := hu_pop_top specR [(.R1, 0), (.R0, 0)] ((.R1, d3) :: Rs3)
                            rw [show stackRecordBitLen specR [(.R1, 0), (.R0, 0)] = 3 by simp [bitLen_cons, bitLen_nil, recLenR_R1, recLenR_R0]] at huR
                            refine jblu_same_R rfl rfl (by decide) huL' huR
                              (Or.inr (by simp [bitLen_cons, recLenL_L1, hL0_len]; omega))
                              (by intro _; simp [bitLen_cons, recLenL_L1, hL0_len]; omega)
                              (by omega) (by omega)
                          · have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, 0) :: (.R1, d3) :: Rs3⟩) 1 =
                                some (encCounterHalf specL (push0_1L L) {{5}}>
                                  ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR ((.R1, d3) :: Rs3)))) := by
                              simpa [encR_R0, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                            simpa [evalListCounterCfg, encL_L1, encL_push0_1L, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_00 _ _)
                      | 1 =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hdfa' : dfaIsAcc (dfaRunL .s2 ((.L1, 2) :: push0_1L L)) = true :=
                            dfaIsAcc_mono_lb [1, 1, 1, 0] hdfa (by rw [encL_L1, encL_push0_1L]; rfl) (by decide)
                          refine ⟨validState_mk (validCanonL_cons_L1_of_not_L1 hL0_ok hL0_not) hR3 hdfa', 4, ?_, ?_⟩
                          · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
                            have huL' := hu_cons_push huL (.L1, 2); rw [recLenL_L1] at huL'
                            have huR := hu_pop_top specR [(.R1, 0), (.R0, 1)] ((.R1, d3) :: Rs3)
                            rw [show stackRecordBitLen specR [(.R1, 0), (.R0, 1)] = 4 by simp [bitLen_cons, bitLen_nil, recLenR_R1, recLenR_R0]] at huR
                            refine jblu_same_R rfl rfl (by decide) huL' huR
                              (Or.inr (by simp [bitLen_cons, recLenL_L1, hL0_len]; omega))
                              (by intro _; simp [bitLen_cons, recLenL_L1, hL0_len]; omega)
                              (by omega) (by omega)
                          · have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, 1) :: (.R1, d3) :: Rs3⟩) 1 =
                                some (encCounterHalf specL (push0_1L L) {{5}}>
                                  ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR ((.R1, d3) :: Rs3))))) := by
                              simpa [encR_R0, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                            simpa [evalListCounterCfg, encL_L1, encL_push0_1L, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_000 _ _)
                      | 2 =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hdfa' : dfaIsAcc (dfaRunL .s3 ((.L01, 0) :: (.L1, 1) :: push0_1L L)) = true :=
                            dfaIsAcc_mono_lb [0, 1, 1, 1, 0] hdfa (by rw [encL_L01, encL_L1, encL_push0_1L]; rfl) (by decide)
                          refine ⟨validState_mk (validCanonL_cons_01_1_of_not_L1 hL0_ok hL0_not) hR3 hdfa', 5, ?_, ?_⟩
                          · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
                            have huL1 := hu_cons_push huL (.L1, 1)
                            have huL2 := hu_cons_push huL1 (.L01, 0)
                            rw [recLenL_L1, recLenL_L01] at huL2
                            have huR := hu_pop_top specR [(.R1, 0), (.R0, 2)] ((.R1, d3) :: Rs3)
                            rw [show stackRecordBitLen specR [(.R1, 0), (.R0, 2)] = 5 by simp [bitLen_cons, bitLen_nil, recLenR_R1, recLenR_R0]] at huR
                            refine jblu_same_R rfl rfl (by decide) huL2 huR
                              (Or.inr (by simp [bitLen_cons, recLenL_L01, recLenL_L1, hL0_len]; omega))
                              (by intro _; simp [bitLen_cons, recLenL_L01, recLenL_L1, hL0_len]; omega)
                              (by omega) (by omega)
                          · have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, 2) :: (.R1, d3) :: Rs3⟩) 1 =
                                some (encCounterHalf specL (push0_1L L) {{5}}>
                                  ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR ((.R1, d3) :: Rs3)))))) := by
                              simpa [encR_R0, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                            simpa [evalListCounterCfg, encL_L01, encL_L1, encL_push0_1L, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_0000 _ _)
                      | 3 =>
                          have hdfa' : dfaIsAcc (dfaRunL .s7 ((.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0_1L L)) = true :=
                            dfaIsAcc_mono_lb [1, 0, 1, 1, 1, 0] hdfa
                              (by rw [encL_L1, encL_L01, encL_L1, encL_push0_1L]; rfl) (by decide)
                          have hLok' := validCanonL_cons_1_01_1_of_not_L1 (k := 1) hL0_ok hL0_not
                          cases d3 with
                          | zero =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, 3) :: (.R1, 0) :: Rs3⟩) 1 =
                                  some (encCounterHalf specL (push0_1L L) {{5}}>
                                    ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR Rs3))))))) := by
                                simpa [encR_R0, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                              have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, 3) :: (.R1, 0) :: Rs3⟩) 7 =
                                  some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0_1L L, push0_1R Rs3⟩) := by
                                simpa [evalListCounterCfg, encL_L1, encL_L01, encL_push0_1L, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                                  ms_add hpre' (raw_mFR_000001 _ _)
                              have hdir := finalDir_comp hpre' (by decide) (raw_mFR_000001_dir _ _)
                              refine ⟨validState_mk hLok' (validCanonR_push0_1R (validCanonR_tail hR3)) hdfa', 7, ?_, hms⟩
                              obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
                              have huL1 := hu_cons_push (hu_cons_push (hu_cons_push huL (.L1, 1)) (.L01, 0)) (.L1, 0)
                              simp only [recLenL_L1, recLenL_L01] at huL1
                              obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0_1R Rs3
                              have huR1 := hu_cons_pop (hu_cons_pop (hu_cons_pop huR (.R1, 0)) (.R0, 3)) (.R1, 0)
                              simp only [recLenR_R1, recLenR_R0] at huR1
                              refine jblu_flip_RL rfl rfl (by decide) huL1 huR1
                                (by intro _; simp [bitLen_cons, recLenL_L1, recLenL_L01, hL0_len]; omega)
                                (by
                                  intro hp
                                  have hlt := hpR hp
                                  have hne : Rs3 ≠ [] := by intro h; subst h; simp [bitLen_push0_1R] at hlt
                                  simp [bitLen_cons, recLenL_L1, recLenL_L01, recLenR_R1, recLenR_R0, hL0_len, bitLen_push0_1R, hne]
                                  omega)
                                (by omega) (by omega) hdir
                          | succ d3' =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              have hR3' : validCanonR ((.R1, d3') :: Rs3) = true := by
                                cases Rs3 with
                                | nil => rfl
                                | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [validCanonR] at hR3 ⊢ <;> exact hR3
                              have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, 3) :: (.R1, d3' + 1) :: Rs3⟩) 1 =
                                  some (encCounterHalf specL (push0_1L L) {{5}}>
                                    ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR ((.R1, d3') :: Rs3)))))))) := by
                                have he : encCounterHalf specR ((.R1, d3' + 1) :: Rs3) =
                                    (1 : Fin 2) >> encCounterHalf specR ((.R1, d3') :: Rs3) := by
                                  rw [encR_R1, encR_R1, show d3' + 1 + 1 = 1 + (d3' + 1) by omega,
                                    list_pow_add ([1] : List (Fin 2)) 1 (d3' + 1), list_pow_one, append_assoc_lb]; rfl
                                simpa [encR_R0, he, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                              have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, 3) :: (.R1, d3' + 1) :: Rs3⟩) 7 =
                                  some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0_1L L, push0_1R ((.R1, d3') :: Rs3)⟩) := by
                                simpa [evalListCounterCfg, encL_L1, encL_L01, encL_push0_1L, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                                  ms_add hpre' (raw_mFR_000001 _ _)
                              have hdir := finalDir_comp hpre' (by decide) (raw_mFR_000001_dir _ _)
                              refine ⟨validState_mk hLok' (validCanonR_push0_1R hR3') hdfa', 7, ?_, hms⟩
                              obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
                              have huL1 := hu_cons_push (hu_cons_push (hu_cons_push huL (.L1, 1)) (.L01, 0)) (.L1, 0)
                              simp only [recLenL_L1, recLenL_L01] at huL1
                              obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R1_push0_1 d3' Rs3
                              have huR1 := hu_cons_pop (hu_cons_pop huR (.R0, 3)) (.R1, 0)
                              simp only [recLenR_R0, recLenR_R1] at huR1
                              refine jblu_flip_RL rfl rfl (by decide) huL1 huR1
                                (by intro _; simp [bitLen_cons, recLenL_L1, recLenL_L01, hL0_len]; omega)
                                (by
                                  intro _
                                  simp only [bitLen_cons, recLenL_L1, recLenL_L01, recLenR_R1, recLenR_R0, hL0_len, bitLen_push0_1R]
                                  simp; omega)
                                (by omega) (by omega) hdir
                      | d2' + 4 =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hdfa' : dfaIsAcc (dfaRunL .s7 ((.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0_1L L)) = true :=
                            dfaIsAcc_mono_lb [1, 0, 1, 1, 1, 0] hdfa
                              (by rw [encL_L1, encL_L01, encL_L1, encL_push0_1L]; rfl) (by decide)
                          have hLok' := validCanonL_cons_1_01_1_of_not_L1 (k := 1) hL0_ok hL0_not
                          have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, d2' + 4) :: (.R1, d3) :: Rs3⟩) 1 =
                              some (encCounterHalf specL (push0_1L L) {{5}}>
                                ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR (push0nR d2' ((.R1, d3) :: Rs3))))))))) := by
                            have he : encCounterHalf specR ((.R0, d2' + 4) :: (.R1, d3) :: Rs3) =
                                (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR (push0nR d2' ((.R1, d3) :: Rs3))))))) := by
                              rw [encR_R0, encR_push0nR, show d2' + 4 + 2 = 6 + d2' by omega,
                                list_pow_add ([0] : List (Fin 2)) 6 d2', append_assoc_lb]; rfl
                            simpa [he] using hpre_raw
                          have hms : multiStep target_tm (evalListCounterCfg ⟨.mBR, L, (.R1, 0) :: (.R0, d2' + 4) :: (.R1, d3) :: Rs3⟩) 7 =
                              some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0_1L L,
                                push1nR 1 (push0nR d2' ((.R1, d3) :: Rs3))⟩) := by
                            simpa [evalListCounterCfg, encL_L1, encL_L01, encL_push0_1L, encR_push1nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                              ms_add hpre' (raw_mFR_000000 _ _)
                          have hdir := finalDir_comp hpre' (by decide) (raw_mFR_000000_dir _ _)
                          refine ⟨validState_mk hLok' (validCanonR_push1nR 1 (validCanonR_push0nR d2' hR3)) hdfa', 7, ?_, hms⟩
                          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0_1L L
                          have huL1 := hu_cons_push (hu_cons_push (hu_cons_push huL (.L1, 1)) (.L01, 0)) (.L1, 0)
                          simp only [recLenL_L1, recLenL_L01] at huL1
                          obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R0_shrink 4 d2' d3 Rs3
                          have huR1 := hu_cons_pop huR (.R1, 0); rw [recLenR_R1] at huR1
                          refine jblu_flip_RL rfl rfl (by decide) huL1 huR1
                            (by intro _; simp [bitLen_cons, recLenL_L1, recLenL_L01, hL0_len]; omega)
                            (by
                              intro _
                              simp only [bitLen_cons, recLenL_L1, recLenL_L01, recLenR_R1, recLenR_R0, hL0_len, bitLen_push1nR, bitLen_push0nR]
                              simp; omega)
                            (by omega) (by omega) hdir

-- Mode 5: `mDR` (`D>`, `isRight = true`)
private theorem mDR_step_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GLCState ListCounterMode TokL TokR)
    (hv : sys.validState ⟨.mDR, L, R⟩ = true)
    (hs : sys.stepMacro ⟨.mDR, L, R⟩ = some s') :
    sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm specL specR evalListCounterCfg
          modeIsRight modePfxL modePfxR ⟨.mDR, L, R⟩ s' k_step ∧
        multiStep target_tm (evalListCounterCfg ⟨.mDR, L, R⟩) k_step =
          some (evalListCounterCfg s') := by
  have hLne : L ≠ [] := L_ne_nil_of_nonacc hv rfl
  have hv' := hv
  simp only [sys, validState, Bool.and_eq_true] at hv'
  rcases hv' with ⟨⟨hL, hR⟩, hdfa⟩
  have hL1_ok : validCanonL (push1nL 1 L) = true := validCanonL_push1nL 1 hL
  have hL1_dfa : dfaIsAcc (dfaRunL .s7 (push1nL 1 L)) = true :=
    dfaIsAcc_mono_lb [1] hdfa (by rw [encL_push1nL, list_pow_one]) (by decide)
  cases R with
  | nil =>
      simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
      have h0 : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> default := zero_cons_default_lb.symm
      have hprev : multiStep target_tm (encCounterHalf specL L {{3}}> default) 1 =
          some (((1 : Fin 2) >> encCounterHalf specL L) {{4}}> default) := by
        have h1 := raw_mDR_0 (encCounterHalf specL L) default
        rw [← h0] at h1; exact h1
      have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, []⟩) 2 =
          some (evalListCounterCfg ⟨.mAL, push1nL 1 L, [(.R1, 0)]⟩) := by
        simp only [evalListCounterCfg, encR_nil, encL_push1nL, encR_R1, list_pow_one]
        have h2 := raw_mER_0 ((1 : Fin 2) >> encCounterHalf specL L) default
        rw [← h0] at h2; exact ms_add hprev h2
      refine ⟨validState_mk hL1_ok rfl hL1_dfa, 2, ?_, hms⟩
      refine jblu_flip_RL rfl rfl (by decide) (hu_push1nL 1 L) (hu_push_top specR [(.R1, 0)] [])
        (by simp) (by simp) (by decide)
        (by decide) (finalDir_of_E_last hprev)
  | cons r Rs =>
      rcases r with ⟨t, d⟩
      cases t with
      | R01 =>
          cases d with
          | zero =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hprev : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R01, 0) :: Rs⟩) 1 =
                  some (((1 : Fin 2) >> encCounterHalf specL L) {{4}}> ((1 : Fin 2) >> encCounterHalf specR Rs)) := by
                simp only [evalListCounterCfg, encR_R01]
                exact raw_mDR_0 _ _
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R01, 0) :: Rs⟩) 2 =
                  some (evalListCounterCfg ⟨.mAL, push1nL 1 L, push0_1R Rs⟩) := by
                simpa [evalListCounterCfg, encL_push1nL, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                  ms_add hprev (raw_mER_1 _ _)
              refine ⟨validState_mk hL1_ok (validCanonR_push0_1R (validCanonR_tail hR)) hL1_dfa, 2, ?_, hms⟩
              obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0_1R Rs
              have huR' := hu_cons_pop huR (.R01, 0); rw [recLenR_R01] at huR'
              refine jblu_flip_RL rfl rfl (by decide) (hu_push1nL 1 L) huR' (by simp)
                (by
                  intro hp
                  have hlt := hpR hp
                  have hne : Rs ≠ [] := by intro h; subst h; simp [bitLen_push0_1R] at hlt
                  simp [bitLen_cons, recLenR_R01, bitLen_push1nL, bitLen_push0_1R, hne]
                  omega)
                (by omega) (by omega) (finalDir_of_E_last hprev)
          | succ d' =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hR' : validCanonR ((.R01, d') :: Rs) = true := by
                cases Rs with
                | nil => rfl
                | cons r₂ _ => rcases r₂ with ⟨t₂, _⟩; cases t₂ <;> simp [validCanonR] at hR ⊢ <;> exact hR
              have hprev : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R01, d' + 1) :: Rs⟩) 1 =
                  some (((1 : Fin 2) >> encCounterHalf specL L) {{4}}>
                    ((1 : Fin 2) >> encCounterHalf specR ((.R01, d') :: Rs))) := by
                simp only [evalListCounterCfg, encR_R01]
                rw [show d' + 1 + 1 = 1 + (d' + 1) by omega,
                  list_pow_add ([0, 1] : List (Fin 2)) 1 (d' + 1), list_pow_one, append_assoc_lb]
                exact raw_mDR_0 _ _
              have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R01, d' + 1) :: Rs⟩) 2 =
                  some (evalListCounterCfg ⟨.mAL, push1nL 1 L, push0_1R ((.R01, d') :: Rs)⟩) := by
                simpa [evalListCounterCfg, encL_push1nL, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                  ms_add hprev (raw_mER_1 _ _)
              refine ⟨validState_mk hL1_ok (validCanonR_push0_1R hR') hL1_dfa, 2, ?_, hms⟩
              obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R01_push0_1 d' Rs
              refine jblu_flip_RL rfl rfl (by decide) (hu_push1nL 1 L) huR (by simp)
                (by
                  intro _
                  simp only [bitLen_cons, recLenR_R01, bitLen_push1nL, bitLen_push0_1R]
                  simp; omega)
                (by omega) (by omega) (finalDir_of_E_last hprev)
      | R0 =>
          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
          obtain ⟨d1, Rs2, hRsEq, hR1⟩ := validCanonR_of_R0_cons hR
          subst hRsEq
          have hprev : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R0, d) :: (.R1, d1) :: Rs2⟩) 1 =
              some (((1 : Fin 2) >> encCounterHalf specL L) {{4}}>
                ((0 : Fin 2) >> encCounterHalf specR (push0nR d ((.R1, d1) :: Rs2)))) := by
            simp only [evalListCounterCfg, encR_R0, encR_push0nR]
            rw [show d + 2 = 2 + d by omega, list_pow_add ([0] : List (Fin 2)) 2 d, append_assoc_lb]
            exact raw_mDR_0 _ _
          have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R0, d) :: (.R1, d1) :: Rs2⟩) 2 =
              some (evalListCounterCfg ⟨.mAL, push1nL 1 L, push1nR 1 (push0nR d ((.R1, d1) :: Rs2))⟩) := by
            simpa [evalListCounterCfg, encL_push1nL, encR_push1nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using
              ms_add hprev (raw_mER_0 _ _)
          refine ⟨validState_mk hL1_ok (validCanonR_push1nR 1 (validCanonR_push0nR d hR1)) hL1_dfa, 2, ?_, hms⟩
          have huR_raw := hu_active_R0_shrink 0 d d1 Rs2
          simp only [Nat.add_zero] at huR_raw
          obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := huR_raw
          refine jblu_flip_RL rfl rfl (by decide) (hu_push1nL 1 L) huR (by simp)
            (by
              intro _
              simp only [bitLen_cons, recLenR_R0, bitLen_push1nL, bitLen_push1nR, bitLen_push0nR]
              simp; omega)
            (by omega) (by omega) (finalDir_of_E_last hprev)
      | R1 =>
          match d with
          | 0 =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hdfa' : dfaIsAcc (dfaRunL .s2 (push0_1L L)) = true :=
                dfaIsAcc_mono_lb [0] hdfa (encL_push0_1L L) (by decide)
              refine ⟨validState_mk (validCanonL_push0_1L hL) (validCanonR_tail hR) hdfa', 1, ?_, ?_⟩
              · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0_1L L
                have huR := hu_pop_top specR [(.R1, 0)] Rs
                rw [show stackRecordBitLen specR [(.R1, 0)] = 1 by simp [bitLen_cons, bitLen_nil, recLenR_R1]] at huR
                refine jblu_same_R rfl rfl (by decide) huL huR
                  (Or.inr (by dsimp only; rw [bitLen_push0_1L]; simp [hLne])) hpL (by omega) (by omega)
              · simp only [evalListCounterCfg, encL_push0_1L, encR_R1]
                exact raw_mDR_1 _ _
          | 1 =>
              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
              have hdfa' : dfaIsAcc (dfaRunL .s2 (push0_1L L)) = true :=
                dfaIsAcc_mono_lb [0] hdfa (encL_push0_1L L) (by decide)
              have hR' : validCanonR ((.R1, 0) :: Rs) = true := by
                cases Rs with
                | nil => rfl
                | cons r₂ _ => rcases r₂ with ⟨t₂, _⟩; cases t₂ <;> simp [validCanonR] at hR ⊢ <;> exact hR
              refine ⟨validState_mk (validCanonL_push0_1L hL) hR' hdfa', 1, ?_, ?_⟩
              · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0_1L L
                have huR : CounterHalfUpdate specR ((.R1, 1) :: Rs) ((.R1, 0) :: Rs) 1 0 false := by
                  refine Or.inr ⟨[], [], .R1, 1, 0, Rs, rfl, rfl, by decide, ?_, ?_, rfl⟩
                  · simp [bitLen_nil, strideR_R1, bodyLenR_R1]
                  · simp [bitLen_nil, strideR_R1, bodyLenR_R1]
                refine jblu_same_R rfl rfl (by decide) huL huR
                  (Or.inr (by dsimp only; rw [bitLen_push0_1L]; simp [hLne])) hpL (by omega) (by omega)
              · simp only [evalListCounterCfg, encL_push0_1L, encR_R1]
                exact raw_mDR_1 _ _
          | 2 =>
              have hL3_ok : validCanonL (push0nL 3 L) = true := validCanonL_push0nL 3 hL
              have hL3_not : ∀ d0 rest0, push0nL 3 L ≠ (.L1, d0) :: rest0 := push0nL_succ_not_L1 2 L
              have hL3_len : stackRecordBitLen specL (push0nL 3 L) = 3 + stackRecordBitLen specL L := by
                rw [bitLen_push0nL]; simp [hLne]
              have hpre_raw : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: Rs⟩) 3 =
                  some (encCounterHalf specL (push0nL 3 L) {{5}}> encCounterHalf specR Rs) := by
                simp only [evalListCounterCfg, encL_push0nL, encR_R1]
                exact ms_add (ms_add (raw_mDR_1 _ _) (raw_mCR_1 _ _)) (raw_mBR_1 _ _)
              cases Rs with
              | nil =>
                  simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                  have hdfa_br : dfaIsAcc (dfaRunL .s1 ((.L1, 1) :: push0nL 3 L)) = true :=
                    dfaIsAcc_mono_lb [1, 1, 0, 0, 0] hdfa (by rw [encL_L1, encL_push0nL]; rfl) (by decide)
                  exact mFR_branch_nil rfl hL3_ok hL3_not hL3_len rfl (by decide)
                    (by obtain ⟨rd, wr, p, hu, hrd, hwr, _⟩ := hu_push0nL 3 L; exact ⟨rd, wr, p, hu, hrd, hwr⟩)
                    hdfa_br hpre_raw
              | cons r₂ Rs2 =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R1 => simp [validCanonR] at hR
                  | R01 =>
                      have hdfa_al : dfaIsAcc (dfaRunL .s7 (push0nL 3 L)) = true :=
                        dfaIsAcc_mono_lb [0, 0, 0] hdfa (by rw [encL_push0nL]; rfl) (by decide)
                      cases d₂ with
                      | zero =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R01, 0) :: Rs2⟩) 3 =
                              some (encCounterHalf specL (push0nL 3 L) {{5}}> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR Rs2))) := by
                            simpa [encR_R01, list_pow_one] using hpre_raw
                          have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R01, 0) :: Rs2⟩) 6 =
                              some (evalListCounterCfg ⟨.mAL, push0nL 3 L, push0nR 2 Rs2⟩) := by
                            simpa [evalListCounterCfg, encR_push0nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_01 _ _)
                          have hdir := finalDir_comp hpre' (by decide) (raw_mFR_01_dir _ _)
                          refine ⟨validState_mk hL3_ok (validCanonR_push0nR 2 (validCanonR_tail (validCanonR_tail hR))) hdfa_al, 6, ?_, hms⟩
                          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0nL 3 L
                          obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0nR 2 Rs2
                          have huR1 := hu_cons_pop (hu_cons_pop huR (.R01, 0)) (.R1, 2)
                          rw [recLenR_R01, recLenR_R1] at huR1
                          refine jblu_flip_RL rfl rfl (by decide) huL huR1 hpL
                            (by
                              intro hp
                              have hlt := hpR hp
                              have hne : Rs2 ≠ [] := by intro h; subst h; simp [bitLen_push0nR] at hlt
                              simp [bitLen_cons, recLenR_R1, recLenR_R01, hL3_len, bitLen_push0nR, hne]
                              omega)
                            (by omega) (by omega) hdir
                      | succ d2' =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hR' : validCanonR ((.R01, d2') :: Rs2) = true := by
                            have ht := validCanonR_tail hR
                            cases Rs2 with
                            | nil => rfl
                            | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [validCanonR] at ht ⊢ <;> exact ht
                          have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R01, d2' + 1) :: Rs2⟩) 3 =
                              some (encCounterHalf specL (push0nL 3 L) {{5}}>
                                ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR ((.R01, d2') :: Rs2)))) := by
                            have he : encCounterHalf specR ((.R01, d2' + 1) :: Rs2) =
                                (0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR ((.R01, d2') :: Rs2)) := by
                              rw [encR_R01, encR_R01, show d2' + 1 + 1 = 1 + (d2' + 1) by omega,
                                list_pow_add ([0, 1] : List (Fin 2)) 1 (d2' + 1), list_pow_one, append_assoc_lb]; rfl
                            simpa [he] using hpre_raw
                          have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R01, d2' + 1) :: Rs2⟩) 6 =
                              some (evalListCounterCfg ⟨.mAL, push0nL 3 L, push0nR 2 ((.R01, d2') :: Rs2)⟩) := by
                            simpa [evalListCounterCfg, encR_push0nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_01 _ _)
                          have hdir := finalDir_comp hpre' (by decide) (raw_mFR_01_dir _ _)
                          refine ⟨validState_mk hL3_ok (validCanonR_push0nR 2 hR') hdfa_al, 6, ?_, hms⟩
                          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, hpL⟩ := hu_push0nL 3 L
                          obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R01_push0n2 d2' Rs2
                          have huR' := hu_cons_pop huR (.R1, 2); rw [recLenR_R1] at huR'
                          refine jblu_flip_RL rfl rfl (by decide) huL huR' hpL
                            (by
                              intro _
                              simp only [bitLen_cons, recLenR_R1, recLenR_R01, hL3_len, bitLen_push0nR]
                              simp; omega)
                            (by omega) (by omega) hdir
                  | R0 =>
                      obtain ⟨d3, Rs3, hRs2Eq, hR3⟩ := validCanonR_of_R0_cons (validCanonR_tail hR)
                      subst hRs2Eq
                      match d₂ with
                      | 0 =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hdfa' : dfaIsAcc (dfaRunL .s1 ((.L1, 1) :: push0nL 3 L)) = true :=
                            dfaIsAcc_mono_lb [1, 1, 0, 0, 0] hdfa (by rw [encL_L1, encL_push0nL]; rfl) (by decide)
                          refine ⟨validState_mk (validCanonL_cons_L1_of_not_L1 hL3_ok hL3_not) hR3 hdfa', 5, ?_, ?_⟩
                          · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0nL 3 L
                            have huL' := hu_cons_push huL (.L1, 1); rw [recLenL_L1] at huL'
                            have huR := hu_pop_top specR [(.R1, 2), (.R0, 0)] ((.R1, d3) :: Rs3)
                            rw [show stackRecordBitLen specR [(.R1, 2), (.R0, 0)] = 5 by simp [bitLen_cons, bitLen_nil, recLenR_R1, recLenR_R0]] at huR
                            refine jblu_same_R rfl rfl (by decide) huL' huR
                              (Or.inr (by simp [bitLen_cons, recLenL_L1, hL3_len]; omega))
                              (by intro _; simp [bitLen_cons, recLenL_L1, hL3_len]; omega)
                              (by omega) (by omega)
                          · have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, 0) :: (.R1, d3) :: Rs3⟩) 3 =
                                some (encCounterHalf specL (push0nL 3 L) {{5}}>
                                  ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR ((.R1, d3) :: Rs3)))) := by
                              simpa [encR_R0, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                            simpa [evalListCounterCfg, encL_L1, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_00 _ _)
                      | 1 =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hdfa' : dfaIsAcc (dfaRunL .s2 ((.L1, 2) :: push0nL 3 L)) = true :=
                            dfaIsAcc_mono_lb [1, 1, 1, 0, 0, 0] hdfa (by rw [encL_L1, encL_push0nL]; rfl) (by decide)
                          refine ⟨validState_mk (validCanonL_cons_L1_of_not_L1 hL3_ok hL3_not) hR3 hdfa', 6, ?_, ?_⟩
                          · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0nL 3 L
                            have huL' := hu_cons_push huL (.L1, 2); rw [recLenL_L1] at huL'
                            have huR := hu_pop_top specR [(.R1, 2), (.R0, 1)] ((.R1, d3) :: Rs3)
                            rw [show stackRecordBitLen specR [(.R1, 2), (.R0, 1)] = 6 by simp [bitLen_cons, bitLen_nil, recLenR_R1, recLenR_R0]] at huR
                            refine jblu_same_R rfl rfl (by decide) huL' huR
                              (Or.inr (by simp [bitLen_cons, recLenL_L1, hL3_len]; omega))
                              (by intro _; simp [bitLen_cons, recLenL_L1, hL3_len]; omega)
                              (by omega) (by omega)
                          · have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, 1) :: (.R1, d3) :: Rs3⟩) 3 =
                                some (encCounterHalf specL (push0nL 3 L) {{5}}>
                                  ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR ((.R1, d3) :: Rs3))))) := by
                              simpa [encR_R0, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                            simpa [evalListCounterCfg, encL_L1, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_000 _ _)
                      | 2 =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hdfa' : dfaIsAcc (dfaRunL .s3 ((.L01, 0) :: (.L1, 1) :: push0nL 3 L)) = true :=
                            dfaIsAcc_mono_lb [0, 1, 1, 1, 0, 0, 0] hdfa (by rw [encL_L01, encL_L1, encL_push0nL]; rfl) (by decide)
                          refine ⟨validState_mk (validCanonL_cons_01_1_of_not_L1 hL3_ok hL3_not) hR3 hdfa', 7, ?_, ?_⟩
                          · obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0nL 3 L
                            have huL1 := hu_cons_push (hu_cons_push huL (.L1, 1)) (.L01, 0)
                            simp only [recLenL_L1, recLenL_L01] at huL1
                            have huR := hu_pop_top specR [(.R1, 2), (.R0, 2)] ((.R1, d3) :: Rs3)
                            rw [show stackRecordBitLen specR [(.R1, 2), (.R0, 2)] = 7 by simp [bitLen_cons, bitLen_nil, recLenR_R1, recLenR_R0]] at huR
                            refine jblu_same_R rfl rfl (by decide) huL1 huR
                              (Or.inr (by simp [bitLen_cons, recLenL_L01, recLenL_L1, hL3_len]; omega))
                              (by intro _; simp [bitLen_cons, recLenL_L01, recLenL_L1, hL3_len]; omega)
                              (by omega) (by omega)
                          · have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, 2) :: (.R1, d3) :: Rs3⟩) 3 =
                                some (encCounterHalf specL (push0nL 3 L) {{5}}>
                                  ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR ((.R1, d3) :: Rs3)))))) := by
                              simpa [encR_R0, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                            simpa [evalListCounterCfg, encL_L01, encL_L1, list_pow_succ_left, list_pow_zero, ListBlank.append] using ms_add hpre' (raw_mFR_0000 _ _)
                      | 3 =>
                          have hdfa' : dfaIsAcc (dfaRunL .s7 ((.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0nL 3 L)) = true :=
                            dfaIsAcc_mono_lb [1, 0, 1, 1, 1, 0, 0, 0] hdfa
                              (by rw [encL_L1, encL_L01, encL_L1, encL_push0nL]; rfl) (by decide)
                          have hLok' := validCanonL_cons_1_01_1_of_not_L1 (k := 1) hL3_ok hL3_not
                          cases d3 with
                          | zero =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, 3) :: (.R1, 0) :: Rs3⟩) 3 =
                                  some (encCounterHalf specL (push0nL 3 L) {{5}}>
                                    ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR Rs3))))))) := by
                                simpa [encR_R0, encR_R1, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                              have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, 3) :: (.R1, 0) :: Rs3⟩) 9 =
                                  some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0nL 3 L, push0_1R Rs3⟩) := by
                                simpa [evalListCounterCfg, encL_L1, encL_L01, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                                  ms_add hpre' (raw_mFR_000001 _ _)
                              have hdir := finalDir_comp hpre' (by decide) (raw_mFR_000001_dir _ _)
                              refine ⟨validState_mk hLok' (validCanonR_push0_1R (validCanonR_tail hR3)) hdfa', 9, ?_, hms⟩
                              obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0nL 3 L
                              have huL1 := hu_cons_push (hu_cons_push (hu_cons_push huL (.L1, 1)) (.L01, 0)) (.L1, 0)
                              simp only [recLenL_L1, recLenL_L01] at huL1
                              obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := hu_push0_1R Rs3
                              have huR1 := hu_cons_pop (hu_cons_pop (hu_cons_pop huR (.R1, 0)) (.R0, 3)) (.R1, 2)
                              simp only [recLenR_R1, recLenR_R0] at huR1
                              refine jblu_flip_RL rfl rfl (by decide) huL1 huR1
                                (by intro _; simp [bitLen_cons, recLenL_L1, recLenL_L01, hL3_len]; omega)
                                (by
                                  intro hp
                                  have hlt := hpR hp
                                  have hne : Rs3 ≠ [] := by intro h; subst h; simp [bitLen_push0_1R] at hlt
                                  simp [bitLen_cons, recLenL_L1, recLenL_L01, recLenR_R1, recLenR_R0, hL3_len, bitLen_push0_1R, hne]
                                  omega)
                                (by omega) (by omega) hdir
                          | succ d3' =>
                              simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                              have hR3' : validCanonR ((.R1, d3') :: Rs3) = true := by
                                cases Rs3 with
                                | nil => rfl
                                | cons r₃ _ => rcases r₃ with ⟨t₃, _⟩; cases t₃ <;> simp [validCanonR] at hR3 ⊢ <;> exact hR3
                              have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, 3) :: (.R1, d3' + 1) :: Rs3⟩) 3 =
                                  some (encCounterHalf specL (push0nL 3 L) {{5}}>
                                    ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> encCounterHalf specR ((.R1, d3') :: Rs3)))))))) := by
                                have he : encCounterHalf specR ((.R1, d3' + 1) :: Rs3) =
                                    (1 : Fin 2) >> encCounterHalf specR ((.R1, d3') :: Rs3) := by
                                  rw [encR_R1, encR_R1, show d3' + 1 + 1 = 1 + (d3' + 1) by omega,
                                    list_pow_add ([1] : List (Fin 2)) 1 (d3' + 1), list_pow_one, append_assoc_lb]; rfl
                                simpa [encR_R0, he, list_pow_succ_left, list_pow_zero, ListBlank.append] using hpre_raw
                              have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, 3) :: (.R1, d3' + 1) :: Rs3⟩) 9 =
                                  some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0nL 3 L, push0_1R ((.R1, d3') :: Rs3)⟩) := by
                                simpa [evalListCounterCfg, encL_L1, encL_L01, encR_push0_1R, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                                  ms_add hpre' (raw_mFR_000001 _ _)
                              have hdir := finalDir_comp hpre' (by decide) (raw_mFR_000001_dir _ _)
                              refine ⟨validState_mk hLok' (validCanonR_push0_1R hR3') hdfa', 9, ?_, hms⟩
                              obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0nL 3 L
                              have huL1 := hu_cons_push (hu_cons_push (hu_cons_push huL (.L1, 1)) (.L01, 0)) (.L1, 0)
                              simp only [recLenL_L1, recLenL_L01] at huL1
                              obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R1_push0_1 d3' Rs3
                              have huR1 := hu_cons_pop (hu_cons_pop huR (.R0, 3)) (.R1, 2)
                              simp only [recLenR_R0, recLenR_R1] at huR1
                              refine jblu_flip_RL rfl rfl (by decide) huL1 huR1
                                (by intro _; simp [bitLen_cons, recLenL_L1, recLenL_L01, hL3_len]; omega)
                                (by
                                  intro _
                                  simp only [bitLen_cons, recLenL_L1, recLenL_L01, recLenR_R1, recLenR_R0, hL3_len, bitLen_push0_1R]
                                  simp; omega)
                                (by omega) (by omega) hdir
                      | d2' + 4 =>
                          simp only [sys, stepMacro, Option.some.injEq] at hs; subst hs
                          have hdfa' : dfaIsAcc (dfaRunL .s7 ((.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0nL 3 L)) = true :=
                            dfaIsAcc_mono_lb [1, 0, 1, 1, 1, 0, 0, 0] hdfa
                              (by rw [encL_L1, encL_L01, encL_L1, encL_push0nL]; rfl) (by decide)
                          have hLok' := validCanonL_cons_1_01_1_of_not_L1 (k := 1) hL3_ok hL3_not
                          have hpre' : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, d2' + 4) :: (.R1, d3) :: Rs3⟩) 3 =
                              some (encCounterHalf specL (push0nL 3 L) {{5}}>
                                ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR (push0nR d2' ((.R1, d3) :: Rs3))))))))) := by
                            have he : encCounterHalf specR ((.R0, d2' + 4) :: (.R1, d3) :: Rs3) =
                                (0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specR (push0nR d2' ((.R1, d3) :: Rs3))))))) := by
                              rw [encR_R0, encR_push0nR, show d2' + 4 + 2 = 6 + d2' by omega,
                                list_pow_add ([0] : List (Fin 2)) 6 d2', append_assoc_lb]; rfl
                            simpa [he] using hpre_raw
                          have hms : multiStep target_tm (evalListCounterCfg ⟨.mDR, L, (.R1, 2) :: (.R0, d2' + 4) :: (.R1, d3) :: Rs3⟩) 9 =
                              some (evalListCounterCfg ⟨.mAL, (.L1, 0) :: (.L01, 0) :: (.L1, 1) :: push0nL 3 L,
                                push1nR 1 (push0nR d2' ((.R1, d3) :: Rs3))⟩) := by
                            simpa [evalListCounterCfg, encL_L1, encL_L01, encR_push1nR, list_pow_succ_left, list_pow_zero, ListBlank.append] using
                              ms_add hpre' (raw_mFR_000000 _ _)
                          have hdir := finalDir_comp hpre' (by decide) (raw_mFR_000000_dir _ _)
                          refine ⟨validState_mk hLok' (validCanonR_push1nR 1 (validCanonR_push0nR d2' hR3)) hdfa', 9, ?_, hms⟩
                          obtain ⟨rdL, wrL, pL, huL, hrdL, hwrL, _⟩ := hu_push0nL 3 L
                          have huL1 := hu_cons_push (hu_cons_push (hu_cons_push huL (.L1, 1)) (.L01, 0)) (.L1, 0)
                          simp only [recLenL_L1, recLenL_L01] at huL1
                          obtain ⟨rdR, wrR, pR, huR, hrdR, hwrR⟩ := hu_active_R0_shrink 4 d2' d3 Rs3
                          have huR1 := hu_cons_pop huR (.R1, 2); rw [recLenR_R1] at huR1
                          refine jblu_flip_RL rfl rfl (by decide) huL1 huR1
                            (by intro _; simp [bitLen_cons, recLenL_L1, recLenL_L01, hL3_len]; omega)
                            (by
                              intro _
                              simp only [bitLen_cons, recLenL_L1, recLenL_L01, recLenR_R1, recLenR_R0, hL3_len, bitLen_push1nR, bitLen_push0nR]
                              simp; omega)
                            (by omega) (by omega) hdir
          | _ + 3 => simp [sys, stepMacro] at hs

theorem guarded_list_counter_step_sound :
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' →
      sys.validState s' = true ∧
      ∃ k_step,
        StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg
          modeIsRight modePfxL modePfxR s s' k_step ∧
        multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s') := by
  intro s s' hv hs
  rcases s with ⟨m, L, R⟩
  cases m with
  | mEL => exact mEL_step_sound L R s' hv hs
  | mAL => exact mAL_step_sound L R s' hv hs
  | mBR => exact mBR_step_sound L R s' hv hs
  | mCR => exact mCR_step_sound L R s' hv hs
  | mDR => exact mDR_step_sound L R s' hv hs

theorem guarded_list_counter_halt_sound :
    ∀ s, sys.validState s = true → sys.stepMacro s = none →
      ∃ k_halt cfg_h,
        k_halt ≤ 64 ∧
        multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧
        (step target_tm cfg_h).isNone := by
  intro s hv hs
  rcases s with ⟨m, L, R⟩
  have hv' := hv
  simp only [sys, validState, Bool.and_eq_true] at hv'
  rcases hv' with ⟨⟨_, hR⟩, _⟩
  cases m with
  | mEL =>
      cases L with
      | nil => simp [sys, stepMacro] at hs
      | cons r Ls =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 => simp [sys, stepMacro] at hs
          | L0 => simp [sys, stepMacro] at hs
          | L1 => by_cases hm : d % 2 = 0 <;> simp [sys, stepMacro, hm] at hs
  | mAL =>
      cases L with
      | nil => simp [sys, stepMacro] at hs
      | cons r Ls =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 => simp [sys, stepMacro] at hs
          | L01 => cases d <;> simp [sys, stepMacro] at hs
          | L1 => by_cases hm : d % 2 = 0 <;> simp [sys, stepMacro, hm] at hs
  | mBR =>
      cases R with
      | nil => simp [sys, stepMacro] at hs
      | cons r Rs =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 => simp [sys, stepMacro] at hs
          | R0 =>
              obtain ⟨d1, Rs2, hEq, _⟩ := validCanonR_of_R0_cons hR
              subst hEq
              match d with
              | 0 => simp [sys, stepMacro] at hs
              | 1 => cases d1 <;> simp [sys, stepMacro] at hs
              | _ + 2 => simp [sys, stepMacro] at hs
          | R1 =>
              cases d with
              | zero =>
                  cases Rs with
                  | nil => simp [sys, stepMacro] at hs
                  | cons r₂ Rs2 =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | R1 => simp [validCanonR] at hR
                      | R01 => cases d₂ <;> simp [sys, stepMacro] at hs
                      | R0 =>
                          obtain ⟨d3, Rs3, hEq, _⟩ := validCanonR_of_R0_cons (validCanonR_tail hR)
                          subst hEq
                          match d₂ with
                          | 0 => simp [sys, stepMacro] at hs
                          | 1 => simp [sys, stepMacro] at hs
                          | 2 => simp [sys, stepMacro] at hs
                          | 3 => cases d3 <;> simp [sys, stepMacro] at hs
                          | _ + 4 => simp [sys, stepMacro] at hs
              | succ d' =>
                  refine ⟨1, ((0 : Fin 2) >> encCounterHalf specL L) {{5}}>
                    ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specR Rs)), by decide, ?_, ?_⟩
                  · simp only [evalListCounterCfg, encR_R1]
                    rw [show d' + 1 + 1 = 2 + d' by omega, list_pow_add ([1] : List (Fin 2)) 2 d', append_assoc_lb]
                    exact raw_mBR_1 _ _
                  · exact raw_mFR_1_halt _ _
  | mCR =>
      cases R with
      | nil => simp [sys, stepMacro] at hs
      | cons r Rs =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 => simp [sys, stepMacro] at hs
          | R0 =>
              obtain ⟨d1, Rs2, hEq, _⟩ := validCanonR_of_R0_cons hR
              subst hEq
              cases d with
              | zero => cases d1 <;> simp [sys, stepMacro] at hs
              | succ _ => simp [sys, stepMacro] at hs
          | R1 =>
              match d with
              | 0 => simp [sys, stepMacro] at hs
              | 1 => simp [sys, stepMacro] at hs
              | d' + 2 =>
                  refine ⟨2, ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L)) {{5}}>
                    ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specR Rs)), by decide, ?_, ?_⟩
                  · simp only [evalListCounterCfg, encR_R1]
                    rw [show d' + 2 + 1 = 3 + d' by omega, list_pow_add ([1] : List (Fin 2)) 3 d', append_assoc_lb]
                    exact ms_add (raw_mCR_1 _ _) (raw_mBR_1 _ _)
                  · exact raw_mFR_1_halt _ _
  | mDR =>
      cases R with
      | nil => simp [sys, stepMacro] at hs
      | cons r Rs =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 => cases d <;> simp [sys, stepMacro] at hs
          | R0 => simp [sys, stepMacro] at hs
          | R1 =>
              match d with
              | 0 => simp [sys, stepMacro] at hs
              | 1 => simp [sys, stepMacro] at hs
              | 2 =>
                  cases Rs with
                  | nil => simp [sys, stepMacro] at hs
                  | cons r₂ Rs2 =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | R1 => simp [validCanonR] at hR
                      | R01 => cases d₂ <;> simp [sys, stepMacro] at hs
                      | R0 =>
                          obtain ⟨d3, Rs3, hEq, _⟩ := validCanonR_of_R0_cons (validCanonR_tail hR)
                          subst hEq
                          match d₂ with
                          | 0 => simp [sys, stepMacro] at hs
                          | 1 => simp [sys, stepMacro] at hs
                          | 2 => simp [sys, stepMacro] at hs
                          | 3 => cases d3 <;> simp [sys, stepMacro] at hs
                          | _ + 4 => simp [sys, stepMacro] at hs
              | d' + 3 =>
                  refine ⟨3, ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> encCounterHalf specL L))) {{5}}>
                    ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d') +> encCounterHalf specR Rs)), by decide, ?_, ?_⟩
                  · simp only [evalListCounterCfg, encR_R1]
                    rw [show d' + 3 + 1 = 4 + d' by omega, list_pow_add ([1] : List (Fin 2)) 4 d', append_assoc_lb]
                    exact ms_add (ms_add (raw_mDR_1 _ _) (raw_mCR_1 _ _)) (raw_mBR_1 _ _)
                  · exact raw_mFR_1_halt _ _

-- ============================================================================
-- Section 8: Blank-Tape Entry, `modes_visited ≤ 2048`, Orbit & Structural Audits
-- ============================================================================

theorem init_reaches_guarded_list_counter_system :
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start) := by
  refine ⟨1, by decide, ?_⟩
  have h0 : (init [] : Cfg (Fin 2) (Fin 6)) = (default {{0}}> default) := rfl
  rw [h0]
  simp [sys, startState, evalListCounterCfg, multiStep, step, target_tm,
    Tape.write, Tape.move, encL_L1, encL_nil, encR_nil,
    list_pow_one, ListBlank.append,
    default_head, default_tail]

private theorem orbit_mode_mAL :
    (match iterGuardedMacro stepMacro 1 startState with | some s => s.mode == .mAL | none => false) = true := by
  decide +kernel

private theorem orbit_mode_mEL :
    (match iterGuardedMacro stepMacro 2 startState with | some s => s.mode == .mEL | none => false) = true := by
  decide +kernel

private theorem orbit_mode_mDR :
    (match iterGuardedMacro stepMacro 6 startState with | some s => s.mode == .mDR | none => false) = true := by
  decide +kernel

private theorem orbit_mode_mCR :
    (match iterGuardedMacro stepMacro 7 startState with | some s => s.mode == .mCR | none => false) = true := by
  decide +kernel

theorem modes_visited_witness :
    ∀ m : ListCounterMode, ∃ n_m s_m, n_m ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_m sys.start = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mBR => exact ⟨0, startState, by decide, rfl, rfl⟩
  | mAL =>
      have h := orbit_mode_mAL
      cases hi : iterGuardedMacro stepMacro 1 startState with
      | none => rw [hi] at h; cases h
      | some s => rw [hi] at h; exact ⟨1, s, by decide, hi, by simpa using h⟩
  | mEL =>
      have h := orbit_mode_mEL
      cases hi : iterGuardedMacro stepMacro 2 startState with
      | none => rw [hi] at h; cases h
      | some s => rw [hi] at h; exact ⟨2, s, by decide, hi, by simpa using h⟩
  | mDR =>
      have h := orbit_mode_mDR
      cases hi : iterGuardedMacro stepMacro 6 startState with
      | none => rw [hi] at h; cases h
      | some s => rw [hi] at h; exact ⟨6, s, by decide, hi, by simpa using h⟩
  | mCR =>
      have h := orbit_mode_mCR
      cases hi : iterGuardedMacro stepMacro 7 startState with
      | none => rw [hi] at h; cases h
      | some s => rw [hi] at h; exact ⟨7, s, by decide, hi, by simpa using h⟩

private def pred_nd (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (2 ≤ s.L.length) && s.L.any (fun r => 12 ≤ recordBitLen specL r)

private def pred_grow (s : GLCState ListCounterMode TokL TokR) : Bool :=
  (3 ≤ s.L.length + s.R.length) &&
    (s.L.any (fun r => decide (2 ≤ r.2) && decide (12 ≤ r.2 * specL.stride r.1 * (specL.body r.1).length)) ||
     s.R.any (fun r => decide (2 ≤ r.2) && decide (12 ≤ r.2 * specR.stride r.1 * (specR.body r.1).length)))

private def is_sw_mEL_01 (s : GLCState ListCounterMode TokL TokR) : Bool :=
  match s.mode, s.L with
  | .mEL, (.L01, d) :: _ => decide (5 ≤ d)
  | _, _ => false

private theorem orbit_nd_check :
    (match iterGuardedMacro stepMacro 68 startState with
     | some s => pred_nd s
     | none => false) = true := by
  decide +kernel

theorem orbit_nd_witness :
    ∃ n_nd s_nd, n_nd ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_nd sys.start = some s_nd ∧
      2 ≤ s_nd.L.length ∧ ∃ r ∈ s_nd.L, 12 ≤ recordBitLen sys.specL r := by
  have h := orbit_nd_check
  cases hiter : iterGuardedMacro stepMacro 68 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_nd, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      rcases h with ⟨hlen, ⟨r, hmem, hrb⟩⟩
      exact ⟨68, s, by decide, hiter, hlen, r, hmem, hrb⟩

private theorem orbit_grow_check :
    (match iterGuardedMacro stepMacro 69 startState with
     | some s => pred_grow s
     | none => false) = true := by
  decide +kernel

theorem orbit_grow_witness :
    ∃ n_grow s_grow,
      n_grow ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_grow sys.start = some s_grow ∧
      3 ≤ s_grow.L.length + s_grow.R.length ∧
      ((∃ r ∈ s_grow.L, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specL.stride r.1 * (sys.specL.body r.1).length) ∨
       (∃ r ∈ s_grow.R, 2 ≤ r.2 ∧
          12 ≤ r.2 * sys.specR.stride r.1 * (sys.specR.body r.1).length)) := by
  have h := orbit_grow_check
  cases hiter : iterGuardedMacro stepMacro 69 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      simp only [pred_grow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true] at h
      rcases h with ⟨hlen, hL | hR⟩
      · exact ⟨69, s, by decide, hiter, hlen, Or.inl hL⟩
      · exact ⟨69, s, by decide, hiter, hlen, Or.inr hR⟩

private theorem orbit_sw_check :
    (match iterGuardedMacro stepMacro 70 startState with
     | some s => is_sw_mEL_01 s
     | none => false) = true := by
  decide +kernel

theorem orbit_sw_witness :
    ∃ n_sw s_sw s_sw' k_sw,
      n_sw ≤ 2048 ∧
      iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧
      sys.stepMacro s_sw = some s_sw' ∧
      12 ≤ k_sw ∧
      multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧
      ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨
       (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R)) := by
  have h := orbit_sw_check
  cases hiter : iterGuardedMacro stepMacro 70 startState with
  | none => rw [hiter] at h; cases h
  | some s =>
      rw [hiter] at h
      rcases s with ⟨m, L, R⟩
      cases m <;> simp [is_sw_mEL_01] at h
      cases L with
      | nil => simp at h
      | cons f Ls =>
          rcases f with ⟨t, d⟩
          cases t <;> simp at h
          let s' : GLCState ListCounterMode TokL TokR := ⟨.mEL, Ls, push01R (d + 1) R⟩
          have hs : sys.stepMacro ⟨.mEL, (.L01, d) :: Ls, R⟩ = some s' := rfl
          refine ⟨70, ⟨.mEL, (.L01, d) :: Ls, R⟩, s', 2 * (d + 1), by decide, hiter, hs, by omega, ?_, ?_⟩
          · simp only [evalListCounterCfg, s', encL_L01, encR_push01R]
            exact sweep_mEL_01 (d + 1) (encCounterHalf specL Ls) (encCounterHalf specR R)
          · refine Or.inl ⟨⟨(.L01, d), Ls, rfl, Or.inl ⟨[], by decide, by decide, rfl⟩⟩, ?_⟩
            simp [sys, topRecordBitLen, recLenL_L01]; omega

private def altR : ℕ → List (TokR × ℕ)
  | 0 => []
  | n + 1 => (.R01, 0) :: (.R1, 0) :: altR n

private theorem validCanonR_altR : ∀ n, validCanonR (altR n) = true
  | 0 => rfl
  | n + 1 => by
      cases n with
      | zero => rfl
      | succ k => exact validCanonR_altR (k + 1)

private theorem length_altR : ∀ n, (altR n).length = 2 * n
  | 0 => rfl
  | n + 1 => by simp [altR, length_altR n]; try omega

theorem unbounded_valid_depth :
    ∀ D : ℕ, ∃ s, sys.validState s = true ∧ D ≤ s.L.length + s.R.length := by
  intro D
  refine ⟨⟨.mAL, [], altR D⟩, ?_, ?_⟩
  · simp [sys, validState, validCanonL, validCanonR_altR, dfaRunL, modeDfaInit, dfaIsAcc]
  · simp [length_altR]; try omega

theorem parametric_sweep_family :
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR,
      ∀ n : ℕ,
        sys.validState (s_fam n) = true ∧
        ∃ s' k_fam,
          sys.stepMacro (s_fam n) = some s' ∧
          n + 2 ≤ k_fam ∧
          multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧
          ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧
              n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨
           (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧
              n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R)) := by
  refine ⟨fun n => ⟨.mBR, [(.L1, 0)], [(.R01, n)]⟩, fun n => ?_⟩
  refine ⟨by simp [sys, validState, validCanonL, validCanonR, modeDfaInit, dfaRunL, dfaStepRec, dfaIsAcc],
    ⟨.mBR, push01L (n + 1) [(.L1, 0)], []⟩, 2 * (n + 1), rfl, by omega, ?_, ?_⟩
  · simp only [evalListCounterCfg, encL_push01L, encR_R01, encR_nil]
    exact sweep_mBR_01 (n + 1) (encCounterHalf specL [(.L1, 0)]) default
  · refine Or.inr ⟨⟨(.R01, n), [], rfl, Or.inl ⟨[], by decide, by decide, rfl⟩⟩, ?_⟩
    simp [sys, topRecordBitLen, recLenR_R01]

theorem audit_modes :
    ∃ modes : List ListCounterMode,
      modes.Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 8 ∧ ∀ m : ListCounterMode, m ∈ modes := by
  refine ⟨[.mAL, .mEL, .mBR, .mCR, .mDR], by decide, by decide, by decide, ?_⟩
  intro m; cases m <;> decide

theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      (toksL.map (fun t => evalCounterRecord sys.specL (t, 0))).Nodup ∧
      (toksR.map (fun t => evalCounterRecord sys.specR (t, 0))).Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 8 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 8 ∧
      3 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL) ∧ (∀ t : TokR, t ∈ toksR) := by
  refine ⟨[.L01, .L0, .L1], [.R01, .R0, .R1], by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t; cases t <;> decide
  · intro t; cases t <;> decide

theorem audit_specL : IsValidGuardedRecordSpec sys.specL := by
  intro t; cases t <;> decide

theorem audit_specR : IsValidGuardedRecordSpec sys.specR := by
  intro t; cases t <;> decide

theorem audit_modes_oriented :
    IsOrientedListCounterModes sys.specL sys.specR evalListCounterCfg
      modeIsRight modePfxL modePfxR := by
  intro m
  cases m <;> refine ⟨by decide, by decide, ?_⟩
  · exact ⟨0, fun L R => by simp [sys, evalListCounterCfg, modePfxL, modePfxR, ListBlank.append]⟩
  · exact ⟨4, fun L R => by simp [sys, evalListCounterCfg, modePfxL, modePfxR, ListBlank.append]⟩
  · exact ⟨1, fun L R => by simp [sys, evalListCounterCfg, modePfxL, modePfxR, ListBlank.append]⟩
  · exact ⟨2, fun L R => by simp [sys, evalListCounterCfg, modePfxL, modePfxR, ListBlank.append]⟩
  · exact ⟨3, fun L R => by simp [sys, evalListCounterCfg, modePfxL, modePfxR, ListBlank.append]⟩

theorem audit_canonical :
    ∀ s, sys.validState s = true →
      MergedCounterSide sys.specL s.L ∧
      MergedCounterSide sys.specR s.R ∧
      AnchoredCounterSide sys.specL s.L ∧
      AnchoredCounterSide sys.specR s.R := by
  intro s hv
  simp only [sys, validState, Bool.and_eq_true] at hv
  exact ⟨mergedL_of_validCanonL hv.1.1, mergedR_of_validCanonR hv.1.2,
    anchoredL_of_validCanonL hv.1.1, anchoredR_of_validCanonR hv.1.2⟩

theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, sys.validState s = true → (evalListCounterCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s _ => ?_⟩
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
    modes_visited_witness,
    orbit_grow_witness,
    orbit_sw_witness,
    unbounded_valid_depth,
    parametric_sweep_family⟩

end BusyBeaver.M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH.PriorGuarded
