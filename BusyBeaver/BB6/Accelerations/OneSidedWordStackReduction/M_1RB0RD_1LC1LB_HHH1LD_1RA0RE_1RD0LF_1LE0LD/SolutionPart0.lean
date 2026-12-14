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
# Shard 0 (`SolutionPart0`) — Locked Specification & Core Combinators
for `797:#794 / 608:#605` (`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`).

Owned by `w4-m794-coord-spec`. Strict `SolutionPart0` star-contract core:
- Six nullary control modes (`mDR0, mDR1, mER, mBL, mCL, mFL`; `6 ≤ 6`), eliminating raw TM
  state `q_elim = 0` (`A`). Splitting `D>` into `mDR0` (`modePfxL = []`, head token `.L01`) and
  `mDR1` (`modePfxL = [1]`), together with `modePfxL .mCL = [1]`, ensures `(.L1, d)` with `d ≥ 4`
  never occurs in `s.L` in any valid state.
- Bare `stride = 1, base = []` bilateral multi-cell word alphabets:
  `TokL = {L01=[0,1], L0=[0], L1=[1]}`, `TokR = {R01=[0,1], R0=[0], R1=[1]}` (`3 ≤ 5` each).
- Pure computable one-sided `.leftSide` bottom-up DFA `guardSpec` (`ndDfaStates = 38 ≤ 47`,
  `Fin 39`, absorbing dead state `19`, `37` interned 39-bit masks split into `< 2^20` lo/hi words,
  seeded strictly from `(mode, R.take 4)` via `tagBitAtR` and exact prefix tries `rTrie_*`),
  strictly isolated from `stepStack`, `tm794`, `evalStackCfg`, and `ListBlank`.
- Pure computable 6-mode `stepStack` + `O(1)` canonical push combinators + `s₀`.
- Shared `tm794`, `evalStackCfg`, `IsInOneSidedWordStackSystem`, `validCanonL/R`, and core
  `ListBlank`/`enc*`/`bitLen*`/`validCanon*` combinator soundness lemmas for `SolutionPart1..3`.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD

-- ============================================================================
-- Section 1: Pure Symbolic Types & Word-Stack Specifications
-- ============================================================================

/-- Six nullary head modes over raw control states `{B=1, C=2, D=3, E=4, F=5}`.
    Eliminates raw state `A = 0`. `mDR0` covers `D>` with `L = (.L01, _) :: _`;
    `mDR1` and `mCL` carry `modePfxL = [1]`. -/
inductive StackMode where
  | mDR0
  | mDR1
  | mER
  | mBL
  | mCL
  | mFL
  deriving DecidableEq, Repr

/-- Left half-tape word-stack tokens (`stride = 1`, `base = []`). -/
inductive TokL where
  | L01
  | L0
  | L1
  deriving DecidableEq, Repr

/-- Right half-tape word-stack tokens (`stride = 1`, `base = []`). -/
inductive TokR where
  | R01
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L01 => [0, 1]
    | .L0 => [0]
    | .L1 => [1]
  stride := fun _ => 1
  offset
    | .L01 => 1
    | .L0 => 2
    | .L1 => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R01 => [0, 1]
    | .R0 => [0]
    | .R1 => [1]
  stride := fun _ => 1
  offset
    | .R01 => 1
    | .R0 => 2
    | .R1 => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mDR0 => true
  | .mDR1 => true
  | .mER => true
  | .mBL => false
  | .mCL => false
  | .mFL => false

def modePfxL : StackMode → List (Fin 2)
  | .mDR0 => []
  | .mDR1 => [1]
  | .mER => []
  | .mBL => []
  | .mCL => [1]
  | .mFL => []

def modePfxR (_ : StackMode) : List (Fin 2) := []

-- ============================================================================
-- Section 2: Strictly Isolated `guardSpec` (`ndDfaStates = 38 ≤ 47`, `.leftSide`)
-- (ZERO references to `stepStack`, `push*`, `validCanon*`, `tm794`, `evalStackCfg`,
--  `ListBlank`, or `Classical.*`!)
-- ============================================================================

def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | .mDR0, (.L01, _) :: _ => true
  | .mDR0, _ => false
  | _, _ => true

def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | .mFL, (.R1, _) :: _ => false
  | _, _ => true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L01, _), (.L01, _), _ => false
  | (.L1, _), (.L1, _), _ => false
  | (.L0, _), (.L0, _), _ => false
  | (.L0, _), (.L01, _), _ => false
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.L0, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R01, _), (.R01, _), _ => false
  | (.R1, _), (.R1, _), _ => false
  | (.R0, _), (.R0, _), _ => false
  | (.R0, _), (.R01, _), _ => false
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.R0, _) => false
  | _ => true

def pow2_20 (r : ℕ) : ℕ :=
  if Nat.blt r 20 then (if Nat.blt r 10 then (if Nat.blt r 5 then (if Nat.blt r 2 then (if Nat.blt r 1 then 1 else 2) else (if Nat.blt r 3 then 4 else (if Nat.blt r 4 then 8 else 16))) else (if Nat.blt r 7 then (if Nat.blt r 6 then 32 else 64) else (if Nat.blt r 8 then 128 else (if Nat.blt r 9 then 256 else 512)))) else (if Nat.blt r 15 then (if Nat.blt r 12 then (if Nat.blt r 11 then 1024 else 2048) else (if Nat.blt r 13 then 4096 else (if Nat.blt r 14 then 8192 else 16384))) else (if Nat.blt r 17 then (if Nat.blt r 16 then 32768 else 65536) else (if Nat.blt r 18 then 131072 else (if Nat.blt r 19 then 262144 else 524288))))) else 1

def bitAt39 (lo hi r : ℕ) : Bool :=
  if Nat.blt r 20 then Nat.beq (Nat.mod (Nat.div lo (pow2_20 r)) 2) 1
  else Nat.beq (Nat.mod (Nat.div hi (pow2_20 (r - 20))) 2) 1

def stepL0Nat (s : ℕ) : ℕ :=
  if Nat.blt s 39 then (if Nat.blt s 19 then (if Nat.blt s 9 then (if Nat.blt s 4 then (if Nat.blt s 2 then (if Nat.blt s 1 then 0 else 2) else (if Nat.blt s 3 then 2 else 5)) else (if Nat.blt s 6 then (if Nat.blt s 5 then 2 else 2) else (if Nat.blt s 7 then 7 else (if Nat.blt s 8 then 9 else 11)))) else (if Nat.blt s 14 then (if Nat.blt s 11 then (if Nat.blt s 10 then 13 else 2) else (if Nat.blt s 12 then 16 else (if Nat.blt s 13 then 18 else 13))) else (if Nat.blt s 16 then (if Nat.blt s 15 then 20 else 5) else (if Nat.blt s 17 then 19 else (if Nat.blt s 18 then 22 else 19))))) else (if Nat.blt s 29 then (if Nat.blt s 24 then (if Nat.blt s 21 then (if Nat.blt s 20 then 19 else 13) else (if Nat.blt s 22 then 25 else (if Nat.blt s 23 then 19 else 19))) else (if Nat.blt s 26 then (if Nat.blt s 25 then 28 else 9) else (if Nat.blt s 27 then 30 else (if Nat.blt s 28 then 19 else 13)))) else (if Nat.blt s 34 then (if Nat.blt s 31 then (if Nat.blt s 30 then 2 else 9) else (if Nat.blt s 32 then 18 else (if Nat.blt s 33 then 35 else 7))) else (if Nat.blt s 36 then (if Nat.blt s 35 then 36 else 9) else (if Nat.blt s 37 then 9 else (if Nat.blt s 38 then 5 else 2)))))) else 19

def stepL1Nat (s : ℕ) : ℕ :=
  if Nat.blt s 39 then (if Nat.blt s 19 then (if Nat.blt s 9 then (if Nat.blt s 4 then (if Nat.blt s 2 then (if Nat.blt s 1 then 1 else 3) else (if Nat.blt s 3 then 4 else 6)) else (if Nat.blt s 6 then (if Nat.blt s 5 then 3 else 4) else (if Nat.blt s 7 then 8 else (if Nat.blt s 8 then 10 else 12)))) else (if Nat.blt s 14 then (if Nat.blt s 11 then (if Nat.blt s 10 then 14 else 15) else (if Nat.blt s 12 then 17 else (if Nat.blt s 13 then 19 else 14))) else (if Nat.blt s 16 then (if Nat.blt s 15 then 21 else 6) else (if Nat.blt s 17 then 19 else (if Nat.blt s 18 then 23 else 17))))) else (if Nat.blt s 29 then (if Nat.blt s 24 then (if Nat.blt s 21 then (if Nat.blt s 20 then 19 else 24) else (if Nat.blt s 22 then 8 else (if Nat.blt s 23 then 26 else 27))) else (if Nat.blt s 26 then (if Nat.blt s 25 then 21 else 29) else (if Nat.blt s 27 then 31 else (if Nat.blt s 28 then 19 else 32)))) else (if Nat.blt s 34 then (if Nat.blt s 31 then (if Nat.blt s 30 then 33 else 34) else (if Nat.blt s 32 then 27 else (if Nat.blt s 33 then 21 else 8))) else (if Nat.blt s 36 then (if Nat.blt s 35 then 37 else 34) else (if Nat.blt s 37 then 38 else (if Nat.blt s 38 then 33 else 37)))))) else 19

def stepL01Nat (s : ℕ) : ℕ :=
  stepL0Nat (stepL1Nat s)

def iterNat (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => f (iterNat f k s)

def toFin39 (n : ℕ) : Fin 39 :=
  if h : n < 39 then ⟨n, h⟩ else ⟨19, by decide⟩

def dfaStepLNat (q : ℕ) : TokL × WordStackCountTag → ℕ
  | (.L0, (c, _)) => iterNat stepL0Nat (if Nat.blt c.val 1 then 2 else 3) q
  | (.L01, (c, _)) => iterNat stepL01Nat (c.val + 1) q
  | (.L1, (c, _)) => if Nat.blt c.val 4 then iterNat stepL1Nat (c.val + 1) q else 19

def dfaStepL (q : Fin 39) (f : TokL × WordStackCountTag) : Fin 39 :=
  toFin39 (dfaStepLNat q.val f)

/-- Extracts the `i`-th bit (`true = 1`, `false = 0`) from the bounded tagged prefix of `R`,
    0-padded past the end of the prefix. Exact against `encGuardedHalf specR R` on every
    prefix-trie leaf across all 28,417 canonical `≤ 4`-frame prefixes. -/
def tagBitAtR : List (TokR × WordStackCountTag) → ℕ → Bool
  | [], _ => false
  | (.R0, (c, _)) :: rest, i =>
      if Nat.blt i (c.val + 2) then false else tagBitAtR rest (i - (c.val + 2))
  | (.R1, (c, _)) :: rest, i =>
      if Nat.blt i (c.val + 1) then true else tagBitAtR rest (i - (c.val + 1))
  | (.R01, (c, _)) :: rest, i =>
      let len := 2 * (c.val + 1)
      if Nat.blt i len then Nat.beq (Nat.mod i 2) 1 else tagBitAtR rest (i - len)

def rTrie_13 (f : ℕ → Bool) : ℕ :=
  (if f 0 then (if f 1 then (if f 2 then (if f 3 then 23 else 17) else (if f 3 then 21 else 20)) else (if f 2 then (if f 3 then (if f 4 then 17 else (if f 5 then 9 else 17)) else (if f 4 then (if f 5 then (if f 6 then 7 else (if f 7 then 9 else 7)) else (if f 6 then (if f 7 then 9 else (if f 8 then 9 else (if f 9 then 9 else 7))) else (if f 7 then 9 else 5))) else (if f 5 then 7 else 6))) else (if f 3 then 5 else 4))) else (if f 1 then (if f 2 then 1 else (if f 3 then 2 else 1)) else 0))

def rTrie_14 (f : ℕ → Bool) : ℕ :=
  (if f 0 then (if f 1 then (if f 2 then (if f 3 then 21 else (if f 4 then 22 else 21)) else 20) else (if f 2 then 19 else 18)) else (if f 1 then (if f 2 then (if f 3 then 15 else (if f 4 then 7 else 15)) else (if f 3 then (if f 4 then (if f 5 then 5 else (if f 6 then 7 else 5)) else (if f 5 then (if f 6 then 7 else (if f 7 then 7 else (if f 8 then 7 else 5))) else (if f 6 then 7 else 1))) else (if f 4 then 5 else 4))) else (if f 2 then (if f 3 then 1 else (if f 4 then 2 else 1)) else 0)))

def rTrie_01 (f : ℕ → Bool) : ℕ :=
  (if f 0 then (if f 1 then (if f 2 then 3 else 2) else 1) else 0)

def rTrie_02 (f : ℕ → Bool) : ℕ :=
  (if f 0 then (if f 1 then (if f 2 then (if f 3 then 5 else 0) else (if f 3 then 3 else 0)) else 0) else 0)

def rTrie_05 (f : ℕ → Bool) : ℕ :=
  (if f 0 then 16 else (if f 1 then (if f 2 then (if f 3 then 13 else (if f 4 then 14 else 13)) else (if f 3 then (if f 4 then (if f 5 then 2 else (if f 6 then 5 else 2)) else (if f 5 then (if f 6 then 5 else (if f 7 then 5 else (if f 8 then 5 else 6))) else (if f 6 then 5 else 4))) else (if f 4 then 3 else 2))) else (if f 2 then 1 else 0)))

def cidToMask_mDR0 (c : ℕ) : ℕ :=
  if Nat.blt c 24 then (if Nat.blt c 12 then (if Nat.blt c 6 then (if Nat.blt c 3 then (if Nat.blt c 1 then 0 else (if Nat.blt c 2 then 1 else 11)) else (if Nat.blt c 4 then 36 else (if Nat.blt c 5 then 3 else 4))) else (if Nat.blt c 9 then (if Nat.blt c 7 then 2 else (if Nat.blt c 8 then 6 else 36)) else (if Nat.blt c 10 then 7 else (if Nat.blt c 11 then 36 else 36)))) else (if Nat.blt c 18 then (if Nat.blt c 15 then (if Nat.blt c 13 then 36 else (if Nat.blt c 14 then 36 else 36)) else (if Nat.blt c 16 then 36 else (if Nat.blt c 17 then 36 else 5))) else (if Nat.blt c 21 then (if Nat.blt c 19 then 36 else (if Nat.blt c 20 then 36 else 9)) else (if Nat.blt c 22 then 8 else (if Nat.blt c 23 then 36 else 10))))) else 36

def cidToMask_mDR1 (c : ℕ) : ℕ :=
  if Nat.blt c 24 then (if Nat.blt c 12 then (if Nat.blt c 6 then (if Nat.blt c 3 then (if Nat.blt c 1 then 12 else (if Nat.blt c 2 then 13 else 22)) else (if Nat.blt c 4 then 36 else (if Nat.blt c 5 then 15 else 16))) else (if Nat.blt c 9 then (if Nat.blt c 7 then 14 else (if Nat.blt c 8 then 18 else 36)) else (if Nat.blt c 10 then 19 else (if Nat.blt c 11 then 36 else 36)))) else (if Nat.blt c 18 then (if Nat.blt c 15 then (if Nat.blt c 13 then 36 else (if Nat.blt c 14 then 36 else 36)) else (if Nat.blt c 16 then 36 else (if Nat.blt c 17 then 36 else 17))) else (if Nat.blt c 21 then (if Nat.blt c 19 then 36 else (if Nat.blt c 20 then 36 else 21)) else (if Nat.blt c 22 then 20 else (if Nat.blt c 23 then 36 else 21))))) else 36

def cidToMask_mER (c : ℕ) : ℕ :=
  if Nat.blt c 23 then (if Nat.blt c 11 then (if Nat.blt c 5 then (if Nat.blt c 2 then (if Nat.blt c 1 then 12 else 13) else (if Nat.blt c 3 then 22 else (if Nat.blt c 4 then 36 else 23))) else (if Nat.blt c 8 then (if Nat.blt c 6 then 24 else (if Nat.blt c 7 then 36 else 20)) else (if Nat.blt c 9 then 36 else (if Nat.blt c 10 then 36 else 36)))) else (if Nat.blt c 17 then (if Nat.blt c 14 then (if Nat.blt c 12 then 36 else (if Nat.blt c 13 then 36 else 36)) else (if Nat.blt c 15 then 36 else (if Nat.blt c 16 then 21 else 36))) else (if Nat.blt c 20 then (if Nat.blt c 18 then 36 else (if Nat.blt c 19 then 25 else 26)) else (if Nat.blt c 21 then 21 else (if Nat.blt c 22 then 27 else 28))))) else 36

def cidToMask_mBL (c : ℕ) : ℕ :=
  if Nat.blt c 4 then (if Nat.blt c 2 then (if Nat.blt c 1 then 36 else 29) else (if Nat.blt c 3 then 30 else 31)) else 36

def cidToMask_mCL (c : ℕ) : ℕ :=
  if Nat.blt c 6 then (if Nat.blt c 3 then (if Nat.blt c 1 then 32 else (if Nat.blt c 2 then 36 else 36)) else (if Nat.blt c 4 then 34 else (if Nat.blt c 5 then 36 else 33))) else 36

def cidToMask_mFL (c : ℕ) : ℕ :=
  if Nat.blt c 17 then (if Nat.blt c 8 then (if Nat.blt c 4 then (if Nat.blt c 2 then (if Nat.blt c 1 then 25 else 26) else (if Nat.blt c 3 then 21 else 20)) else (if Nat.blt c 6 then (if Nat.blt c 5 then 17 else 19) else (if Nat.blt c 7 then 35 else 36))) else (if Nat.blt c 12 then (if Nat.blt c 10 then (if Nat.blt c 9 then 36 else 36) else (if Nat.blt c 11 then 36 else 36)) else (if Nat.blt c 14 then (if Nat.blt c 13 then 36 else 27) else (if Nat.blt c 15 then 28 else (if Nat.blt c 16 then 36 else 36))))) else 36

def modeSeedMaskNat (m : StackMode) (f : ℕ → Bool) : ℕ :=
  match m with
  | .mDR0 => cidToMask_mDR0 (rTrie_13 f)
  | .mDR1 => cidToMask_mDR1 (rTrie_13 f)
  | .mER => cidToMask_mER (rTrie_14 f)
  | .mBL => cidToMask_mBL (rTrie_01 f)
  | .mCL => cidToMask_mCL (rTrie_02 f)
  | .mFL => cidToMask_mFL (rTrie_05 f)

def dfaSeedL (m : StackMode) (tagR : List (TokR × WordStackCountTag)) (_hasMore : Bool) : Fin 39 :=
  toFin39 (modeSeedMaskNat m (tagBitAtR tagR))

def accMaskLo (idx : ℕ) : ℕ :=
  if Nat.blt idx 37 then (if Nat.blt idx 18 then (if Nat.blt idx 9 then (if Nat.blt idx 4 then (if Nat.blt idx 2 then (if Nat.blt idx 1 then 1078 else 1078) else (if Nat.blt idx 3 then 33918 else 33918)) else (if Nat.blt idx 6 then (if Nat.blt idx 5 then 33918 else 169342) else (if Nat.blt idx 7 then 164990 else (if Nat.blt idx 8 then 185726 else 132150)))) else (if Nat.blt idx 13 then (if Nat.blt idx 11 then (if Nat.blt idx 10 then 132150 else 134326) else (if Nat.blt idx 12 then 17462 else 165)) else (if Nat.blt idx 15 then (if Nat.blt idx 14 then 165 else 33983) else (if Nat.blt idx 16 then 33983 else (if Nat.blt idx 17 then 33983 else 314879))))) else (if Nat.blt idx 27 then (if Nat.blt idx 22 then (if Nat.blt idx 20 then (if Nat.blt idx 19 then 298175 else 323583) else (if Nat.blt idx 21 then 264357 else 264357)) else (if Nat.blt idx 24 then (if Nat.blt idx 23 then 8869 else 165) else (if Nat.blt idx 25 then 165 else (if Nat.blt idx 26 then 5 else 5)))) else (if Nat.blt idx 32 then (if Nat.blt idx 29 then (if Nat.blt idx 28 then 66053 else 74405) else (if Nat.blt idx 30 then 74 else (if Nat.blt idx 31 then 32859 else 34047))) else (if Nat.blt idx 34 then (if Nat.blt idx 33 then 32795 else 33983) else (if Nat.blt idx 35 then 50522 else (if Nat.blt idx 36 then 314879 else 0)))))) else 0

def accMaskHi (idx : ℕ) : ℕ :=
  if Nat.blt idx 37 then (if Nat.blt idx 18 then (if Nat.blt idx 9 then (if Nat.blt idx 4 then (if Nat.blt idx 2 then (if Nat.blt idx 1 then 0 else 278560) else (if Nat.blt idx 3 then 417792 else 401408)) else (if Nat.blt idx 6 then (if Nat.blt idx 5 then 421952 else 424514) else (if Nat.blt idx 7 then 422480 else (if Nat.blt idx 8 then 424530 else 283216)))) else (if Nat.blt idx 13 then (if Nat.blt idx 11 then (if Nat.blt idx 10 then 279104 else 279104) else (if Nat.blt idx 12 then 282672 else 0)) else (if Nat.blt idx 15 then (if Nat.blt idx 14 then 99328 else 509440) else (if Nat.blt idx 16 then 475648 else (if Nat.blt idx 17 then 509700 else 522102))))) else (if Nat.blt idx 27 then (if Nat.blt idx 22 then (if Nat.blt idx 20 then (if Nat.blt idx 19 then 509733 else 522103) else (if Nat.blt idx 21 then 99621 else 99364)) else (if Nat.blt idx 24 then (if Nat.blt idx 23 then 99585 else 65536) else (if Nat.blt idx 25 then 99588 else (if Nat.blt idx 26 then 66564 else 99588)))) else (if Nat.blt idx 32 then (if Nat.blt idx 29 then (if Nat.blt idx 28 then 66564 else 99621) else (if Nat.blt idx 30 then 0 else (if Nat.blt idx 31 then 0 else 0))) else (if Nat.blt idx 34 then (if Nat.blt idx 33 then 0 else 475680) else (if Nat.blt idx 35 then 424474 else (if Nat.blt idx 36 then 522103 else 0)))))) else 0

def dfaAccL (qSeed qTop : Fin 39) : Bool :=
  bitAt39 (accMaskLo qSeed.val) (accMaskHi qSeed.val) qTop.val

def dfaL : OneSidedWordStackDfa StackMode TokL TokR 38 where
  topDown := false
  seed := dfaSeedL
  step := dfaStepL
  acc := dfaAccL

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 38 where
  headOkL := headOkL
  headOkR := headOkR
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .leftSide dfaL

-- ============================================================================
-- Section 3: Strictly Isolated `stepStack` & Canonical Push Combinators
-- (ZERO references to `guardSpec`, `dfaL`, `headOk*`, `winOk*`, `tailOk*`,
--  `tm794`, `evalStackCfg`, or `ListBlank`!)
-- ============================================================================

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

/-- Purely symbolic 6-mode macro step function (explicit constructors, zero wildcards). -/
def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mDR0 =>
      match s.R with
      | [] => some ⟨.mCL, push1nL 1 s.L, [(.R1, 0)]⟩
      | (.R01, d) :: Rs => some ⟨.mDR0, push01L (d + 1) s.L, Rs⟩
      | (.R1, 0) :: Rs => some ⟨.mER, push0_1L s.L, Rs⟩
      | (.R1, 1) :: Rs => some ⟨.mFL, push0_1L s.L, push0_1R Rs⟩
      | (.R1, d + 2) :: Rs => some ⟨.mFL, push0_1L s.L, push0_1R ((.R1, d) :: Rs)⟩
      | (.R0, d + 1) :: Rs => some ⟨.mCL, push1nL 1 s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R0, 0) :: [] => none
      | (.R0, 0) :: (.R0, _) :: _ => none
      | (.R0, 0) :: (.R01, _) :: _ => none
      | (.R0, 0) :: (.R1, d1) :: Rs2 => some ⟨.mBL, push1nL 2 s.L, (.R1, d1) :: Rs2⟩
  | .mDR1 =>
      match s.R with
      | [] => some ⟨.mCL, push1nL 2 s.L, [(.R1, 0)]⟩
      | (.R01, d) :: Rs => some ⟨.mDR0, push01L (d + 1) (push1nL 1 s.L), Rs⟩
      | (.R1, 0) :: Rs => some ⟨.mER, push0_1L (push1nL 1 s.L), Rs⟩
      | (.R1, 1) :: Rs => some ⟨.mFL, push0_1L (push1nL 1 s.L), push0_1R Rs⟩
      | (.R1, d + 2) :: Rs => some ⟨.mFL, push0_1L (push1nL 1 s.L), push0_1R ((.R1, d) :: Rs)⟩
      | (.R0, d + 1) :: Rs => some ⟨.mCL, push1nL 2 s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R0, 0) :: [] => none
      | (.R0, 0) :: (.R0, _) :: _ => none
      | (.R0, 0) :: (.R01, _) :: _ => none
      | (.R0, 0) :: (.R1, d1) :: Rs2 => some ⟨.mBL, push1nL 3 s.L, (.R1, d1) :: Rs2⟩
  | .mER =>
      match s.R with
      | [] => some ⟨.mDR1, s.L, []⟩
      | (.R01, d) :: Rs => some ⟨.mER, push01L (d + 1) s.L, Rs⟩
      | (.R1, 0) :: Rs => some ⟨.mFL, s.L, push0_1R Rs⟩
      | (.R1, d + 1) :: Rs => some ⟨.mFL, s.L, push0_1R ((.R1, d) :: Rs)⟩
      | (.R0, d + 2) :: Rs => some ⟨.mCL, push1nL 2 s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R0, 1) :: [] => none
      | (.R0, 1) :: (.R0, _) :: _ => none
      | (.R0, 1) :: (.R01, _) :: _ => none
      | (.R0, 1) :: (.R1, d1) :: Rs2 => some ⟨.mBL, push1nL 3 s.L, (.R1, d1) :: Rs2⟩
      | (.R0, 0) :: [] => none
      | (.R0, 0) :: (.R0, _) :: _ => none
      | (.R0, 0) :: (.R01, _) :: _ => none
      | (.R0, 0) :: (.R1, 0) :: Rs2 => some ⟨.mDR0, push0_1L (push1nL 2 s.L), Rs2⟩
      | (.R0, 0) :: (.R1, 1) :: Rs2 => some ⟨.mER, push0nL 2 (push1nL 2 s.L), Rs2⟩
      | (.R0, 0) :: (.R1, 2) :: Rs2 => some ⟨.mFL, push0nL 2 (push1nL 2 s.L), push0_1R Rs2⟩
      | (.R0, 0) :: (.R1, d1 + 3) :: Rs2 =>
          some ⟨.mFL, push0nL 2 (push1nL 2 s.L), push0_1R ((.R1, d1) :: Rs2)⟩
  | .mBL =>
      match s.L with
      | [] => none
      | (.L1, d) :: Ls => some ⟨.mBL, Ls, push1nR (d + 1) s.R⟩
      | (.L0, _) :: _ => none
      | (.L01, 1) :: Ls => some ⟨.mDR0, push0_1L (push1nL 2 Ls), push1nR 1 s.R⟩
      | (.L01, d + 2) :: Ls => some ⟨.mDR0, push0_1L (push1nL 2 ((.L01, d) :: Ls)), push1nR 1 s.R⟩
      | (.L01, 0) :: [] => some ⟨.mDR0, [(.L01, 0)], push1nR 1 s.R⟩
      | (.L01, 0) :: (.L1, 0) :: Ls2 => some ⟨.mER, push0_1L Ls2, push1nR 2 s.R⟩
      | (.L01, 0) :: (.L1, d2 + 1) :: Ls2 => some ⟨.mER, push0_1L ((.L1, d2) :: Ls2), push1nR 2 s.R⟩
      | (.L01, 0) :: (.L0, d2) :: Ls2 => some ⟨.mDR0, push01L 1 (push0nL (d2 + 1) Ls2), push1nR 1 s.R⟩
      | (.L01, 0) :: (.L01, _) :: _ => none
  | .mCL =>
      match s.L with
      | [] => some ⟨.mDR0, [(.L01, 0)], s.R⟩
      | (.L0, d) :: Ls => some ⟨.mDR0, push01L 1 (push0nL (d + 1) Ls), s.R⟩
      | (.L01, 0) :: Ls => some ⟨.mDR0, push0_1L (push1nL 2 Ls), s.R⟩
      | (.L01, d + 1) :: Ls => some ⟨.mDR0, push0_1L (push1nL 2 ((.L01, d) :: Ls)), s.R⟩
      | (.L1, 0) :: Ls => some ⟨.mER, push0_1L Ls, push1nR 1 s.R⟩
      | (.L1, d + 1) :: Ls => some ⟨.mER, push0_1L ((.L1, d) :: Ls), push1nR 1 s.R⟩
  | .mFL =>
      match s.L with
      | [] => some ⟨.mDR1, [], push1nR 1 s.R⟩
      | (.L01, d) :: Ls => some ⟨.mFL, Ls, push01R (d + 1) s.R⟩
      | (.L0, d) :: Ls => some ⟨.mDR1, push0nL d Ls, push1nR 1 s.R⟩
      | (.L1, 1) :: Ls => some ⟨.mER, push0_1L Ls, push0_1R s.R⟩
      | (.L1, d + 2) :: Ls => some ⟨.mER, push0_1L ((.L1, d) :: Ls), push0_1R s.R⟩
      | (.L1, 0) :: Ls =>
          match s.R with
          | [] => some ⟨.mER, Ls, [(.R1, 1)]⟩
          | (.R0, dR) :: Rs => some ⟨.mER, Ls, push1nR 2 (push0nR (dR + 1) Rs)⟩
          | (.R01, 0) :: Rs => some ⟨.mER, Ls, push1nR 3 Rs⟩
          | (.R01, dR + 1) :: Rs => some ⟨.mER, Ls, (.R1, 2) :: (.R01, dR) :: Rs⟩
          | (.R1, dR) :: Rs =>
              match Ls with
              | [] => some ⟨.mBL, [], (.R1, dR + 2) :: Rs⟩
              | (.L1, _) :: _ => none
              | (.L0, _ + 1) :: _ => none
              | (.L0, 0) :: [] => none
              | (.L0, 0) :: (.L0, _) :: _ => none
              | (.L0, 0) :: (.L01, _) :: _ => none
              | (.L0, 0) :: (.L1, 0) :: Ls3 => some ⟨.mBL, push01L 1 Ls3, (.R1, dR + 2) :: Rs⟩
              | (.L0, 0) :: (.L1, 1) :: Ls3 => some ⟨.mER, push0_1L Ls3, (.R1, dR + 4) :: Rs⟩
              | (.L0, 0) :: (.L1, d3 + 2) :: Ls3 =>
                  some ⟨.mER, push0_1L ((.L1, d3) :: Ls3), (.R1, dR + 4) :: Rs⟩
              | (.L01, 0) :: Ls2 => some ⟨.mBL, Ls2, (.R1, dR + 3) :: Rs⟩
              | (.L01, 1) :: Ls2 => some ⟨.mBL, (.L01, 0) :: Ls2, (.R1, dR + 3) :: Rs⟩
              | (.L01, 2) :: Ls2 => some ⟨.mDR0, push0_1L (push1nL 2 Ls2), (.R1, dR + 4) :: Rs⟩
              | (.L01, d2 + 3) :: Ls2 =>
                  some ⟨.mDR0, push0_1L (push1nL 2 ((.L01, d2) :: Ls2)), (.R1, dR + 4) :: Rs⟩

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [], [(.R1, 0)]⟩

-- ============================================================================
-- Section 4: Machine Definition, `evalStackCfg`, & `validCanonL`/`validCanonR`
-- ============================================================================

/-- Transition function for `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD` (`797:#794 / 608:#605`). -/
def tm794 : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.left)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 3, Stmt.write 0 Dir.left)

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mDR0 => (encGuardedHalf specL s.L) {{3}}> (encGuardedHalf specR s.R)
  | .mDR1 => (([1] : List (Fin 2)) +> encGuardedHalf specL s.L) {{3}}> (encGuardedHalf specR s.R)
  | .mER => (encGuardedHalf specL s.L) {{4}}> (encGuardedHalf specR s.R)
  | .mBL => (encGuardedHalf specL s.L) <{{1}} (encGuardedHalf specR s.R)
  | .mCL => (([1] : List (Fin 2)) +> encGuardedHalf specL s.L) <{{2}} (encGuardedHalf specR s.R)
  | .mFL => (encGuardedHalf specL s.L) <{{5}} (encGuardedHalf specR s.R)

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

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

-- ============================================================================
-- Section 5: `guardSpec` <-> `validCanonL`/`validCanonR` & Side-Condition Lemmas
-- ============================================================================

lemma validCanonL_eq_guard (L : List (TokL × ℕ)) :
    validCanonL L = (checkWordStackWindows winOkL L && checkWordStackTail tailOkL L) := by
  induction L with
  | nil => rfl
  | cons r₁ rest ih =>
      rcases r₁ with ⟨t₁, d₁⟩
      cases rest with
      | nil => cases t₁ <;> rfl
      | cons r₂ rest₂ =>
          rcases r₂ with ⟨t₂, d₂⟩
          cases rest₂ with
          | nil =>
              cases t₁ <;> cases t₂ <;> rfl
          | cons r₃ rest₃ =>
              have ih' : validCanonL ((t₂, d₂) :: r₃ :: rest₃) =
                  (checkWordStackWindows winOkL ((t₂, d₂) :: r₃ :: rest₃) &&
                   checkWordStackTail tailOkL ((t₂, d₂) :: r₃ :: rest₃)) := ih
              cases t₁ <;> cases t₂ <;>
                simp [validCanonL, checkWordStackWindows, checkWordStackTail, winOkL, ih']

lemma validCanonR_eq_guard (R : List (TokR × ℕ)) :
    validCanonR R = (checkWordStackWindows winOkR R && checkWordStackTail tailOkR R) := by
  induction R with
  | nil => rfl
  | cons r₁ rest ih =>
      rcases r₁ with ⟨t₁, d₁⟩
      cases rest with
      | nil => cases t₁ <;> rfl
      | cons r₂ rest₂ =>
          rcases r₂ with ⟨t₂, d₂⟩
          cases rest₂ with
          | nil =>
              cases t₁ <;> cases t₂ <;> rfl
          | cons r₃ rest₃ =>
              have ih' : validCanonR ((t₂, d₂) :: r₃ :: rest₃) =
                  (checkWordStackWindows winOkR ((t₂, d₂) :: r₃ :: rest₃) &&
                   checkWordStackTail tailOkR ((t₂, d₂) :: r₃ :: rest₃)) := ih
              cases t₁ <;> cases t₂ <;>
                simp [validCanonR, checkWordStackWindows, checkWordStackTail, winOkR, ih']

lemma validCanonL_of_evalOneSidedValid {s : GuardedStackState StackMode TokL TokR}
    (h : evalOneSidedValid guardSpec s = true) : validCanonL s.L = true := by
  simp only [evalOneSidedValid, guardSpec, Bool.and_eq_true] at h
  rw [validCanonL_eq_guard, Bool.and_eq_true]
  exact ⟨h.1.1.1.1.2, h.1.1.2⟩

lemma validCanonR_of_evalOneSidedValid {s : GuardedStackState StackMode TokL TokR}
    (h : evalOneSidedValid guardSpec s = true) : validCanonR s.R = true := by
  simp only [evalOneSidedValid, guardSpec, Bool.and_eq_true] at h
  rw [validCanonR_eq_guard, Bool.and_eq_true]
  exact ⟨h.1.1.1.2, h.1.2⟩

lemma headOkL_of_evalOneSidedValid {s : GuardedStackState StackMode TokL TokR}
    (h : evalOneSidedValid guardSpec s = true) :
    headOkL s.mode ((s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  simp only [evalOneSidedValid, guardSpec, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

lemma headOkR_of_evalOneSidedValid {s : GuardedStackState StackMode TokL TokR}
    (h : evalOneSidedValid guardSpec s = true) :
    headOkR s.mode ((s.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  simp only [evalOneSidedValid, guardSpec, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

lemma dfaOk_of_evalOneSidedValid {s : GuardedStackState StackMode TokL TokR}
    (h : evalOneSidedValid guardSpec s = true) :
    evalOneSidedDfa dfaL s.mode s.L s.R = true := by
  simp only [evalOneSidedValid, guardSpec, Bool.and_eq_true] at h
  exact h.2

lemma evalOneSidedValid_of_parts {s : GuardedStackState StackMode TokL TokR}
    (hHL : headOkL s.mode ((s.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hHR : headOkR s.mode ((s.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hL : validCanonL s.L = true)
    (hR : validCanonR s.R = true)
    (hD : evalOneSidedDfa dfaL s.mode s.L s.R = true) :
    evalOneSidedValid guardSpec s = true := by
  rw [validCanonL_eq_guard, Bool.and_eq_true] at hL
  rw [validCanonR_eq_guard, Bool.and_eq_true] at hR
  simp only [evalOneSidedValid, guardSpec, hHL, hHR, hL.1, hL.2, hR.1, hR.2, hD, Bool.and_self]

lemma valid_s₀ : evalOneSidedValid guardSpec s₀ = true := rfl

lemma mFL_R_ne_R1 {L : List (TokL × ℕ)} {d : ℕ} {Rs : List (TokR × ℕ)}
    (h : evalOneSidedValid guardSpec ⟨.mFL, L, (.R1, d) :: Rs⟩ = true) : False := by
  have hHR := headOkR_of_evalOneSidedValid h
  simp [headOkR] at hHR


lemma mDR0_head_L01 {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (h : evalOneSidedValid guardSpec ⟨.mDR0, L, R⟩ = true) :
    ∃ d Ls, L = (.L01, d) :: Ls := by
  have hH := headOkL_of_evalOneSidedValid h
  cases L with
  | nil => simp [headOkL] at hH
  | cons r Ls =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 => exact ⟨d, Ls, rfl⟩
      | L0 => simp [headOkL] at hH
      | L1 => simp [headOkL] at hH

lemma stepL0Nat_lt (q : Fin 39) : stepL0Nat q.val < 39 := by
  revert q; decide

lemma stepL1Nat_lt (q : Fin 39) : stepL1Nat q.val < 39 := by
  revert q; decide

lemma toFin39_val {n : ℕ} (hn : n < 39) : (toFin39 n).val = n := by
  simp [toFin39, hn]

private lemma mFL_nil_rejects_L1_2 :
    ∀ q : Fin 39, dfaAccL ⟨25, by decide⟩ (toFin39 (stepL1Nat (stepL1Nat q.val))) = false := by
  decide

private lemma mFL_nil_rejects_L1_3 :
    ∀ q : Fin 39, dfaAccL ⟨25, by decide⟩ (toFin39 (stepL1Nat (stepL1Nat (stepL1Nat q.val)))) = false := by
  decide

private lemma mFL_nil_rejects_L1_4 :
    ∀ q : Fin 39,
      dfaAccL ⟨25, by decide⟩ (toFin39 (stepL1Nat (stepL1Nat (stepL1Nat (stepL1Nat q.val))))) = false := by
  decide

private lemma mFL_nil_rejects_dead :
    dfaAccL ⟨25, by decide⟩ ⟨19, by decide⟩ = false := by
  decide

lemma mFL_R_ne_nil_of_L1_succ {d : ℕ} {Ls : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (h : evalOneSidedValid guardSpec ⟨.mFL, (.L1, d + 1) :: Ls, R⟩ = true) :
    R ≠ [] := by
  intro hR
  subst hR
  have hD := dfaOk_of_evalOneSidedValid h
  simp only [evalOneSidedDfa, dfaL, List.take_nil, List.map_nil, List.drop_nil,
    List.isEmpty_nil, Bool.not_true, List.foldr_cons] at hD
  have hseed : dfaSeedL .mFL [] false = ⟨25, by decide⟩ := rfl
  rw [hseed] at hD
  set q := Ls.foldr (fun f q => dfaStepL q (f.1, tagWordStackCount f.2)) 0
  have hD' : dfaAccL ⟨25, by decide⟩ (dfaStepL q (.L1, tagWordStackCount (d + 1))) = true := hD
  match d with
  | 0 =>
      have hbad := mFL_nil_rejects_L1_2 q
      change dfaAccL ⟨25, by decide⟩ (toFin39 (stepL1Nat (stepL1Nat q.val))) = true at hD'
      rw [hbad] at hD'; cases hD'
  | 1 =>
      have hbad := mFL_nil_rejects_L1_3 q
      change dfaAccL ⟨25, by decide⟩ (toFin39 (stepL1Nat (stepL1Nat (stepL1Nat q.val)))) = true at hD'
      rw [hbad] at hD'; cases hD'
  | 2 =>
      have hbad := mFL_nil_rejects_L1_4 q
      change dfaAccL ⟨25, by decide⟩
        (toFin39 (stepL1Nat (stepL1Nat (stepL1Nat (stepL1Nat q.val))))) = true at hD'
      rw [hbad] at hD'; cases hD'
  | k + 3 =>
      have hstep : dfaStepL q (.L1, tagWordStackCount (k + 3 + 1)) = ⟨19, by decide⟩ := by
        simp [dfaStepL, dfaStepLNat, tagWordStackCount, toFin39]
      rw [hstep, mFL_nil_rejects_dead] at hD'
      cases hD'

-- ============================================================================
-- Section 6: Shared `ListBlank`, Bit-Length, & Encoding Helpers
-- ============================================================================

lemma list_pow_zero (w : List (Fin 2)) : w ^ (0 : ℕ) = [] := rfl
lemma list_pow_one (w : List (Fin 2)) : w ^ (1 : ℕ) = w := List.append_nil w
lemma list_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl

lemma list_pow_add (w : List (Fin 2)) (a b : ℕ) : w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ a ih =>
      rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

lemma list_pow_len (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero]
  | succ n ih =>
      rw [list_pow_succ_left, List.length_append, ih]
      ring

lemma append_assoc_lb (u v : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (u ++ v) +> t = u +> (v +> t) := by
  induction u with
  | nil => rfl
  | cons a us ih =>
      change a >> ((us ++ v) +> t) = a >> (us +> (v +> t))
      rw [ih]

lemma zero_cons_default_lb : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default :=
  zero_cons_default

lemma zeros_pow_default (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2))) = default
      rw [ih, zero_cons_default_lb]

lemma cons_inj_lb {a b : Fin 2} {s t : ListBlank (Fin 2)}
    (h : a >> s = b >> t) : a = b ∧ s = t := by
  constructor
  · have h1 := congrArg ListBlank.head h
    simpa [ListBlank.head_cons] using h1
  · have h2 := congrArg ListBlank.tail h
    simpa [ListBlank.tail_cons] using h2

lemma frameLenL_L01 (d : ℕ) : guardedFrameBitLen specL (.L01, d) = 2 * (d + 1) := by
  simp [guardedFrameBitLen, specL]
lemma frameLenL_L0 (d : ℕ) : guardedFrameBitLen specL (.L0, d) = d + 2 := by
  simp [guardedFrameBitLen, specL]
lemma frameLenL_L1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  simp [guardedFrameBitLen, specL]

lemma frameLenR_R01 (d : ℕ) : guardedFrameBitLen specR (.R01, d) = 2 * (d + 1) := by
  simp [guardedFrameBitLen, specR]
lemma frameLenR_R0 (d : ℕ) : guardedFrameBitLen specR (.R0, d) = d + 2 := by
  simp [guardedFrameBitLen, specR]
lemma frameLenR_R1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  simp [guardedFrameBitLen, specR]

lemma strideL_L01 : specL.stride .L01 = 1 := rfl
lemma strideL_L0  : specL.stride .L0  = 1 := rfl
lemma strideL_L1  : specL.stride .L1  = 1 := rfl
lemma bodyLenL_L01 : (specL.word .L01).length = 2 := rfl
lemma bodyLenL_L0  : (specL.word .L0).length  = 1 := rfl
lemma bodyLenL_L1  : (specL.word .L1).length  = 1 := rfl

lemma strideR_R01 : specR.stride .R01 = 1 := rfl
lemma strideR_R0  : specR.stride .R0  = 1 := rfl
lemma strideR_R1  : specR.stride .R1  = 1 := rfl
lemma bodyLenR_R01 : (specR.word .R01).length = 2 := rfl
lemma bodyLenR_R0  : (specR.word .R0).length  = 1 := rfl
lemma bodyLenR_R1  : (specR.word .R1).length  = 1 := rfl

lemma encL_nil : encGuardedHalf specL ([] : List (TokL × ℕ)) = default := rfl
lemma encL_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: Ls) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls := by
  simp [encGuardedHalf, specL]
lemma encL_L0 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: Ls) =
      (([0] : List (Fin 2)) ^ (d + 2)) +> encGuardedHalf specL Ls := by
  simp [encGuardedHalf, specL]
lemma encL_L1 (d : ℕ) (Ls : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: Ls) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL Ls := by
  simp [encGuardedHalf, specL]

lemma encR_nil : encGuardedHalf specR ([] : List (TokR × ℕ)) = default := rfl
lemma encR_R01 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R01, d) :: Rs) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs := by
  simp [encGuardedHalf, specR]
lemma encR_R0 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: Rs) =
      (([0] : List (Fin 2)) ^ (d + 2)) +> encGuardedHalf specR Rs := by
  simp [encGuardedHalf, specR]
lemma encR_R1 (d : ℕ) (Rs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: Rs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR Rs := by
  simp [encGuardedHalf, specR]

lemma bitLen_cons {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (r : Tok × ℕ) (xs : List (Tok × ℕ)) :
    guardedStackBitLen spec (r :: xs) = guardedFrameBitLen spec r + guardedStackBitLen spec xs := rfl

lemma bitLen_nil {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) :
    guardedStackBitLen spec [] = 0 := rfl

lemma gsEffCushionLen_nilL (L : List (TokL × ℕ)) :
    gsEffCushionLen specL ([] : List (Fin 2)) L = 0 := by
  cases L <;> rfl

lemma gsEffCushionLen_oneL (L : List (TokL × ℕ)) :
    gsEffCushionLen specL ([1] : List (Fin 2)) L = 1 := by
  cases L <;> rfl

lemma gsEffCushionLen_nilR (R : List (TokR × ℕ)) :
    gsEffCushionLen specR ([] : List (Fin 2)) R = 0 := by
  cases R <;> rfl

-- ============================================================================
-- Section 7: Push Combinator Soundness (`validCanon*`, `enc*`, `bitLen*`)
-- ============================================================================

lemma validCanonL_tail {r : TokL × ℕ} {Ls : List (TokL × ℕ)}
    (h : validCanonL (r :: Ls) = true) : validCanonL Ls = true := by
  rcases r with ⟨t, d⟩
  cases Ls with
  | nil => rfl
  | cons r₂ rest =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t <;> cases t₂ <;> simp [validCanonL] at h ⊢ <;> exact h

lemma validCanonL_of_L0_cons {d : ℕ} {Ls : List (TokL × ℕ)}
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

lemma validCanonL_push01L (n : ℕ) {L : List (TokL × ℕ)} (h : validCanonL L = true) :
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

lemma encL_push01L (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push01L n L) =
      (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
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

lemma bitLen_push01L (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push01L n L) = 2 * n + guardedStackBitLen specL L := by
  cases n with
  | zero => simp [push01L]
  | succ n' =>
      cases L with
      | nil => simp [push01L, bitLen_cons, bitLen_nil, frameLenL_L01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 => simp [push01L, bitLen_cons, frameLenL_L01]; omega
          | L0 => simp [push01L, bitLen_cons, frameLenL_L01]
          | L1 => simp [push01L, bitLen_cons, frameLenL_L01]

lemma validCanonL_push1nL (n : ℕ) {L : List (TokL × ℕ)} (h : validCanonL L = true) :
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

lemma encL_push1nL (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push1nL n L) =
      (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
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

lemma bitLen_push1nL (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push1nL n L) = n + guardedStackBitLen specL L := by
  cases n with
  | zero => simp [push1nL]
  | succ n' =>
      cases L with
      | nil => simp [push1nL, bitLen_cons, bitLen_nil, frameLenL_L1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 => simp [push1nL, bitLen_cons, frameLenL_L1]; omega
          | L0 => simp [push1nL, bitLen_cons, frameLenL_L1]
          | L01 => simp [push1nL, bitLen_cons, frameLenL_L1]

lemma push1nL_head_L1 (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ d' rest', push1nL (n + 1) L = (.L1, d') :: rest' := by
  cases L with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact ⟨d + n + 1, rest, rfl⟩
      | L0 => exact ⟨n, (.L0, d) :: rest, rfl⟩
      | L01 => exact ⟨n, (.L01, d) :: rest, rfl⟩

lemma push01L_head_L01 (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ d' rest', push01L (n + 1) L = (.L01, d') :: rest' := by
  cases L with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 => exact ⟨d + n + 1, rest, rfl⟩
      | L0 => exact ⟨n, (.L0, d) :: rest, rfl⟩
      | L1 => exact ⟨n, (.L1, d) :: rest, rfl⟩

lemma validCanonL_push0_1L {L : List (TokL × ℕ)} (h : validCanonL L = true) :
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

lemma encL_push0_1L (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push0_1L L) = (0 : Fin 2) >> encGuardedHalf specL L := by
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

lemma bitLen_push0_1L (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push0_1L L) =
      if L = [] then 0 else 1 + guardedStackBitLen specL L := by
  cases L with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 => simp [push0_1L, bitLen_cons, frameLenL_L0]; try omega
      | L1 =>
          cases d with
          | zero => simp [push0_1L, bitLen_push01L, bitLen_cons, frameLenL_L1]; try omega
          | succ d' => simp [push0_1L, bitLen_cons, frameLenL_L01, frameLenL_L1]; try omega
      | L01 =>
          cases d with
          | zero => simp [push0_1L, bitLen_cons, frameLenL_L0, frameLenL_L01, bitLen_push1nL]; try omega
          | succ d' => simp [push0_1L, bitLen_cons, frameLenL_L0, frameLenL_L1, frameLenL_L01]; try omega

lemma validCanonL_push0nL (n : ℕ) {L : List (TokL × ℕ)} (h : validCanonL L = true) :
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

lemma encL_push0nL (n : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (push0nL n L) =
      (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specL L := by
  match n with
  | 0 => rfl
  | 1 => simpa [push0nL, list_pow_one] using encL_push0_1L L
  | m + 2 =>
      cases L with
      | nil => simp [push0nL, encL_nil]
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

lemma bitLen_push0nL (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push0nL n L) =
      if L = [] then 0 else n + guardedStackBitLen specL L := by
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
          | L0 => simp [push0nL, bitLen_cons, frameLenL_L0]; try omega
          | L1 => simp [push0nL, bitLen_cons, frameLenL_L0]
          | L01 =>
              cases d with
              | zero => simp [push0nL, bitLen_cons, frameLenL_L0, frameLenL_L01, bitLen_push1nL]; try omega
              | succ d' => simp [push0nL, bitLen_cons, frameLenL_L0, frameLenL_L1, frameLenL_L01]; try omega

lemma validCanonR_tail {r : TokR × ℕ} {Rs : List (TokR × ℕ)}
    (h : validCanonR (r :: Rs) = true) : validCanonR Rs = true := by
  rcases r with ⟨t, d⟩
  cases Rs with
  | nil => rfl
  | cons r₂ rest =>
      rcases r₂ with ⟨t₂, d₂⟩
      cases t <;> cases t₂ <;> simp [validCanonR] at h ⊢ <;> exact h

lemma validCanonR_of_R0_cons {d : ℕ} {Rs : List (TokR × ℕ)}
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

lemma validCanonR_push01R (n : ℕ) {R : List (TokR × ℕ)} (h : validCanonR R = true) :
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

lemma encR_push01R (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push01R n R) =
      (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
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

lemma bitLen_push01R (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (push01R n R) = 2 * n + guardedStackBitLen specR R := by
  cases n with
  | zero => simp [push01R]
  | succ n' =>
      cases R with
      | nil => simp [push01R, bitLen_cons, bitLen_nil, frameLenR_R01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 => simp [push01R, bitLen_cons, frameLenR_R01]; omega
          | R0 => simp [push01R, bitLen_cons, frameLenR_R01]
          | R1 => simp [push01R, bitLen_cons, frameLenR_R01]

lemma validCanonR_push1nR (n : ℕ) {R : List (TokR × ℕ)} (h : validCanonR R = true) :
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

lemma encR_push1nR (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push1nR n R) =
      (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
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

lemma bitLen_push1nR (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (push1nR n R) = n + guardedStackBitLen specR R := by
  cases n with
  | zero => simp [push1nR]
  | succ n' =>
      cases R with
      | nil => simp [push1nR, bitLen_cons, bitLen_nil, frameLenR_R1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp [push1nR, bitLen_cons, frameLenR_R1]; omega
          | R0 => simp [push1nR, bitLen_cons, frameLenR_R1]
          | R01 => simp [push1nR, bitLen_cons, frameLenR_R1]

lemma push1nR_head_R1 (n : ℕ) (R : List (TokR × ℕ)) :
    ∃ d' rest', push1nR (n + 1) R = (.R1, d') :: rest' := by
  cases R with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => exact ⟨d + n + 1, rest, rfl⟩
      | R0 => exact ⟨n, (.R0, d) :: rest, rfl⟩
      | R01 => exact ⟨n, (.R01, d) :: rest, rfl⟩

lemma push01R_head_R01 (n : ℕ) (R : List (TokR × ℕ)) :
    ∃ d' rest', push01R (n + 1) R = (.R01, d') :: rest' := by
  cases R with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R01 => exact ⟨d + n + 1, rest, rfl⟩
      | R0 => exact ⟨n, (.R0, d) :: rest, rfl⟩
      | R1 => exact ⟨n, (.R1, d) :: rest, rfl⟩

lemma validCanonR_push0_1R {R : List (TokR × ℕ)} (h : validCanonR R = true) :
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

lemma encR_push0_1R (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push0_1R R) = (0 : Fin 2) >> encGuardedHalf specR R := by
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

lemma bitLen_push0_1R (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (push0_1R R) =
      if R = [] then 0 else 1 + guardedStackBitLen specR R := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 => simp [push0_1R, bitLen_cons, frameLenR_R0]; try omega
      | R1 =>
          cases d with
          | zero => simp [push0_1R, bitLen_push01R, bitLen_cons, frameLenR_R1]; try omega
          | succ d' => simp [push0_1R, bitLen_cons, frameLenR_R01, frameLenR_R1]; try omega
      | R01 =>
          cases d with
          | zero => simp [push0_1R, bitLen_cons, frameLenR_R0, frameLenR_R01, bitLen_push1nR]; try omega
          | succ d' => simp [push0_1R, bitLen_cons, frameLenR_R0, frameLenR_R1, frameLenR_R01]; try omega

lemma validCanonR_push0nR (n : ℕ) {R : List (TokR × ℕ)} (h : validCanonR R = true) :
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

lemma encR_push0nR (n : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (push0nR n R) =
      (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specR R := by
  match n with
  | 0 => rfl
  | 1 => simpa [push0nR, list_pow_one] using encR_push0_1R R
  | m + 2 =>
      cases R with
      | nil => simp [push0nR, encR_nil]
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

lemma bitLen_push0nR (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (push0nR n R) =
      if R = [] then 0 else n + guardedStackBitLen specR R := by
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
          | R0 => simp [push0nR, bitLen_cons, frameLenR_R0]; try omega
          | R1 => simp [push0nR, bitLen_cons, frameLenR_R0]
          | R01 =>
              cases d with
              | zero => simp [push0nR, bitLen_cons, frameLenR_R0, frameLenR_R01, bitLen_push1nR]; try omega
              | succ d' => simp [push0nR, bitLen_cons, frameLenR_R0, frameLenR_R1, frameLenR_R01]; try omega


lemma headOkL_mDR0_of_L01 (d : ℕ) (Ls : List (TokL × ℕ)) :
    headOkL .mDR0 ((((.L01, d) :: Ls).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := rfl

lemma headOkL_mDR0_push01L (n : ℕ) (L : List (TokL × ℕ)) :
    headOkL .mDR0 (((push01L (n + 1) L).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  obtain ⟨d', rest', heq⟩ := push01L_head_L01 n L
  rw [heq]; rfl

lemma headOkL_mDR0_push0_1L_push1nL2 (L : List (TokL × ℕ)) :
    headOkL .mDR0 (((push0_1L (push1nL 2 L)).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases L with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t <;> rfl

lemma push1nL_succ_ne_nil (n : ℕ) (L : List (TokL × ℕ)) : push1nL (n + 1) L ≠ [] := by
  obtain ⟨d', rest', heq⟩ := push1nL_head_L1 n L
  rw [heq]; exact List.cons_ne_nil _ _

lemma bitLen_push0_1L_push1nL (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (push0_1L (push1nL (n + 1) L)) = n + 2 + guardedStackBitLen specL L := by
  rw [bitLen_push0_1L, if_neg (push1nL_succ_ne_nil n L), bitLen_push1nL]
  omega

lemma headOkR_mFL_push0_1R (R : List (TokR × ℕ)) :
    headOkR .mFL (((push0_1R R).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases R with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 => rfl
      | R1 =>
          cases d with
          | zero =>
              obtain ⟨d', rest', heq⟩ := push01R_head_R01 0 rest
              simp [push0_1R, heq, headOkR]
          | succ _ => rfl
      | R01 =>
          cases d with
          | zero => rfl
          | succ _ => rfl

lemma headOkR_mFL_push01R (n : ℕ) (R : List (TokR × ℕ)) :
    headOkR .mFL (((push01R (n + 1) R).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  obtain ⟨d', rest', heq⟩ := push01R_head_R01 n R
  rw [heq]; rfl

end BusyBeaver.M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD
