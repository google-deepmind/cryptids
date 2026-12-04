/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Cert

/-!
# Busy Beaver Machine `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Defs`
and defines `target_tm` for `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 0 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 4, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# Machine (`1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---`) — Official One-Sided Word-Stack Reduction

Standalone kernel-verified `HasOneSidedWordStackReduction target_tm` (`Option B`) witness:
- **6 nullary control modes (`StackMode`, 6 ≤ 6):** `mAR`, `mBR0`, `mBR1`, `mCL`, `mDR`, `mEL`,
  eliminating raw halting control state `q_elim = 5` (`F`). Splitting `B>` into `mBR0` (`modePfxR = []`,
  head bit `0`) and `mBR1` (`modePfxR = [1]`, head bit `1`) exposes `(.w4, d)` directly at the top
  of `R` for immediate `PopsTop` word-run sweep emission.
- **Bare `stride = 1, offset = 1, base = []` word alphabets (`3 ≤ 5` on `L`, `4 ≤ 5` on `R`):**
  - `TokL`: `z = [0]`, `o = [1]`, **`w = [0, 1, 1, 1]`** (designated `tL`).
  - `TokR`: `z = [0]`, `o = [1]`, `w2 = [0, 1]`, **`w4 = [0, 0, 0, 1]`** (designated `tR`).
- **One-sided `K = 4` right-tape bottom-up DFA (`ndDfaStates = 22 ≤ 47`, `Fin 23`, 20 reachable
  states `{0..19}` + dead state `16`):** zero-fixed-point (`stepR0Nat 0 = 0`), seeded strictly from
  `(mode, L.take 4)` via `tagWordStackCount` (`4` leading left tape bits in `Fin 16`, ZERO global `L`
  DFA and ZERO `L × R` bilateral table!). Certifies `IsTrulyNowhereDenseFamily` on `.rightSide` via
  the absorbing dead factor **`[0, 1, 1, 1, 1, 0, 1]`**.
- **Exact `step_none_halts` (`n_h ≤ 3 ≤ 64`):** `mBR1` on `.o` (`n_h = 1`), `mAR` on `.w2(0) :: .o`
  (`n_h = 2`), and `mDR` on `.z(1) :: .o(d+1)` (`n_h = 3`).
- **Real blank-tape orbit witnesses:** all `6` modes visited by step `6 ≤ 2048`; total growth
  `s_27 → s_88` (`12 → 24` bits); right-side growth `s_37 → s_134` (`13 → 25` bits);
  `orbit_word_sweep_R` (`tR = .w4, d = 3, PopsTop`) at **`k_orbR = 190 ≤ 16384`**;
  `orbit_word_sweep_L` (`tL = .w, d = 3, PopsTop`) at **`k_orbL = 198 ≤ 16384`**.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- (Strictly isolated for structural isolation: ZERO reference between
--  `guardSpec` and `stepStack`, ZERO TM/tape/ListBlank/excluded-middle symbols!)
-- ============================================================================

/-- Six nullary head modes over raw control states `{A=0, B=1, C=2, D=3, E=4}`.
    Eliminates raw control state `5` (`F`). `mBR0` covers `B>` on `0`, `mBR1` covers `B>` on `1`. -/
inductive StackMode where
  | mAR
  | mBR0
  | mBR1
  | mCL
  | mDR
  | mEL
  deriving DecidableEq, Repr

/-- Left half-tape word-stack tokens (all `stride = 1, offset = 1`, `base = []`). -/
inductive TokL where
  | z
  | o
  | w
  deriving DecidableEq, Repr

/-- Right half-tape word-stack tokens (all `stride = 1, offset = 1`, `base = []`). -/
inductive TokR where
  | z
  | o
  | w2
  | w4
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .z => [0]
    | .o => [1]
    | .w => [0, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .z => [0]
    | .o => [1]
    | .w2 => [0, 1]
    | .w4 => [0, 0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAR => true
  | .mBR0 => true
  | .mBR1 => true
  | .mCL => false
  | .mDR => true
  | .mEL => false

def modePfxL (_ : StackMode) : List (Fin 2) := []

def modePfxR : StackMode → List (Fin 2)
  | .mBR1 => [1]
  | _ => []

-- ----- Isolated `guardSpec` subtree (NO reference to `stepStack` helpers) -----

def headOkL (_ : StackMode) (_ : List (TokL × WordStackCountTag)) : Bool := true

def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | .mBR0, (.o, _) :: _ => false
  | _, _ => true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.z, _), (.z, _), _ => false
  | (.z, _), (.w, _), _ => false
  | (.z, (c₁, _)), (.o, (c₂, _)), _ =>
      if Nat.beq c₁.val 0 then Nat.blt c₂.val 2 else true
  | (.o, _), (.o, _), _ => false
  | (.w, _), (.w, _), _ => false
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.z, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.z, (c₁, _)), (.o, _), _ => !(Nat.beq c₁.val 0 || Nat.beq c₁.val 2)
  | (.z, _), _, _ => false
  | (.o, _), (.o, _), _ => false
  | (.w2, _), (.w2, _), _ => false
  | (.w4, _), (.w4, _), _ => false
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.z, _) => false
  | _ => true

def pow2Table (r : ℕ) : ℕ :=
  if Nat.blt r 20 then (if Nat.blt r 10 then (if Nat.blt r 5 then (if Nat.blt r 2 then (if Nat.blt r 1 then 1 else 2) else (if Nat.blt r 3 then 4 else (if Nat.blt r 4 then 8 else 16))) else (if Nat.blt r 7 then (if Nat.blt r 6 then 32 else 64) else (if Nat.blt r 8 then 128 else (if Nat.blt r 9 then 256 else 512)))) else (if Nat.blt r 15 then (if Nat.blt r 12 then (if Nat.blt r 11 then 1024 else 2048) else (if Nat.blt r 13 then 4096 else (if Nat.blt r 14 then 8192 else 16384))) else (if Nat.blt r 17 then (if Nat.blt r 16 then 32768 else 65536) else (if Nat.blt r 18 then 131072 else (if Nat.blt r 19 then 262144 else 524288))))) else 1048576

def bitAt (m r : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div m (pow2Table r)) 2) 1

def stepR0Nat (s : ℕ) : ℕ :=
  if Nat.blt s 20 then (if Nat.blt s 10 then (if Nat.blt s 5 then (if Nat.blt s 2 then (if Nat.blt s 1 then 0 else 2) else (if Nat.blt s 3 then 4 else (if Nat.blt s 4 then 6 else 8))) else (if Nat.blt s 7 then (if Nat.blt s 6 then 10 else 12) else (if Nat.blt s 8 then 6 else (if Nat.blt s 9 then 15 else 10)))) else (if Nat.blt s 15 then (if Nat.blt s 12 then (if Nat.blt s 11 then 4 else 6) else (if Nat.blt s 13 then 12 else (if Nat.blt s 14 then 8 else 16))) else (if Nat.blt s 17 then (if Nat.blt s 16 then 8 else 16) else (if Nat.blt s 18 then 18 else (if Nat.blt s 19 then 4 else 6))))) else 16

def stepR1Nat (s : ℕ) : ℕ :=
  if Nat.blt s 20 then (if Nat.blt s 10 then (if Nat.blt s 5 then (if Nat.blt s 2 then (if Nat.blt s 1 then 1 else 3) else (if Nat.blt s 3 then 5 else (if Nat.blt s 4 then 7 else 9))) else (if Nat.blt s 7 then (if Nat.blt s 6 then 11 else 13) else (if Nat.blt s 8 then 14 else (if Nat.blt s 9 then 13 else 11)))) else (if Nat.blt s 15 then (if Nat.blt s 12 then (if Nat.blt s 11 then 9 else 7) else (if Nat.blt s 13 then 9 else (if Nat.blt s 14 then 11 else 16))) else (if Nat.blt s 17 then (if Nat.blt s 16 then 17 else 16) else (if Nat.blt s 18 then 19 else (if Nat.blt s 19 then 13 else 19))))) else 16

def stepRWord : TokR → ℕ → ℕ
  | .z, s => stepR0Nat s
  | .o, s => stepR1Nat s
  | .w2, s => stepR0Nat (stepR1Nat s)
  | .w4, s => stepR0Nat (stepR0Nat (stepR0Nat (stepR1Nat s)))

def iterNat (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => f (iterNat f k s)

def redExpRTag : TokR → WordStackCountTag → ℕ
  | .z, (c, isEven) =>
      if Nat.blt c.val 3 then c.val + 1 else if isEven then 3 else 4
  | .o, (c, _) => c.val + 1
  | .w2, (c, _) => if Nat.beq c.val 0 then 1 else 2
  | .w4, (c, _) => if Nat.beq c.val 0 then 1 else 2

def tagBitAt : List (TokL × WordStackCountTag) → ℕ → ℕ
  | [], _ => 0
  | (.z, (c, _)) :: rest, i =>
      if Nat.blt i (c.val + 1) then 0 else tagBitAt rest (i - (c.val + 1))
  | (.o, (c, _)) :: rest, i =>
      if Nat.blt i (c.val + 1) then 1 else tagBitAt rest (i - (c.val + 1))
  | (.w, _) :: _, i =>
      if Nat.beq (Nat.mod i 4) 0 then 0 else 1

def l4OfTags (tags : List (TokL × WordStackCountTag)) : ℕ :=
  tagBitAt tags 0 + 2 * tagBitAt tags 1 + 4 * tagBitAt tags 2 + 8 * tagBitAt tags 3

def seedIdxNat (m : StackMode) (l4 : ℕ) : ℕ :=
  match m with
  | .mAR => (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 1 else 2) else (if Nat.blt l4 3 then 0 else 3)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 0 else 2) else (if Nat.blt l4 7 then 0 else 3))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 0 else 2) else (if Nat.blt l4 11 then 0 else 2)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 0 else 4) else (if Nat.blt l4 15 then 0 else 3))))
  | .mBR0 => (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 0 else 5) else (if Nat.blt l4 3 then 0 else 6)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 0 else 7) else (if Nat.blt l4 7 then 0 else 6))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 0 else 7) else (if Nat.blt l4 11 then 0 else 6)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 0 else 7) else (if Nat.blt l4 15 then 0 else 8))))
  | .mBR1 => (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 0 else 9) else (if Nat.blt l4 3 then 0 else 10)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 0 else 9) else (if Nat.blt l4 7 then 0 else 10))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 0 else 9) else (if Nat.blt l4 11 then 0 else 10)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 0 else 9) else (if Nat.blt l4 15 then 0 else 11))))
  | .mCL => (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 12 else 13) else (if Nat.blt l4 3 then 14 else 15)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 14 else 16) else (if Nat.blt l4 7 then 14 else 17))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 12 else 16) else (if Nat.blt l4 11 then 14 else 15)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 14 else 16) else (if Nat.blt l4 15 then 14 else 18))))
  | .mDR => (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 2 else 0) else (if Nat.blt l4 3 then 3 else 0)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 2 else 6) else (if Nat.blt l4 7 then 3 else 0))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 2 else 0) else (if Nat.blt l4 11 then 2 else 0)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 19 else 6) else (if Nat.blt l4 15 then 3 else 0))))
  | .mEL => (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 20 else 9) else (if Nat.blt l4 3 then 21 else 22)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 20 else 9) else (if Nat.blt l4 7 then 21 else 22))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 20 else 9) else (if Nat.blt l4 11 then 21 else 9)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 20 else 11) else (if Nat.blt l4 15 then 21 else 22))))

def accMaskTable (q : ℕ) : ℕ :=
  if Nat.blt q 23 then (if Nat.blt q 11 then (if Nat.blt q 5 then (if Nat.blt q 2 then (if Nat.blt q 1 then 0 else 1) else (if Nat.blt q 3 then 983039 else (if Nat.blt q 4 then 540800 else 540808))) else (if Nat.blt q 8 then (if Nat.blt q 6 then 172579 else (if Nat.blt q 7 then 966655 else 172578)) else (if Nat.blt q 9 then 40992 else (if Nat.blt q 10 then 300373 else 966527)))) else (if Nat.blt q 17 then (if Nat.blt q 14 then (if Nat.blt q 12 then 262468 else (if Nat.blt q 13 then 657546 else 698923)) else (if Nat.blt q 15 then 657544 else (if Nat.blt q 16 then 964471 else 698922))) else (if Nat.blt q 20 then (if Nat.blt q 18 then 955733 else (if Nat.blt q 19 then 688128 else 673928)) else (if Nat.blt q 21 then 256 else (if Nat.blt q 22 then 263428 else 262464))))) else 0

def toFin23 (n : ℕ) : Fin 23 :=
  ⟨n % 23, Nat.mod_lt n (Nat.zero_lt_succ 22)⟩

/-- Right-side bottom-up 20-state DFA (`ndDfaStates = 22 ≤ 47`, `Fin 23` accommodates all
    23 distinct acceptance bitmasks across the 6 modes including empty mask `0`). -/
def dfaR : OneSidedWordStackDfa StackMode TokR TokL 22 where
  topDown := false
  seed := fun m tagL _ => toFin23 (seedIdxNat m (l4OfTags tagL))
  step := fun q f => toFin23 (iterNat (stepRWord f.1) (redExpRTag f.1 f.2) q.val)
  acc := fun qSeed qTop => bitAt (accMaskTable qSeed.val) qTop.val

/-- Data-driven one-sided word-stack guard (`Option B`, `ndDfaStates = 22 ≤ 47`). -/
def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 22 where
  headOkL := headOkL
  headOkR := headOkR
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .rightSide dfaR

-- ----- Isolated `stepStack` subtree (NO reference to `guardSpec` helpers) -----

def peelL (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def peelR (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def pushOL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.o, d) :: rest => (.o, d + n + 1) :: rest
  | n + 1, L => (.o, n) :: L

def pushWL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.w, d) :: rest => (.w, d + n + 1) :: rest
  | n + 1, L => (.w, n) :: L

def pushZL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | _ + 1, [] => []
  | n + 1, (.z, d) :: rest => (.z, d + n + 1) :: rest
  | n + 1, (.w, d) :: rest => (.z, n + 1) :: pushOL 3 (peelL .w d rest)
  | 1, (.o, d + 2) :: rest =>
      match d with
      | 0 => pushWL 1 rest
      | d' + 1 => pushWL 1 ((.o, d') :: rest)
  | n + 1, (.o, d) :: rest => (.z, n) :: (.o, d) :: rest

def pushOR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.o, d) :: rest => (.o, d + n + 1) :: rest
  | n + 1, R => (.o, n) :: R

def pushW2R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.w2, d) :: rest => (.w2, d + n + 1) :: rest
  | n + 1, R => (.w2, n) :: R

def pushW4R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.w4, d) :: rest => (.w4, d + n + 1) :: rest
  | n + 1, R => (.w4, n) :: R

def pushZR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _ + 1, [] => []
  | 1, (.o, d) :: rest => pushW2R 1 (peelR .o d rest)
  | 3, (.o, d) :: rest => pushW4R 1 (peelR .o d rest)
  | n + 1, (.o, d) :: rest => (.z, n) :: (.o, d) :: rest
  | 1, (.z, 1) :: (.o, d₂) :: rest => pushW4R 1 (peelR .o d₂ rest)
  | n + 1, (.z, d) :: rest => (.z, d + n + 1) :: rest
  | 2, (.w2, d) :: rest => pushW4R 1 (peelR .w2 d rest)
  | n + 1, (.w2, d) :: rest => (.z, n + 1) :: pushOR 1 (peelR .w2 d rest)
  | n + 1, (.w4, d) :: rest => (.z, n + 3) :: pushOR 1 (peelR .w4 d rest)

def stepAZeroL : List (TokL × ℕ) → Option (List (TokL × ℕ))
  | [] => some [(.o, 0)]
  | (.z, d) :: rest => some (pushOL 1 (pushZL d rest))
  | (.w, d) :: rest => some (pushOL 4 (peelL .w d rest))
  | (.o, _) :: _ => none

abbrev SState := GuardedStackState StackMode TokL TokR

/-- Pure computable symbolic macro-step (zero TM, tape, or `guardSpec` dependency). -/
def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mCL =>
    match s.L with
    | [] => some ⟨.mAR, [(.o, 0)], pushOR 1 s.R⟩
    | (.o, d) :: rest => some ⟨.mCL, rest, pushOR (d + 1) s.R⟩
    | (.w, d) :: rest => some ⟨.mDR, pushZL 1 (pushOL 2 (peelL .w d rest)), pushOR 1 s.R⟩
    | (.z, 0) :: (.o, d₂) :: rest₂ => some ⟨.mDR, pushZL 1 (peelL .o d₂ rest₂), pushOR 1 s.R⟩
    | (.z, 0) :: _ => none
    | (.z, d + 1) :: rest => some ⟨.mAR, pushOL 1 (pushZL d rest), pushOR 1 s.R⟩
  | .mEL =>
    match s.L with
    | [] => some ⟨.mBR0, [(.o, 0)], pushZR 1 s.R⟩
    | (.w, d) :: rest => some ⟨.mEL, rest, pushW2R 1 (pushW4R d (pushZR 2 s.R))⟩
    | (.o, d) :: rest =>
      if d % 2 == 1 then
        some ⟨.mEL, rest, pushW2R (d / 2 + 1) s.R⟩
      else
        match stepAZeroL rest with
        | some L' => some ⟨.mBR1, L', pushW2R (d / 2) s.R⟩
        | none => none
    | (.z, 0) :: (.o, 0) :: rest₂ => some ⟨.mEL, rest₂, pushZR 2 s.R⟩
    | (.z, 0) :: (.o, 1) :: rest₂ =>
      match stepAZeroL rest₂ with
      | some L' => some ⟨.mBR1, L', pushZR 2 s.R⟩
      | none => none
    | (.z, 0) :: _ => none
    | (.z, d + 1) :: rest => some ⟨.mBR0, pushOL 1 (pushZL d rest), pushZR 1 s.R⟩
  | .mAR =>
    match s.R with
    | [] => some ⟨.mCL, pushOL 1 s.L, []⟩
    | (.o, d) :: rest => some ⟨.mEL, s.L, pushZR 1 (peelR .o d rest)⟩
    | (.z, d) :: rest => some ⟨.mCL, pushOL 1 s.L, pushZR d rest⟩
    | (.w4, d) :: rest => some ⟨.mCL, pushOL 1 s.L, pushZR 2 (pushOR 1 (peelR .w4 d rest))⟩
    | (.w2, d + 2) :: rest =>
      let rem := match d with | 0 => rest | d' + 1 => (.w2, d') :: rest
      let L2 := pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 s.L))))
      some ⟨.mEL, L2, pushZR 1 rem⟩
    | (.w2, 1) :: rest =>
      let L2 := pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 s.L)))
      some ⟨.mDR, L2, rest⟩
    | (.w2, 0) :: [] =>
      some ⟨.mDR, pushOL 1 (pushZL 1 (pushOL 1 s.L)), []⟩
    | (.w2, 0) :: (.o, _) :: _ => none
    | (.w2, 0) :: (.w4, d₂) :: rest₂ =>
      let L2 := pushOL 3 (pushWL d₂ (pushZL 1 (pushOL 1 s.L)))
      some ⟨.mBR1, L2, rest₂⟩
    | (.w2, 0) :: (.z, 1) :: (.o, d₃) :: rest₃ =>
      let L2 := pushOL 2 (pushZL 1 (pushOL 1 s.L))
      some ⟨.mEL, L2, pushZR 1 (peelR .o d₃ rest₃)⟩
    | (.w2, 0) :: (.z, d₂ + 3) :: rest₂ =>
      let L2 := pushOL 3 (pushZL 1 (pushOL 1 s.L))
      some ⟨.mCL, L2, pushZR (d₂ + 1) rest₂⟩
    | (.w2, 0) :: _ => none
  | .mBR0 =>
    match s.R with
    | (.o, _) :: _ => none
    | _ => some ⟨.mCL, s.L, s.R⟩
  | .mBR1 =>
    match s.R with
    | [] => some ⟨.mDR, pushOL 1 (pushZL 1 s.L), []⟩
    | (.o, _) :: _ => none
    | (.w4, d₂) :: rest₂ =>
      some ⟨.mBR1, pushOL 3 (pushWL d₂ (pushZL 1 s.L)), rest₂⟩
    | (.w2, 0) :: rest₂ =>
      some ⟨.mDR, pushZL 1 (pushOL 1 (pushZL 1 s.L)), rest₂⟩
    | (.w2, d₂ + 1) :: rest₂ =>
      let rem₂ := match d₂ with | 0 => rest₂ | d' + 1 => (.w2, d') :: rest₂
      let L2 := pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 s.L)))
      some ⟨.mEL, L2, pushZR 1 rem₂⟩
    | (.z, 1) :: (.o, d₃) :: rest₃ =>
      some ⟨.mEL, pushOL 2 (pushZL 1 s.L), pushZR 1 (peelR .o d₃ rest₃)⟩
    | (.z, d₂ + 3) :: rest₂ =>
      some ⟨.mCL, pushOL 3 (pushZL 1 s.L), pushZR (d₂ + 1) rest₂⟩
    | (.z, _) :: _ => none
  | .mDR =>
    match s.R with
    | [] => some ⟨.mCL, pushOL 2 s.L, []⟩
    | (.o, d) :: rest => some ⟨.mDR, pushZL (d + 1) s.L, rest⟩
    | (.w2, d) :: rest => some ⟨.mEL, pushOL 1 s.L, pushZR 1 (peelR .w2 d rest)⟩
    | (.w4, d) :: rest => some ⟨.mCL, pushOL 2 s.L, pushW2R 1 (peelR .w4 d rest)⟩
    | (.z, 1) :: (.o, 0) :: rest₂ => some ⟨.mBR1, pushOL 2 s.L, rest₂⟩
    | (.z, d + 3) :: rest => some ⟨.mCL, pushOL 2 s.L, pushZR (d + 2) rest⟩
    | (.z, _) :: _ => none

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mBR0, [(.o, 0)], []⟩

-- ============================================================================
-- Section 2: Configuration Decoding & Basic `List` / `ListBlank` Utilities
-- ============================================================================

abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encGuardedHalf specL L
abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encGuardedHalf specR R

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => (eL s.L) {{(0 : Fin 6)}}> (eR s.R)
  | .mBR0 => (eL s.L) {{(1 : Fin 6)}}> (eR s.R)
  | .mBR1 => (eL s.L) {{(1 : Fin 6)}}> (ListBlank.cons (1 : Fin 2) (eR s.R))
  | .mCL => (eL s.L) <{{(2 : Fin 6)}} (eR s.R)
  | .mDR => (eL s.L) {{(3 : Fin 6)}}> (eR s.R)
  | .mEL => (eL s.L) <{{(4 : Fin 6)}} (eR s.R)

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

private theorem lb_zero_cons_default : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
  exact ListBlank.ext (fun i => by
    cases i with
    | zero => rfl
    | succ i => rw [ListBlank.nth_succ, ListBlank.tail_cons]; rfl)

private theorem default_tail_eq : (default : ListBlank (Fin 2)).tail = default := by
  simpa [ListBlank.tail_cons] using congrArg ListBlank.tail lb_zero_cons_default.symm

private theorem default_nth_zero (i : ℕ) : (default : ListBlank (Fin 2)).nth i = 0 := by
  induction i with
  | zero => rfl
  | succ _ ih => rw [ListBlank.nth_succ, default_tail_eq]; exact ih

private theorem lb_append_nil (t : ListBlank (Fin 2)) : ([] : List (Fin 2)) +> t = t := rfl

private theorem lb_append_cons (a : Fin 2) (u : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a :: u) +> t = a >> (u +> t) := rfl

private theorem lb_append_assoc (u v : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (u ++ v) +> t = u +> (v +> t) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, lb_append_cons, ih]

private theorem pow_zero_list (u : List (Fin 2)) : u ^ (0 : ℕ) = [] := rfl

private theorem pow_succ_list (u : List (Fin 2)) (n : ℕ) : u ^ (n + 1) = u ++ u ^ n := rfl

private theorem pow_add_list (u : List (Fin 2)) (m n : ℕ) : u ^ (m + n) = u ^ m ++ u ^ n := by
  induction m with
  | zero => simp [pow_zero_list]
  | succ m ih =>
    rw [Nat.succ_add, pow_succ_list, pow_succ_list, ih, List.append_assoc]

private theorem pow_len (u : List (Fin 2)) (n : ℕ) : (u ^ n).length = n * u.length := by
  induction n with
  | zero => simp [pow_zero_list]
  | succ n ih =>
    rw [pow_succ_list, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem zeros_append_default : ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ_list, lb_append_assoc, zeros_append_default n]
    exact lb_zero_cons_default

private theorem eL_nil : eL [] = default := rfl
private theorem eR_nil : eR [] = default := rfl

private theorem eL_cons_z (d : ℕ) (rest : List (TokL × ℕ)) :
    eL ((.z, d) :: rest) = (([0] : List (Fin 2)) ^ (d + 1)) +> eL rest := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> eL rest = _; rw [Nat.one_mul]

private theorem eL_cons_o (d : ℕ) (rest : List (TokL × ℕ)) :
    eL ((.o, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) +> eL rest := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> eL rest = _; rw [Nat.one_mul]

private theorem eL_cons_w (d : ℕ) (rest : List (TokL × ℕ)) :
    eL ((.w, d) :: rest) = (([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> eL rest := by
  change (([0, 1, 1, 1] : List (Fin 2)) ^ (1 * d + 1)) +> eL rest = _; rw [Nat.one_mul]

private theorem eR_cons_z (d : ℕ) (rest : List (TokR × ℕ)) :
    eR ((.z, d) :: rest) = (([0] : List (Fin 2)) ^ (d + 1)) +> eR rest := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> eR rest = _; rw [Nat.one_mul]

private theorem eR_cons_o (d : ℕ) (rest : List (TokR × ℕ)) :
    eR ((.o, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) +> eR rest := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> eR rest = _; rw [Nat.one_mul]

private theorem eR_cons_w2 (d : ℕ) (rest : List (TokR × ℕ)) :
    eR ((.w2, d) :: rest) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> eR rest := by
  change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> eR rest = _; rw [Nat.one_mul]

private theorem eR_cons_w4 (d : ℕ) (rest : List (TokR × ℕ)) :
    eR ((.w4, d) :: rest) = (([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> eR rest := by
  change (([0, 0, 0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> eR rest = _; rw [Nat.one_mul]

private theorem recBitLenL_z (d : ℕ) : guardedFrameBitLen specL (.z, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega

private theorem recBitLenL_o (d : ℕ) : guardedFrameBitLen specL (.o, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega

private theorem recBitLenL_w (d : ℕ) : guardedFrameBitLen specL (.w, d) = 4 * (d + 1) := by
  change 4 * (1 * d + 1) = 4 * (d + 1); rw [Nat.one_mul]

private theorem recBitLenR_z (d : ℕ) : guardedFrameBitLen specR (.z, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega

private theorem recBitLenR_o (d : ℕ) : guardedFrameBitLen specR (.o, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega

private theorem recBitLenR_w2 (d : ℕ) : guardedFrameBitLen specR (.w2, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); rw [Nat.one_mul]

private theorem recBitLenR_w4 (d : ℕ) : guardedFrameBitLen specR (.w4, d) = 4 * (d + 1) := by
  change 4 * (1 * d + 1) = 4 * (d + 1); rw [Nat.one_mul]

-- Auxiliary pure structural predicates (`validL` / `validR`) proved equivalent to `winOk`+`tailOk`
private def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.z, _)] => false
  | [(_, _)] => true
  | (.z, 0) :: (.o, _ + 2) :: _ => false
  | (.z, _) :: (.z, _) :: _ => false
  | (.z, _) :: (.w, _) :: _ => false
  | (.o, _) :: (.o, _) :: _ => false
  | (.w, _) :: (.w, _) :: _ => false
  | _ :: f₂ :: rest => validL (f₂ :: rest)

private def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.z, _)] => false
  | [(_, _)] => true
  | (.z, 0) :: _ :: _ => false
  | (.z, 2) :: _ :: _ => false
  | (.z, _) :: (.o, d₂) :: rest => validR ((.o, d₂) :: rest)
  | (.z, _) :: _ :: _ => false
  | (.o, _) :: (.o, _) :: _ => false
  | (.w2, _) :: (.w2, _) :: _ => false
  | (.w4, _) :: (.w4, _) :: _ => false
  | _ :: f₂ :: rest => validR (f₂ :: rest)

private theorem blt_false_of_le {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => rw [Nat.blt_eq] at hb; omega

private theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact (h (Nat.eq_of_beq_eq_true hb)).elim

private def winPairL : TokL → ℕ → TokL → ℕ → Bool
  | .z, _, .z, _ => false
  | .z, _, .w, _ => false
  | .z, 0, .o, _ + 2 => false
  | .o, _, .o, _ => false
  | .w, _, .w, _ => false
  | _, _, _, _ => true

private theorem validL_winTail_eq : ∀ (L : List (TokL × ℕ)),
    (checkWordStackWindows winOkL L && checkWordStackTail tailOkL L) = validL L
  | [] => rfl
  | [(.z, _)] => rfl
  | [(.o, _)] => rfl
  | [(.w, _)] => rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
    have ih := validL_winTail_eq ((t₂, d₂) :: rest)
    have hwin_eq : ∀ o, winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) o =
        winPairL t₁ d₁ t₂ d₂ := by
      intro _
      cases t₁ <;> cases t₂
      · rfl
      · cases d₁ with
        | zero =>
          match d₂ with
          | 0 => rfl
          | 1 => rfl
          | k + 2 =>
            change Nat.blt (min (k + 2) 4) 2 = false
            exact blt_false_of_le (by omega)
        | succ d₁' =>
          change (if Nat.beq (min (d₁' + 1) 4) 0 then Nat.blt (min d₂ 4) 2 else true) = true
          have hne : min (d₁' + 1) 4 ≠ 0 := by omega
          rw [beq_false_of_ne hne]; rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have hsplit : checkWordStackWindows winOkL ((t₁, d₁) :: (t₂, d₂) :: rest) =
        (winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
         checkWordStackWindows winOkL ((t₂, d₂) :: rest)) := by
      cases rest with
      | nil => simp only [checkWordStackWindows, Bool.and_true]
      | cons f₃ rest₃ =>
        rcases f₃ with ⟨t₃, d₃⟩
        simp only [checkWordStackWindows]
        rw [hwin_eq (some (t₃, tagWordStackCount d₃)), hwin_eq none]
    have htail : checkWordStackTail tailOkL ((t₁, d₁) :: (t₂, d₂) :: rest) =
        checkWordStackTail tailOkL ((t₂, d₂) :: rest) := rfl
    rw [hsplit, htail, Bool.and_assoc, ih, hwin_eq none]
    cases t₁ <;> cases t₂
    · rfl
    · cases d₁ with
      | zero =>
        match d₂ with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl
      | succ _ =>
        match d₂ with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

private theorem validR_winTail_eq : ∀ (R : List (TokR × ℕ)),
    (checkWordStackWindows winOkR R && checkWordStackTail tailOkR R) = validR R
  | [] => rfl
  | [(.z, _)] => rfl
  | [(.o, _)] => rfl
  | [(.w2, _)] => rfl
  | [(.w4, _)] => rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest => by
    have ih := validR_winTail_eq ((t₂, d₂) :: rest)
    have hwin_eq : ∀ o, winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) o =
        match t₁, d₁, t₂ with
        | .z, 0, _ => false
        | .z, 2, _ => false
        | .z, _, .o => true
        | .z, _, _ => false
        | .o, _, .o => false
        | .w2, _, .w2 => false
        | .w4, _, .w4 => false
        | _, _, _ => true := by
      intro _
      cases t₁ <;> cases t₂
      · match d₁ with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
      · match d₁ with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | k + 3 =>
          change (!(Nat.beq (min (k + 3) 4) 0 || Nat.beq (min (k + 3) 4) 2)) = true
          have h0 : min (k + 3) 4 ≠ 0 := by omega
          have h2 : min (k + 3) 4 ≠ 2 := by omega
          rw [beq_false_of_ne h0, beq_false_of_ne h2]; rfl
      · match d₁ with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
      · match d₁ with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have hsplit : checkWordStackWindows winOkR ((t₁, d₁) :: (t₂, d₂) :: rest) =
        (winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
         checkWordStackWindows winOkR ((t₂, d₂) :: rest)) := by
      cases rest with
      | nil => simp only [checkWordStackWindows, Bool.and_true]
      | cons f₃ rest₃ =>
        rcases f₃ with ⟨t₃, d₃⟩
        simp only [checkWordStackWindows]
        rw [hwin_eq (some (t₃, tagWordStackCount d₃)), hwin_eq none]
    have htail : checkWordStackTail tailOkR ((t₁, d₁) :: (t₂, d₂) :: rest) =
        checkWordStackTail tailOkR ((t₂, d₂) :: rest) := rfl
    rw [hsplit, htail, Bool.and_assoc, ih, hwin_eq none]
    cases t₁ with
    | z =>
      match d₁ with
      | 0 => rfl
      | 1 => cases t₂ <;> rfl
      | 2 => rfl
      | _ + 3 => cases t₂ <;> rfl
    | o => cases t₂ <;> rfl
    | w2 => cases t₂ <;> rfl
    | w4 => cases t₂ <;> rfl

-- ============================================================================
-- Section 3: One-Sided 20-State Right DFA Lifting, 1-Step Soundness &
--            Cantor Nowhere-Density (`NoFactor [0, 1, 1, 1, 1, 0, 1]`)
-- ============================================================================

private def allNat (n : ℕ) (p : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allNat k p

private theorem allNat_iff (n : ℕ) (p : ℕ → Bool) :
    allNat n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [allNat]
  | succ k ih =>
    simp only [allNat, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hrest⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hrest i hlt
      · exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private def stepRNat (s : ℕ) (b : Fin 2) : ℕ :=
  match b with | 0 => stepR0Nat s | 1 => stepR1Nat s

private theorem stepRNat_lt_chk :
    allNat 20 (fun s => Nat.blt (stepR0Nat s) 20 && Nat.blt (stepR1Nat s) 20) = true := rfl

private theorem stepR0Nat_lt {s : ℕ} (hs : s < 20) : stepR0Nat s < 20 := by
  have h := (allNat_iff 20 _).mp stepRNat_lt_chk s hs
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h.1

private theorem stepR1Nat_lt {s : ℕ} (hs : s < 20) : stepR1Nat s < 20 := by
  have h := (allNat_iff 20 _).mp stepRNat_lt_chk s hs
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h.2

private theorem stepRNat_lt {s : ℕ} (hs : s < 20) (b : Fin 2) : stepRNat s b < 20 := by
  match b with
  | ⟨0, _⟩ => exact stepR0Nat_lt hs
  | ⟨1, _⟩ => exact stepR1Nat_lt hs

private theorem stepRWord_lt (t : TokR) {s : ℕ} (hs : s < 20) : stepRWord t s < 20 := by
  cases t with
  | z => exact stepR0Nat_lt hs
  | o => exact stepR1Nat_lt hs
  | w2 => exact stepR0Nat_lt (stepR1Nat_lt hs)
  | w4 => exact stepR0Nat_lt (stepR0Nat_lt (stepR0Nat_lt (stepR1Nat_lt hs)))

private theorem iterNat_stepRWord_lt (t : TokR) (k : ℕ) {s : ℕ} (hs : s < 20) :
    iterNat (stepRWord t) k s < 20 := by
  induction k with
  | zero => exact hs
  | succ _ ih => exact stepRWord_lt t ih

-- Exact finite preperiod/cycle checks on `stepRWord` over `Fin 20` (`rfl`!)
private theorem iterR_z_cyc2_chk :
    allNat 20 (fun s => Nat.beq (stepR0Nat (stepR0Nat (iterNat stepR0Nat 3 s))) (iterNat stepR0Nat 3 s)) = true := rfl
private theorem iterR_o_idem_chk :
    allNat 20 (fun s => Nat.beq (stepR1Nat (iterNat stepR1Nat 5 s)) (iterNat stepR1Nat 5 s)) = true := rfl
private theorem iterR_w2_idem_chk :
    allNat 20 (fun s => Nat.beq (stepRWord .w2 (iterNat (stepRWord .w2) 2 s)) (iterNat (stepRWord .w2) 2 s)) = true := rfl
private theorem iterR_w4_idem_chk :
    allNat 20 (fun s => Nat.beq (stepRWord .w4 (iterNat (stepRWord .w4) 2 s)) (iterNat (stepRWord .w4) 2 s)) = true := rfl

private theorem iterNat_idem {f : ℕ → ℕ} {p s : ℕ}
    (hf : f (iterNat f p s) = iterNat f p s) : ∀ k : ℕ, iterNat f (p + k) s = iterNat f p s
  | 0 => rfl
  | k + 1 => by
    rw [Nat.add_succ]; change f (iterNat f (p + k) s) = _
    rw [iterNat_idem hf k]; exact hf

private theorem iterNat_cyc2 {f : ℕ → ℕ} {p s : ℕ}
    (hf : f (f (iterNat f p s)) = iterNat f p s) :
    ∀ k : ℕ, iterNat f (p + 2 * k) s = iterNat f p s
  | 0 => rfl
  | k + 1 => by
    have heq : p + 2 * (k + 1) = (p + 2 * k) + 2 := by omega
    rw [heq]
    change f (f (iterNat f (p + 2 * k) s)) = _
    rw [iterNat_cyc2 hf k]
    exact hf

private theorem iterR_red_eq (t : TokR) (d : ℕ) {s : ℕ} (hs : s < 20) :
    iterNat (stepRWord t) (redExpRTag t (tagWordStackCount d)) s =
      iterNat (stepRWord t) (d + 1) s := by
  cases t with
  | z =>
    have hf : stepR0Nat (stepR0Nat (iterNat stepR0Nat 3 s)) = iterNat stepR0Nat 3 s :=
      Nat.eq_of_beq_eq_true ((allNat_iff 20 _).mp iterR_z_cyc2_chk s hs)
    match d with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | d' + 3 =>
      have hblt : Nat.blt (min (d' + 3) 4) 3 = false := blt_false_of_le (by omega)
      have hred : redExpRTag .z (tagWordStackCount (d' + 3)) =
          if decide ((d' + 3) % 2 = 0) then 3 else 4 := by
        change (if Nat.blt (min (d' + 3) 4) 3 then _ else
          if decide ((d' + 3) % 2 = 0) then 3 else 4) = _
        rw [hblt]; rfl
      rw [hred]
      rcases Nat.mod_two_eq_zero_or_one (d' + 3) with heven | hodd
      · have hdec : decide ((d' + 3) % 2 = 0) = true := decide_eq_true heven
        rw [hdec]
        change iterNat stepR0Nat 3 s = iterNat stepR0Nat (d' + 3 + 1) s
        have hk : d' + 3 + 1 = 3 + 2 * ((d' + 1) / 2) := by omega
        rw [hk]
        exact (iterNat_cyc2 hf ((d' + 1) / 2)).symm
      · have hdec : decide ((d' + 3) % 2 = 0) = false := by
          cases hb : decide ((d' + 3) % 2 = 0) with
          | false => rfl
          | true => have := of_decide_eq_true hb; omega
        rw [hdec]
        change iterNat stepR0Nat 4 s = iterNat stepR0Nat (d' + 3 + 1) s
        have hk : d' + 3 + 1 = (3 + 2 * (d' / 2)) + 1 := by omega
        have hstep := congrArg stepR0Nat (iterNat_cyc2 hf (d' / 2))
        rw [hk]
        exact hstep.symm
  | o =>
    have hf : stepR1Nat (iterNat stepR1Nat 5 s) = iterNat stepR1Nat 5 s :=
      Nat.eq_of_beq_eq_true ((allNat_iff 20 _).mp iterR_o_idem_chk s hs)
    change iterNat stepR1Nat (min d 4 + 1) s = iterNat stepR1Nat (d + 1) s
    by_cases hd : d ≤ 4
    · rw [Nat.min_eq_left hd]
    · have hge : 4 ≤ d := by omega
      rw [Nat.min_eq_right hge]
      have hk : d + 1 = 5 + (d - 4) := by omega
      rw [hk]
      exact (iterNat_idem hf (d - 4)).symm
  | w2 =>
    have hf : stepRWord .w2 (iterNat (stepRWord .w2) 2 s) = iterNat (stepRWord .w2) 2 s :=
      Nat.eq_of_beq_eq_true ((allNat_iff 20 _).mp iterR_w2_idem_chk s hs)
    cases d with
    | zero => rfl
    | succ d' =>
      have hne : min (d' + 1) 4 ≠ 0 := by omega
      have hred : redExpRTag .w2 (tagWordStackCount (d' + 1)) = 2 := by
        change (if Nat.beq (min (d' + 1) 4) 0 then 1 else 2) = 2
        rw [beq_false_of_ne hne]; rfl
      rw [hred]
      have hk : d' + 1 + 1 = 2 + d' := by omega
      rw [hk]
      exact (iterNat_idem hf d').symm
  | w4 =>
    have hf : stepRWord .w4 (iterNat (stepRWord .w4) 2 s) = iterNat (stepRWord .w4) 2 s :=
      Nat.eq_of_beq_eq_true ((allNat_iff 20 _).mp iterR_w4_idem_chk s hs)
    cases d with
    | zero => rfl
    | succ d' =>
      have hne : min (d' + 1) 4 ≠ 0 := by omega
      have hred : redExpRTag .w4 (tagWordStackCount (d' + 1)) = 2 := by
        change (if Nat.beq (min (d' + 1) 4) 0 then 1 else 2) = 2
        rw [beq_false_of_ne hne]; rfl
      rw [hred]
      have hk : d' + 1 + 1 = 2 + d' := by omega
      rw [hk]
      exact (iterNat_idem hf d').symm

private def foldBitsR (xs : List (Fin 2)) : ℕ :=
  xs.foldr (fun b s => stepRNat s b) 0

private theorem foldBitsR_rep_zero : ∀ n : ℕ, foldBitsR (List.replicate n (0 : Fin 2)) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [foldBitsR, List.replicate_succ, List.foldr_cons]
    change stepR0Nat (foldBitsR (List.replicate n 0)) = 0
    rw [foldBitsR_rep_zero n]; rfl

private theorem foldBitsR_ext (a b : List (Fin 2)) (h : BlankExtends a b) :
    foldBitsR a = foldBitsR b := by
  rcases h with ⟨n, rfl⟩
  induction a with
  | nil =>
    simp only [List.nil_append]
    exact (foldBitsR_rep_zero n).symm
  | cons x _ ih =>
    simp only [foldBitsR, List.cons_append, List.foldr_cons] at ih ⊢
    exact congrArg (fun s => stepRNat s x) ih

private def evalBlankR (t : ListBlank (Fin 2)) : ℕ :=
  ListBlank.liftOn t foldBitsR foldBitsR_ext

private theorem evalBlankR_cons (b : Fin 2) (t : ListBlank (Fin 2)) :
    evalBlankR (b >> t) = stepRNat (evalBlankR t) b := by
  refine ListBlank.induction_on t (fun xs => ?_)
  rw [ListBlank.cons_mk]; rfl

private theorem evalBlankR_lt (t : ListBlank (Fin 2)) : evalBlankR t < 20 := by
  refine ListBlank.induction_on t (fun xs => ?_)
  induction xs with
  | nil => change 0 < 20; omega
  | cons x _ ih =>
    change stepRNat (foldBitsR _) x < 20
    exact stepRNat_lt ih x

private theorem evalBlankR_append_pow_word (t : TokR) (k : ℕ) (u : ListBlank (Fin 2)) :
    evalBlankR ((specR.word t ^ k) +> u) = iterNat (stepRWord t) k (evalBlankR u) := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [pow_succ_list, lb_append_assoc]
    cases t <;> simp only [specR, lb_append_cons, lb_append_nil, evalBlankR_cons] at ih ⊢ <;>
      (rw [ih]; rfl)

private theorem dfaR_foldr_val (R : List (TokR × ℕ)) :
    (R.foldr (fun f q => dfaR.step q (f.1, tagWordStackCount f.2)) (0 : Fin 23)).val =
      evalBlankR (eR R) := by
  induction R with
  | nil => rfl
  | cons f rest ih =>
    rcases f with ⟨t, d⟩
    simp only [List.foldr_cons]
    set q := rest.foldr (fun f q => dfaR.step q (f.1, tagWordStackCount f.2)) (0 : Fin 23)
    have hq_lt : q.val < 20 := by rw [ih]; exact evalBlankR_lt (eR rest)
    have hred := iterR_red_eq t d hq_lt
    have hbd : iterNat (stepRWord t) (d + 1) q.val < 23 :=
      Nat.lt_trans (iterNat_stepRWord_lt t (d + 1) hq_lt) (by decide)
    change (iterNat (stepRWord t) (redExpRTag t (tagWordStackCount d)) q.val) % 23 = _
    rw [hred, Nat.mod_eq_of_lt hbd, ih]
    have hcons : eR ((t, d) :: rest) = (specR.word t ^ (d + 1)) +> eR rest := by
      change ((specR.word t) ^ (1 * d + 1)) +> eR rest = _
      rw [Nat.one_mul]
    rw [hcons, evalBlankR_append_pow_word]

-- Left 4-bit window lifting: `l4OfTags ((L.take 4).map tag) = l4Blank (eL L)`
private def l4Blank (l : ListBlank (Fin 2)) : ℕ :=
  (l.nth 0).val + 2 * (l.nth 1).val + 4 * (l.nth 2).val + 8 * (l.nth 3).val

private theorem l4Blank_lt (l : ListBlank (Fin 2)) : l4Blank l < 16 := by
  have h0 := (l.nth 0).isLt; have h1 := (l.nth 1).isLt
  have h2 := (l.nth 2).isLt; have h3 := (l.nth 3).isLt
  unfold l4Blank; omega

private theorem l4Blank_cons (b : Fin 2) (l : ListBlank (Fin 2)) :
    l4Blank (b >> l) = b.val + 2 * (l4Blank l % 8) := by
  unfold l4Blank
  have e0 : (b >> l).nth 0 = b := by rw [ListBlank.nth_zero, ListBlank.head_cons]
  have e1 : (b >> l).nth 1 = l.nth 0 := by rw [ListBlank.nth_succ, ListBlank.tail_cons]
  have e2 : (b >> l).nth 2 = l.nth 1 := by rw [ListBlank.nth_succ, ListBlank.tail_cons]
  have e3 : (b >> l).nth 3 = l.nth 2 := by rw [ListBlank.nth_succ, ListBlank.tail_cons]
  have h0 := (l.nth 0).isLt; have h1 := (l.nth 1).isLt; have h2 := (l.nth 2).isLt
  rw [e0, e1, e2, e3]; omega

private theorem l4Blank_cons_mod2 (b : Fin 2) (l : ListBlank (Fin 2)) :
    l4Blank (b >> l) % 2 = b.val := by
  rw [l4Blank_cons]; have := b.isLt; omega

private theorem l4Blank_cons_tail (b : Fin 2) (l : ListBlank (Fin 2)) :
    l4Blank l = l4Blank (b >> l) / 2 + 8 * (l.nth 3).val := by
  rw [l4Blank_cons]
  have hb := b.isLt
  have h0 := (l.nth 0).isLt; have h1 := (l.nth 1).isLt; have h2 := (l.nth 2).isLt
  unfold l4Blank; omega

private theorem l4Blank_cons_write (b w : Fin 2) (l : ListBlank (Fin 2)) :
    l4Blank (w >> l) = w.val + 2 * (l4Blank (b >> l) / 2) := by
  rw [l4Blank_cons w l, l4Blank_cons b l]
  have hb := b.isLt; omega

private theorem lb_pow_singleton_nth (b : Fin 2) :
    ∀ (n i : ℕ) (t : ListBlank (Fin 2)),
      ((([b] : List (Fin 2)) ^ n) +> t).nth i = if i < n then b else t.nth (i - n)
  | 0, i, t => by change t.nth i = if i < 0 then b else t.nth (i - 0); simp
  | n + 1, 0, t => by
    rw [pow_succ_list, lb_append_assoc, lb_append_cons, lb_append_nil,
      ListBlank.nth_zero, ListBlank.head_cons]
    simp
  | n + 1, i + 1, t => by
    rw [pow_succ_list, lb_append_assoc, lb_append_cons, lb_append_nil,
      ListBlank.nth_succ, ListBlank.tail_cons, lb_pow_singleton_nth b n i t]
    rcases Nat.lt_or_ge i n with h | h
    · have h1 : i + 1 < n + 1 := by omega
      simp [h, h1]
    · have h1 : ¬ (i < n) := by omega
      have h2 : ¬ (i + 1 < n + 1) := by omega
      have hsub : i + 1 - (n + 1) = i - n := by omega
      simp [h1, h2, hsub]

private theorem tagBitAt_eq_nth :
    ∀ (m : ℕ) (L : List (TokL × ℕ)) (i : ℕ), i < m → m ≤ 4 →
      tagBitAt ((L.take m).map fun f => (f.1, tagWordStackCount f.2)) i = ((eL L).nth i).val
  | 0, _, i, hi, _ => by omega
  | m' + 1, [], i, _, _ => by
    change 0 = ((default : ListBlank (Fin 2)).nth i).val
    rw [default_nth_zero i]; rfl
  | m' + 1, (t, d) :: rest, i, hi, hm => by
    simp only [List.take_succ_cons, List.map_cons]
    cases t with
    | z =>
      rw [eL_cons_z, lb_pow_singleton_nth 0 (d + 1) i (eL rest)]
      change (if Nat.blt i (min d 4 + 1) then 0
        else tagBitAt ((rest.take m').map fun f => (f.1, tagWordStackCount f.2)) (i - (min d 4 + 1))) = _
      rcases Nat.lt_or_ge i (min d 4 + 1) with hlt | hge
      · have hblt : Nat.blt i (min d 4 + 1) = true := Nat.blt_eq.mpr hlt
        have hlt2 : i < d + 1 := by omega
        rw [if_pos hblt, if_pos hlt2]; rfl
      · have hblt : Nat.blt i (min d 4 + 1) = false := blt_false_of_le hge
        have hd : min d 4 = d := by omega
        have hge2 : ¬ (i < d + 1) := by omega
        rw [if_neg (by rw [hblt]; exact Bool.false_ne_true), if_neg hge2, hd]
        exact tagBitAt_eq_nth m' rest (i - (d + 1)) (by omega) (by omega)
    | o =>
      rw [eL_cons_o, lb_pow_singleton_nth 1 (d + 1) i (eL rest)]
      change (if Nat.blt i (min d 4 + 1) then 1
        else tagBitAt ((rest.take m').map fun f => (f.1, tagWordStackCount f.2)) (i - (min d 4 + 1))) = _
      rcases Nat.lt_or_ge i (min d 4 + 1) with hlt | hge
      · have hblt : Nat.blt i (min d 4 + 1) = true := Nat.blt_eq.mpr hlt
        have hlt2 : i < d + 1 := by omega
        rw [if_pos hblt, if_pos hlt2]; rfl
      · have hblt : Nat.blt i (min d 4 + 1) = false := blt_false_of_le hge
        have hd : min d 4 = d := by omega
        have hge2 : ¬ (i < d + 1) := by omega
        rw [if_neg (by rw [hblt]; exact Bool.false_ne_true), if_neg hge2, hd]
        exact tagBitAt_eq_nth m' rest (i - (d + 1)) (by omega) (by omega)
    | w =>
      rw [eL_cons_w, pow_succ_list, lb_append_assoc]
      change (if Nat.beq (Nat.mod i 4) 0 then 0 else 1) =
        (((0 : Fin 2) >> 1 >> 1 >> 1 >> (([0, 1, 1, 1] : List (Fin 2)) ^ d +> eL rest)).nth i).val
      match i with
      | 0 =>
        rw [ListBlank.nth_zero, ListBlank.head_cons]; rfl
      | 1 =>
        rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero, ListBlank.head_cons]; rfl
      | 2 =>
        rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons,
          ListBlank.nth_zero, ListBlank.head_cons]; rfl
      | 3 =>
        rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons,
          ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_zero, ListBlank.head_cons]; rfl
      | _ + 4 => omega

private theorem l4OfTags_eq_l4Blank (L : List (TokL × ℕ)) :
    l4OfTags ((L.take 4).map fun f => (f.1, tagWordStackCount f.2)) = l4Blank (eL L) := by
  simp only [l4OfTags, l4Blank,
    tagBitAt_eq_nth 4 L 0 (by decide) (by decide),
    tagBitAt_eq_nth 4 L 1 (by decide) (by decide),
    tagBitAt_eq_nth 4 L 2 (by decide) (by decide),
    tagBitAt_eq_nth 4 L 3 (by decide) (by decide)]

-- Raw 12-row × 16-l4 bitmask acceptance table for single-step soundness
private def rawAccRow0 (l4 : ℕ) : ℕ :=
  (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 172578 else 40976) else (if Nat.blt l4 3 then 172578 else 40976)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 172578 else 172594) else (if Nat.blt l4 7 then 40992 else 40976))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 172578 else 40976) else (if Nat.blt l4 11 then 172578 else 40976)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 172578 else 172594) else (if Nat.blt l4 15 then 40992 else 40976))))
private def rawAccRow1 (_ : ℕ) : ℕ := 0
private def rawAccRow2 (l4 : ℕ) : ℕ :=
  (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 657546 else 698923) else (if Nat.blt l4 3 then 657544 else 964471)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 657544 else 698922) else (if Nat.blt l4 7 then 657544 else 955733))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 657546 else 698922) else (if Nat.blt l4 11 then 657544 else 964471)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 657544 else 698922) else (if Nat.blt l4 15 then 657544 else 688128))))
private def rawAccRow3 (l4 : ℕ) : ℕ :=
  (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 540808 else 540800) else 540800) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 540808 else 540800) else 540800)) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 540808 else 540800) else 540800) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 540808 else 540800) else 540800)))
private def rawAccRow4 (l4 : ℕ) : ℕ :=
  (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 256 else 300373) else (if Nat.blt l4 3 then 263428 else 262464)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 256 else 300373) else (if Nat.blt l4 7 then 263428 else 262464))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 256 else 300373) else (if Nat.blt l4 11 then 263428 else 300373)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 256 else 262468) else (if Nat.blt l4 15 then 263428 else 262464))))
private def rawAccRow5 (_ : ℕ) : ℕ := 0
private def rawAccRow6 (l4 : ℕ) : ℕ :=
  (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 1 else 983039) else (if Nat.blt l4 3 then 0 else 540800)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 0 else 983039) else (if Nat.blt l4 7 then 0 else 540800))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 0 else 983039) else (if Nat.blt l4 11 then 0 else 983039)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 0 else 540808) else (if Nat.blt l4 15 then 0 else 540800))))
private def rawAccRow7 (l4 : ℕ) : ℕ :=
  (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 0 else 172579) else (if Nat.blt l4 3 then 0 else 966655)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 0 else 172578) else (if Nat.blt l4 7 then 0 else 966655))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 0 else 172578) else (if Nat.blt l4 11 then 0 else 966655)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 0 else 172578) else (if Nat.blt l4 15 then 0 else 40992))))
private def rawAccRow8 (_ : ℕ) : ℕ := 0
private def rawAccRow9 (l4 : ℕ) : ℕ :=
  (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then (if Nat.blt l4 1 then 983039 else 0) else (if Nat.blt l4 3 then 540800 else 0)) else (if Nat.blt l4 6 then (if Nat.blt l4 5 then 983039 else 966655) else (if Nat.blt l4 7 then 540800 else 0))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then (if Nat.blt l4 9 then 983039 else 0) else (if Nat.blt l4 11 then 983039 else 0)) else (if Nat.blt l4 14 then (if Nat.blt l4 13 then 673928 else 966655) else (if Nat.blt l4 15 then 540800 else 0))))
private def rawAccRow10 (_ : ℕ) : ℕ := 0
private def rawAccRow11 (l4 : ℕ) : ℕ :=
  (if Nat.blt l4 8 then (if Nat.blt l4 4 then (if Nat.blt l4 2 then 0 else (if Nat.blt l4 3 then 300373 else 0)) else (if Nat.blt l4 6 then 0 else (if Nat.blt l4 7 then 966527 else 0))) else (if Nat.blt l4 12 then (if Nat.blt l4 10 then 0 else (if Nat.blt l4 11 then 300373 else 0)) else (if Nat.blt l4 14 then 0 else (if Nat.blt l4 15 then 966527 else 0))))

private def rawAccMask (row l4 : ℕ) : ℕ :=
  match row with
  | 0 => rawAccRow0 l4 | 1 => rawAccRow1 l4 | 2 => rawAccRow2 l4 | 3 => rawAccRow3 l4
  | 4 => rawAccRow4 l4 | 5 => rawAccRow5 l4 | 6 => rawAccRow6 l4 | 7 => rawAccRow7 l4
  | 8 => rawAccRow8 l4 | 9 => rawAccRow9 l4 | 10 => rawAccRow10 l4 | 11 => rawAccRow11 l4
  | _ => 0

private def hasRawAcc (row l4 r : ℕ) : Bool := bitAt (rawAccMask row l4) r

private theorem boolEq_eq_true_iff (a b : Bool) : (if a then b else !b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem seedIdx_lt_chk :
    allNat 16 (fun l4 =>
      Nat.blt (seedIdxNat .mAR l4) 23 &&
      Nat.blt (seedIdxNat .mBR0 l4) 23 &&
      Nat.blt (seedIdxNat .mBR1 l4) 23 &&
      Nat.blt (seedIdxNat .mCL l4) 23 &&
      Nat.blt (seedIdxNat .mDR l4) 23 &&
      Nat.blt (seedIdxNat .mEL l4) 23) = true := rfl

private theorem seedIdx_lt (m : StackMode) {l4 : ℕ} (hl : l4 < 16) : seedIdxNat m l4 < 23 := by
  have h := (allNat_iff 16 _).mp seedIdx_lt_chk l4 hl
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  cases m with
  | mAR => exact h.1.1.1.1.1
  | mBR0 => exact h.1.1.1.1.2
  | mBR1 => exact h.1.1.1.2
  | mCL => exact h.1.1.2
  | mDR => exact h.1.2
  | mEL => exact h.2

private def chkSeedEq (m : StackMode) (row : ℕ) (shift1 : Bool) : Bool :=
  allNat 16 (fun l4 => allNat 20 (fun r =>
    let a := bitAt (accMaskTable (seedIdxNat m l4)) r
    let b := hasRawAcc row l4 (match shift1 with | true => stepR1Nat r | false => r)
    if a then b else !b))

private theorem seed_eq_mAR : chkSeedEq .mAR 6 false = true := rfl
private theorem seed_eq_mBR0 : chkSeedEq .mBR0 7 false = true := rfl
private theorem seed_eq_mBR1 : chkSeedEq .mBR1 7 true = true := rfl
private theorem seed_eq_mCL : chkSeedEq .mCL 2 false = true := rfl
private theorem seed_eq_mDR : chkSeedEq .mDR 9 false = true := rfl
private theorem seed_eq_mEL : chkSeedEq .mEL 4 false = true := rfl

private theorem dfaR_eval_eq (m : StackMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalOneSidedDfa dfaR m R L =
      match m with
      | .mAR => hasRawAcc 6 (l4Blank (eL L)) (evalBlankR (eR R))
      | .mBR0 => hasRawAcc 7 (l4Blank (eL L)) (evalBlankR (eR R))
      | .mBR1 => hasRawAcc 7 (l4Blank (eL L)) (stepR1Nat (evalBlankR (eR R)))
      | .mCL => hasRawAcc 2 (l4Blank (eL L)) (evalBlankR (eR R))
      | .mDR => hasRawAcc 9 (l4Blank (eL L)) (evalBlankR (eR R))
      | .mEL => hasRawAcc 4 (l4Blank (eL L)) (evalBlankR (eR R)) := by
  have hqSeed : (dfaR.seed m ((L.take 4).map fun f => (f.1, tagWordStackCount f.2))
      (!(L.drop 4).isEmpty)).val = seedIdxNat m (l4Blank (eL L)) := by
    change (seedIdxNat m (l4OfTags ((L.take 4).map fun f => (f.1, tagWordStackCount f.2)))) % 23 = _
    rw [l4OfTags_eq_l4Blank L, Nat.mod_eq_of_lt (seedIdx_lt m (l4Blank_lt (eL L)))]
  have hbase : evalOneSidedDfa dfaR m R L =
      bitAt (accMaskTable (seedIdxNat m (l4Blank (eL L)))) (evalBlankR (eR R)) := by
    change bitAt (accMaskTable (dfaR.seed m ((L.take 4).map fun f => (f.1, tagWordStackCount f.2))
      (!(L.drop 4).isEmpty)).val)
      (R.foldr (fun f q => dfaR.step q (f.1, tagWordStackCount f.2)) (0 : Fin 23)).val = _
    rw [hqSeed, dfaR_foldr_val R]
  rw [hbase]
  have hl := l4Blank_lt (eL L)
  have hr := evalBlankR_lt (eR R)
  cases m with
  | mAR => exact (boolEq_eq_true_iff _ _).mp ((allNat_iff 20 _).mp ((allNat_iff 16 _).mp seed_eq_mAR _ hl) _ hr)
  | mBR0 => exact (boolEq_eq_true_iff _ _).mp ((allNat_iff 20 _).mp ((allNat_iff 16 _).mp seed_eq_mBR0 _ hl) _ hr)
  | mBR1 => exact (boolEq_eq_true_iff _ _).mp ((allNat_iff 20 _).mp ((allNat_iff 16 _).mp seed_eq_mBR1 _ hl) _ hr)
  | mCL => exact (boolEq_eq_true_iff _ _).mp ((allNat_iff 20 _).mp ((allNat_iff 16 _).mp seed_eq_mCL _ hl) _ hr)
  | mDR => exact (boolEq_eq_true_iff _ _).mp ((allNat_iff 20 _).mp ((allNat_iff 16 _).mp seed_eq_mDR _ hl) _ hr)
  | mEL => exact (boolEq_eq_true_iff _ _).mp ((allNat_iff 20 _).mp ((allNat_iff 16 _).mp seed_eq_mEL _ hl) _ hr)

-- Finite single-step soundness checks across all 11 non-halting transitions (`rfl`!)
private def stepRNatNat (r b : ℕ) : ℕ :=
  match b with | 0 => stepR0Nat r | _ => stepR1Nat r

private theorem stepRNatNat_eq (r : ℕ) (b : Fin 2) :
    stepRNatNat r b.val = stepRNat r b := by
  match b with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private def chkSd0 (q b nq w : ℕ) (isRight : Bool) : Bool :=
  allNat 16 (fun l4 =>
    !(Nat.beq (l4 % 2) b) ||
      allNat 20 (fun r =>
        !(hasRawAcc q l4 r) ||
          match isRight with
          | true => hasRawAcc (6 + nq) (w + 2 * (l4 / 2)) r
          | false =>
              let rn := stepRNatNat r w
              hasRawAcc nq (l4 / 2) rn && hasRawAcc nq (l4 / 2 + 8) rn))

private def chkSd1 (q b nq w : ℕ) (isRight : Bool) : Bool :=
  allNat 16 (fun l4 =>
    allNat 20 (fun rprev =>
      let rt := stepRNatNat rprev b
      (!hasRawAcc (6 + q) l4 rt) ||
        match isRight with
        | true => hasRawAcc (6 + nq) (w + 2 * (l4 % 8)) rprev
        | false => hasRawAcc nq l4 (stepRNatNat rprev w)))

private theorem snd0_0 : chkSd0 0 0 1 1 true = true := rfl
private theorem snd0_1 : chkSd0 0 1 4 0 false = true := rfl
private theorem snd0_2 : chkSd0 1 0 2 0 false = true := rfl
private theorem snd0_3 : chkSd0 1 1 5 0 true = true := rfl
private theorem snd0_4 : chkSd0 2 0 3 1 false = true := rfl
private theorem snd0_5 : chkSd0 2 1 2 1 false = true := rfl
private theorem snd0_6 : chkSd0 3 0 0 1 true = true := rfl
private theorem snd0_7 : chkSd0 3 1 3 0 true = true := rfl
private theorem snd0_8 : chkSd0 4 0 0 0 false = true := rfl
private theorem snd0_9 : chkSd0 4 1 0 1 false = true := rfl
private theorem snd0_10 : chkSd0 5 0 3 1 true = true := rfl

private theorem snd1_0 : chkSd1 0 0 1 1 true = true := rfl
private theorem snd1_1 : chkSd1 0 1 4 0 false = true := rfl
private theorem snd1_2 : chkSd1 1 0 2 0 false = true := rfl
private theorem snd1_3 : chkSd1 1 1 5 0 true = true := rfl
private theorem snd1_4 : chkSd1 2 0 3 1 false = true := rfl
private theorem snd1_5 : chkSd1 2 1 2 1 false = true := rfl
private theorem snd1_6 : chkSd1 3 0 0 1 true = true := rfl
private theorem snd1_7 : chkSd1 3 1 3 0 true = true := rfl
private theorem snd1_8 : chkSd1 4 0 0 0 false = true := rfl
private theorem snd1_9 : chkSd1 4 1 0 1 false = true := rfl
private theorem snd1_10 : chkSd1 5 0 3 1 true = true := rfl

private theorem use_sd0_right {q nq : ℕ} {b w : Fin 2}
    (hchk : chkSd0 q b.val nq w.val true = true)
    {l r : ListBlank (Fin 2)}
    (hacc : hasRawAcc q (l4Blank (b >> l)) (evalBlankR r) = true) :
    hasRawAcc (6 + nq) (l4Blank (w >> l)) (evalBlankR r) = true := by
  have hm := (allNat_iff 16 _).mp hchk (l4Blank (b >> l)) (l4Blank_lt (b >> l))
  have hmod : Nat.beq (l4Blank (b >> l) % 2) b.val = true := by
    rw [l4Blank_cons_mod2]; exact Nat.beq_refl b.val
  dsimp only at hm
  simp only [hmod, Bool.not_true, Bool.false_or] at hm
  have hr := (allNat_iff 20 _).mp hm (evalBlankR r) (evalBlankR_lt r)
  simp only [hacc, Bool.not_true, Bool.false_or] at hr
  rw [l4Blank_cons_write b w l]
  exact hr

private theorem use_sd0_left {q nq : ℕ} {b w : Fin 2}
    (hchk : chkSd0 q b.val nq w.val false = true)
    {l r : ListBlank (Fin 2)}
    (hacc : hasRawAcc q (l4Blank (b >> l)) (evalBlankR r) = true) :
    hasRawAcc nq (l4Blank l) (stepRNat (evalBlankR r) w) = true := by
  have hm := (allNat_iff 16 _).mp hchk (l4Blank (b >> l)) (l4Blank_lt (b >> l))
  have hmod : Nat.beq (l4Blank (b >> l) % 2) b.val = true := by
    rw [l4Blank_cons_mod2]; exact Nat.beq_refl b.val
  dsimp only at hm
  simp only [hmod, Bool.not_true, Bool.false_or] at hm
  have hr := (allNat_iff 20 _).mp hm (evalBlankR r) (evalBlankR_lt r)
  simp only [hacc, Bool.not_true, Bool.false_or] at hr
  rw [stepRNatNat_eq, Bool.and_eq_true] at hr
  rw [l4Blank_cons_tail b l]
  have hlt := (l.nth 3).isLt
  rcases (show (l.nth 3).val = 0 ∨ (l.nth 3).val = 1 by omega) with hx | hx
  · rw [hx]; exact hr.1
  · rw [hx]; exact hr.2

private theorem use_sd1_right {q nq : ℕ} {b w : Fin 2}
    (hchk : chkSd1 q b.val nq w.val true = true)
    {l r : ListBlank (Fin 2)}
    (hacc : hasRawAcc (6 + q) (l4Blank l) (stepRNat (evalBlankR r) b) = true) :
    hasRawAcc (6 + nq) (l4Blank (w >> l)) (evalBlankR r) = true := by
  have hm := (allNat_iff 20 _).mp ((allNat_iff 16 _).mp hchk (l4Blank l) (l4Blank_lt l))
    (evalBlankR r) (evalBlankR_lt r)
  dsimp only at hm
  rw [stepRNatNat_eq (evalBlankR r) b, hacc] at hm
  rw [l4Blank_cons w l]
  exact hm

private theorem use_sd1_left {q nq : ℕ} {b w : Fin 2}
    (hchk : chkSd1 q b.val nq w.val false = true)
    {l r : ListBlank (Fin 2)}
    (hacc : hasRawAcc (6 + q) (l4Blank l) (stepRNat (evalBlankR r) b) = true) :
    hasRawAcc nq (l4Blank l) (stepRNat (evalBlankR r) w) = true := by
  have hm := (allNat_iff 20 _).mp ((allNat_iff 16 _).mp hchk (l4Blank l) (l4Blank_lt l))
    (evalBlankR r) (evalBlankR_lt r)
  dsimp only at hm
  rw [stepRNatNat_eq (evalBlankR r) b, stepRNatNat_eq (evalBlankR r) w, hacc] at hm
  exact hm

/-- Direction-indexed one-sided `K = 4` right-DFA invariant on raw TM configurations. -/
private def dirInv (isRight : Bool) (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  match c.q with
  | none => False
  | some q =>
    if isRight then
      hasRawAcc (6 + q.val) (l4Blank c.tape.left) (stepRNat (evalBlankR c.tape.right) c.tape.head) = true
    else
      hasRawAcc q.val (l4Blank (c.tape.head >> c.tape.left)) (evalBlankR c.tape.right) = true

private theorem dirInv_evalCfg (s : GuardedStackState StackMode TokL TokR) :
    dirInv (modeIsRight s.mode) (evalStackCfg s) ↔
      evalOneSidedDfa dfaR s.mode s.R s.L = true := by
  rcases s with ⟨m, L, R⟩
  rw [dfaR_eval_eq]
  cases m with
  | mAR =>
    have h : stepRNat (evalBlankR (eR R).tail) (eR R).head = evalBlankR (eR R) := by
      rw [← evalBlankR_cons, ListBlank.cons_head_tail]
    exact Eq.to_iff (congrArg (fun x => hasRawAcc 6 (l4Blank (eL L)) x = true) h)
  | mBR0 =>
    have h : stepRNat (evalBlankR (eR R).tail) (eR R).head = evalBlankR (eR R) := by
      rw [← evalBlankR_cons, ListBlank.cons_head_tail]
    exact Eq.to_iff (congrArg (fun x => hasRawAcc 7 (l4Blank (eL L)) x = true) h)
  | mBR1 =>
    have h : stepRNat (evalBlankR (ListBlank.cons (1 : Fin 2) (eR R)).tail)
        (ListBlank.cons (1 : Fin 2) (eR R)).head = stepR1Nat (evalBlankR (eR R)) := by
      rw [ListBlank.head_cons, ListBlank.tail_cons]; rfl
    exact Eq.to_iff (congrArg (fun x => hasRawAcc 7 (l4Blank (eL L)) x = true) h)
  | mCL =>
    have h : (eL L).head >> (eL L).tail = eL L := ListBlank.cons_head_tail _
    exact Eq.to_iff (congrArg (fun x => hasRawAcc 2 (l4Blank x) (evalBlankR (eR R)) = true) h)
  | mDR =>
    have h : stepRNat (evalBlankR (eR R).tail) (eR R).head = evalBlankR (eR R) := by
      rw [← evalBlankR_cons, ListBlank.cons_head_tail]
    exact Eq.to_iff (congrArg (fun x => hasRawAcc 9 (l4Blank (eL L)) x = true) h)
  | mEL =>
    have h : (eL L).head >> (eL L).tail = eL L := ListBlank.cons_head_tail _
    exact Eq.to_iff (congrArg (fun x => hasRawAcc 4 (l4Blank x) (evalBlankR (eR R)) = true) h)

private theorem step_preserves_dirInv {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)}
    (hinv : dirInv d c) (hstep : step target_tm c = some c') :
    ∃ d' : Bool,
      dirInv d' c' ∧
      (gsStepMoveDir target_tm c = some (if d' then Dir.right else Dir.left)) := by
  rcases c with ⟨mq, ⟨b, l, r⟩⟩
  cases mq with
  | none => exact False.elim hinv
  | some q =>
    cases d with
    | false =>
      simp only [dirInv, Bool.false_eq_true, ↓reduceIte] at hinv
      match q, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_right (b := (0 : Fin 2)) (w := (1 : Fin 2)) snd0_0 hinv
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_left (b := (1 : Fin 2)) (w := (0 : Fin 2)) snd0_1 hinv
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_left (b := (0 : Fin 2)) (w := (0 : Fin 2)) snd0_2 hinv
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_right (b := (1 : Fin 2)) (w := (0 : Fin 2)) snd0_3 hinv
      | ⟨2, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_left (b := (0 : Fin 2)) (w := (1 : Fin 2)) snd0_4 hinv
      | ⟨2, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_left (b := (1 : Fin 2)) (w := (1 : Fin 2)) snd0_5 hinv
      | ⟨3, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_right (b := (0 : Fin 2)) (w := (1 : Fin 2)) snd0_6 hinv
      | ⟨3, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_right (b := (1 : Fin 2)) (w := (0 : Fin 2)) snd0_7 hinv
      | ⟨4, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_left (b := (0 : Fin 2)) (w := (0 : Fin 2)) snd0_8 hinv
      | ⟨4, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_left (b := (1 : Fin 2)) (w := (1 : Fin 2)) snd0_9 hinv
      | ⟨5, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd0_right (b := (0 : Fin 2)) (w := (1 : Fin 2)) snd0_10 hinv
      | ⟨5, _⟩, ⟨1, _⟩ => simp [step, target_tm] at hstep
    | true =>
      simp only [dirInv, ↓reduceIte] at hinv
      match q, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_right (b := (0 : Fin 2)) (w := (1 : Fin 2)) snd1_0 hinv
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_left (b := (1 : Fin 2)) (w := (0 : Fin 2)) snd1_1 hinv
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_left (b := (0 : Fin 2)) (w := (0 : Fin 2)) snd1_2 hinv
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_right (b := (1 : Fin 2)) (w := (0 : Fin 2)) snd1_3 hinv
      | ⟨2, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_left (b := (0 : Fin 2)) (w := (1 : Fin 2)) snd1_4 hinv
      | ⟨2, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_left (b := (1 : Fin 2)) (w := (1 : Fin 2)) snd1_5 hinv
      | ⟨3, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_right (b := (0 : Fin 2)) (w := (1 : Fin 2)) snd1_6 hinv
      | ⟨3, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_right (b := (1 : Fin 2)) (w := (0 : Fin 2)) snd1_7 hinv
      | ⟨4, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_left (b := (0 : Fin 2)) (w := (0 : Fin 2)) snd1_8 hinv
      | ⟨4, _⟩, ⟨1, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨false, ?_, rfl⟩
        simp only [dirInv, Bool.false_eq_true, ↓reduceIte]; rw [evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_left (b := (1 : Fin 2)) (w := (1 : Fin 2)) snd1_9 hinv
      | ⟨5, _⟩, ⟨0, _⟩ =>
        simp only [step, target_tm, Turing.Tape.write, Turing.Tape.move, Option.map_some, Option.some.injEq] at hstep
        subst hstep; refine ⟨true, ?_, rfl⟩
        simp only [dirInv, ↓reduceIte]; rw [← evalBlankR_cons, ListBlank.cons_head_tail]
        exact use_sd1_right (b := (0 : Fin 2)) (w := (1 : Fin 2)) snd1_10 hinv
      | ⟨5, _⟩, ⟨1, _⟩ => simp [step, target_tm] at hstep

private theorem bind_step_iter_none : ∀ k : ℕ,
    (fun x : Option (Cfg (Fin 2) (Fin 6)) => x.bind (step target_tm))^[k] none = none
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    exact bind_step_iter_none k

private theorem multiStep_succ_left (c : Cfg (Fin 2) (Fin 6)) (k : ℕ) :
    multiStep target_tm c (k + 1) =
      match step target_tm c with
      | none => none
      | some c1 => multiStep target_tm c1 k := by
  change (fun x : Option (Cfg (Fin 2) (Fin 6)) => x.bind (step target_tm))^[k + 1] (some c) = _
  rw [Function.iterate_succ_apply]
  change (fun x : Option (Cfg (Fin 2) (Fin 6)) => x.bind (step target_tm))^[k] (step target_tm c) = _
  cases step target_tm c with
  | none => exact bind_step_iter_none k
  | some _ => rfl

private theorem multiStep_succ_split {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (h : multiStep target_tm c (k + 1) = some c') :
    ∃ c_mid, multiStep target_tm c k = some c_mid ∧ step target_tm c_mid = some c' := by
  induction k generalizing c with
  | zero => exact ⟨c, rfl, by simpa [multiStep_succ_left, multiStep] using h⟩
  | succ _ ih =>
    rw [multiStep_succ_left] at h
    cases hs : step target_tm c with
    | none => simp only [hs] at h; cases h
    | some _ =>
      rw [hs] at h
      rcases ih h with ⟨c_mid, h1, h2⟩
      exact ⟨c_mid, by rw [multiStep_succ_left, hs]; exact h1, h2⟩

private theorem multiStep_exists_dirInv : ∀ {k : ℕ} {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)},
    dirInv d c → multiStep target_tm c k = some c' → ∃ d', dirInv d' c'
  | 0, d, _, _, hinv, h => by simp [multiStep] at h; subst h; exact ⟨d, hinv⟩
  | _ + 1, _, c, _, hinv, h => by
    rw [multiStep_succ_left] at h
    cases hs : step target_tm c with
    | none => simp only [hs] at h; cases h
    | some _ =>
      rw [hs] at h
      rcases step_preserves_dirInv hinv hs with ⟨_, hinv1, _⟩
      exact multiStep_exists_dirInv hinv1 h

/-- Automatic DFA preservation for ANY `k ≥ 1` raw TM transition whose final step matches `d_final`. -/
private theorem multiStep_preserves_dirInv {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (hk : 1 ≤ k) (hinv : dirInv d c)
    (hms : multiStep target_tm c k = some c')
    (d_final : Bool)
    (hdir : GSFinalStepDir target_tm c k (if d_final then Dir.right else Dir.left)) :
    dirInv d_final c' := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq] at hms
  rcases multiStep_succ_split hms with ⟨c_prev, hprev, hstep⟩
  rcases hdir with ⟨c_prev2, hprev2, hmove⟩
  have heq : c_prev2 = c_prev := Option.some.inj (hprev2.symm.trans hprev)
  subst heq
  rcases multiStep_exists_dirInv hinv hprev with ⟨_, hinv_prev⟩
  rcases step_preserves_dirInv hinv_prev hstep with ⟨d', hinv', hmove'⟩
  have hdeq : (if d' then Dir.right else Dir.left) = (if d_final then Dir.right else Dir.left) :=
    Option.some.inj (hmove'.symm.trans hmove)
  cases d' <;> cases d_final <;> first | exact hinv' | simp at hdeq

-- Decompose `evalOneSidedValid guardSpec s = true` into `(headOkR, validL, validR, dfaR)`
private theorem evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      headOkR s.mode ((s.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧
      validL s.L = true ∧ validR s.R = true ∧
      evalOneSidedDfa dfaR s.mode s.R s.L = true := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  change (true = true ∧ headOkR s.mode _ = true ∧
    checkWordStackWindows winOkL s.L = true ∧
    checkWordStackWindows winOkR s.R = true ∧
    checkWordStackTail tailOkL s.L = true ∧
    checkWordStackTail tailOkR s.R = true ∧
    evalOneSidedDfa dfaR s.mode s.R s.L = true) ↔ _
  have hL : (checkWordStackWindows winOkL s.L = true ∧ checkWordStackTail tailOkL s.L = true) ↔
      validL s.L = true := by
    rw [← Bool.and_eq_true, validL_winTail_eq s.L]
  have hR : (checkWordStackWindows winOkR s.R = true ∧ checkWordStackTail tailOkR s.R = true) ↔
      validR s.R = true := by
    rw [← Bool.and_eq_true, validR_winTail_eq s.R]
  constructor
  · rintro ⟨_, hhr, hwL, hwR, htL, htR, hdfa⟩
    exact ⟨hhr, hL.mp ⟨hwL, htL⟩, hR.mp ⟨hwR, htR⟩, hdfa⟩
  · rintro ⟨hhr, hvL, hvR, hdfa⟩
    rcases hL.mpr hvL with ⟨hwL, htL⟩
    rcases hR.mpr hvR with ⟨hwR, htR⟩
    exact ⟨rfl, hhr, hwL, hwR, htL, htR, hdfa⟩

-- Nowhere-density on `R` via absorbing dead state `16` (`NoFactor [0, 1, 1, 1, 1, 0, 1]`)
private theorem dfa_dead_loop0 : stepR0Nat 16 = 16 := rfl
private theorem dfa_dead_loop1 : stepR1Nat 16 = 16 := rfl

private theorem dfa_dead_0111101 :
    allNat 20 (fun s => Nat.beq
      (stepR0Nat (stepR1Nat (stepR1Nat (stepR1Nat (stepR1Nat (stepR0Nat (stepR1Nat s))))))) 16) = true := rfl

private theorem dfa_dead_row_false :
    allNat 12 (fun row => allNat 16 (fun l4 => !(hasRawAcc row l4 16))) = true := rfl

private theorem hasRawAcc_dead_false {row l4 : ℕ} (hrow : row < 12) (hl4 : l4 < 16) :
    hasRawAcc row l4 16 = false := by
  have h := (allNat_iff 16 _).mp ((allNat_iff 12 _).mp dfa_dead_row_false row hrow) l4 hl4
  cases hb : hasRawAcc row l4 16 with
  | false => rfl
  | true => rw [hb] at h; cases h

private theorem evalBlankR_dead_append (p : List (Fin 2)) (rest : ListBlank (Fin 2))
    (h : evalBlankR rest = 16) : evalBlankR (p +> rest) = 16 := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    rw [lb_append_cons, evalBlankR_cons, ih]
    match a with
    | ⟨0, _⟩ => exact dfa_dead_loop0
    | ⟨1, _⟩ => exact dfa_dead_loop1

private theorem lb_split_at (t : ListBlank (Fin 2)) : ∀ n : ℕ,
    ∃ (p : List (Fin 2)) (rest : ListBlank (Fin 2)),
      p.length = n ∧ p +> rest = t ∧ ∀ j : ℕ, rest.nth j = t.nth (n + j)
  | 0 => ⟨[], t, rfl, rfl, fun j => by simp⟩
  | n + 1 => by
    rcases lb_split_at t.tail n with ⟨p, rest, hp, htail, hnth⟩
    refine ⟨t.head :: p, rest, by simp [hp], ?_, ?_⟩
    · rw [lb_append_cons, htail, ListBlank.cons_head_tail]
    · intro j
      rw [hnth j, Nat.succ_add, ListBlank.nth_succ]

/-- True Cantor cylinder-exclusion nowhere-density on `R` (`NoFactor [0, 1, 1, 1, 1, 0, 1]`). -/
private theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : SState => evalOneSidedValid guardSpec s = true)
      (fun s : SState => encGuardedHalf specR s.R) := by
  intro _ _ n
  refine ⟨[0, 1, 1, 1, 1, 0, 1], by decide, fun s' hv' ⟨_, hext⟩ => ?_⟩
  rcases (evalValid_iff s').mp hv' with ⟨_, _, _, hdfa⟩
  rw [dfaR_eval_eq] at hdfa
  have hne : evalBlankR (eR s'.R) ≠ 16 := by
    intro heq
    have hl := l4Blank_lt (eL s'.L)
    cases hm : s'.mode with
    | mAR =>
      rw [hm] at hdfa; dsimp only at hdfa
      rw [heq, hasRawAcc_dead_false (by decide) hl] at hdfa; exact Bool.false_ne_true hdfa
    | mBR0 =>
      rw [hm] at hdfa; dsimp only at hdfa
      rw [heq, hasRawAcc_dead_false (by decide) hl] at hdfa; exact Bool.false_ne_true hdfa
    | mBR1 =>
      rw [hm] at hdfa; dsimp only at hdfa
      rw [heq, dfa_dead_loop1, hasRawAcc_dead_false (by decide) hl] at hdfa; exact Bool.false_ne_true hdfa
    | mCL =>
      rw [hm] at hdfa; dsimp only at hdfa
      rw [heq, hasRawAcc_dead_false (by decide) hl] at hdfa; exact Bool.false_ne_true hdfa
    | mDR =>
      rw [hm] at hdfa; dsimp only at hdfa
      rw [heq, hasRawAcc_dead_false (by decide) hl] at hdfa; exact Bool.false_ne_true hdfa
    | mEL =>
      rw [hm] at hdfa; dsimp only at hdfa
      rw [heq, hasRawAcc_dead_false (by decide) hl] at hdfa; exact Bool.false_ne_true hdfa
  rcases lb_split_at (eR s'.R) n with ⟨p, rest, _, hsplit, hnth⟩
  have h0 : rest.head = 0 := by rw [← ListBlank.nth_zero, hnth 0]; exact hext 0 (by decide)
  have h1 : rest.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, hnth 1]; exact hext 1 (by decide)
  have h2 : rest.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 2]; exact hext 2 (by decide)
  have h3 : rest.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 3]; exact hext 3 (by decide)
  have h4 : rest.tail.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 4]; exact hext 4 (by decide)
  have h5 : rest.tail.tail.tail.tail.tail.head = 0 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 5]; exact hext 5 (by decide)
  have h6 : rest.tail.tail.tail.tail.tail.tail.head = 1 := by
    rw [← ListBlank.nth_zero, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, ← ListBlank.nth_succ, hnth 6]; exact hext 6 (by decide)
  set tail7 := rest.tail.tail.tail.tail.tail.tail.tail
  have hrest : rest = ListBlank.cons (0 : Fin 2) (ListBlank.cons 1 (ListBlank.cons 1
      (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 tail7)))))) := by
    have c0 := (ListBlank.cons_head_tail rest).symm
    have c1 := (ListBlank.cons_head_tail rest.tail).symm
    have c2 := (ListBlank.cons_head_tail rest.tail.tail).symm
    have c3 := (ListBlank.cons_head_tail rest.tail.tail.tail).symm
    have c4 := (ListBlank.cons_head_tail rest.tail.tail.tail.tail).symm
    have c5 := (ListBlank.cons_head_tail rest.tail.tail.tail.tail.tail).symm
    have c6 := (ListBlank.cons_head_tail rest.tail.tail.tail.tail.tail.tail).symm
    rw [h0] at c0; rw [h1] at c1; rw [h2] at c2; rw [h3] at c3
    rw [h4] at c4; rw [h5] at c5; rw [h6] at c6
    rw [c0, c1, c2, c3, c4, c5, c6]
  have hev_rest : evalBlankR rest = 16 := by
    rw [hrest]
    simp only [evalBlankR_cons]
    exact Nat.eq_of_beq_eq_true ((allNat_iff 20 _).mp dfa_dead_0111101 (evalBlankR tail7) (evalBlankR_lt tail7))
  have hev_full : evalBlankR (eR s'.R) = 16 := by
    rw [← hsplit]; exact evalBlankR_dead_append p rest hev_rest
  exact hne hev_full

-- Finite DFA empty-side exclusion checks (`rfl`!)
private theorem dfa_mBR_l0_false :
    allNat 20 (fun r => !(hasRawAcc 7 0 r)) = true := rfl

private theorem dfa_mEL_r0_even_false :
    allNat 8 (fun k => !(hasRawAcc 4 (2 * k) 0)) = true := rfl

private theorem mBR1_L_ne_nil {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hv : evalOneSidedValid guardSpec ⟨.mBR1, L, R⟩ = true) : L ≠ [] := by
  intro hL; subst hL
  have hdfa := ((evalValid_iff ⟨.mBR1, [], R⟩).mp hv).2.2.2
  rw [dfaR_eval_eq] at hdfa
  dsimp only at hdfa
  have hl0 : l4Blank (eL []) = 0 := by
    change ((default : ListBlank (Fin 2)).nth 0).val + 2 * ((default : ListBlank (Fin 2)).nth 1).val +
      4 * ((default : ListBlank (Fin 2)).nth 2).val + 8 * ((default : ListBlank (Fin 2)).nth 3).val = 0
    simp only [default_nth_zero]; rfl
  rw [hl0] at hdfa
  have h := (allNat_iff 20 _).mp dfa_mBR_l0_false (stepR1Nat (evalBlankR (eR R)))
    (stepR1Nat_lt (evalBlankR_lt (eR R)))
  rw [hdfa] at h; exact Bool.false_ne_true h

private theorem mEL_z_R_ne_nil {d : ℕ} {rest : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hv : evalOneSidedValid guardSpec ⟨.mEL, (.z, d) :: rest, R⟩ = true) : R ≠ [] := by
  intro hR; subst hR
  have hdfa := ((evalValid_iff ⟨.mEL, (.z, d) :: rest, []⟩).mp hv).2.2.2
  rw [dfaR_eval_eq] at hdfa
  dsimp only at hdfa
  have hev0 : evalBlankR (eR []) = 0 := rfl
  have hhead0 : (eL ((.z, d) :: rest)).nth 0 = 0 := by
    rw [eL_cons_z, lb_pow_singleton_nth 0 (d + 1) 0 (eL rest)]; simp
  have hl_even : l4Blank (eL ((.z, d) :: rest)) = 2 * (l4Blank (eL ((.z, d) :: rest)) / 2) := by
    unfold l4Blank; rw [hhead0]; omega
  have hlt : l4Blank (eL ((.z, d) :: rest)) / 2 < 8 := by
    have := l4Blank_lt (eL ((.z, d) :: rest)); omega
  have h := (allNat_iff 8 _).mp dfa_mEL_r0_even_false (l4Blank (eL ((.z, d) :: rest)) / 2) hlt
  rw [hev0, hl_even] at hdfa
  rw [hdfa] at h; exact Bool.false_ne_true h

-- ============================================================================
-- Section 4: Hygiene Preservation, Encodings, Bit-Lengths & Global Injectivity
-- ============================================================================

private abbrev c0 (t : ListBlank (Fin 2)) : ListBlank (Fin 2) := ListBlank.cons (0 : Fin 2) t
private abbrev c1 (t : ListBlank (Fin 2)) : ListBlank (Fin 2) := ListBlank.cons (1 : Fin 2) t

private theorem validL_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : validL (f :: rest) = true) : validL rest = true := by
  rcases f with ⟨t₁, d₁⟩
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₁ <;> cases t₂
    · simp [validL] at h
    · cases d₁ with
      | zero =>
        match d₂ with
        | 0 | 1 => exact h
        | _ + 2 => simp [validL] at h
      | succ _ => simp only [validL] at h; exact h
    · simp [validL] at h
    · exact h
    · simp [validL] at h
    · exact h
    · exact h
    · exact h
    · simp [validL] at h

private theorem validL_ne_head {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  intro heq; subst heq
  cases t₁ with
  | z => simp [validL] at h
  | o => simp [validL] at h
  | w => simp [validL] at h

private theorem validL_z_next {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.z, d) :: rest) = true) :
    ∃ d₂ rest₂, rest = (.o, d₂) :: rest₂ ∧ (d = 0 → d₂ < 2) := by
  cases rest with
  | nil => simp [validL] at h
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | z => simp [validL] at h
    | w => simp [validL] at h
    | o =>
      refine ⟨d₂, rest₂, rfl, fun hd => ?_⟩
      subst hd
      match d₂ with
      | 0 | 1 => omega
      | _ + 2 => simp [validL] at h

private theorem validR_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)}
    (h : validR (f :: rest) = true) : validR rest = true := by
  rcases f with ⟨t₁, d₁⟩
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₁ with
    | z =>
      match d₁ with
      | 0 => simp [validR] at h
      | 2 => simp [validR] at h
      | 1 => cases t₂ <;> first | exact h | (simp [validR] at h)
      | _ + 3 => cases t₂ <;> first | exact h | (simp [validR] at h)
    | o => cases t₂ <;> first | exact h | (simp [validR] at h)
    | w2 => cases t₂ <;> first | exact h | (simp [validR] at h)
    | w4 => cases t₂ <;> first | exact h | (simp [validR] at h)

private theorem validR_ne_head {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  intro heq; subst heq
  cases t₁ with
  | z => match d₁ with | 0 | 2 | 1 | _ + 3 => simp [validR] at h
  | o => simp [validR] at h
  | w2 => simp [validR] at h
  | w4 => simp [validR] at h

private theorem validR_z_next {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.z, d) :: rest) = true) :
    d ≠ 0 ∧ d ≠ 2 ∧ ∃ d₂ rest₂, rest = (.o, d₂) :: rest₂ := by
  cases rest with
  | nil => simp [validR] at h
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    match d with
    | 0 => simp [validR] at h
    | 2 => simp [validR] at h
    | 1 =>
      cases t₂ with
      | o => exact ⟨by omega, by omega, d₂, rest₂, rfl⟩
      | z | w2 | w4 => simp [validR] at h
    | _ + 3 =>
      cases t₂ with
      | o => exact ⟨by omega, by omega, d₂, rest₂, rfl⟩
      | z | w2 | w4 => simp [validR] at h

private theorem validL_cons_o (d : ℕ) {rest : List (TokL × ℕ)}
    (h : validL rest = true) (hne : ∀ d' r, rest ≠ (.o, d') :: r) :
    validL ((.o, d) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | o => exact (hne d₂ rest₂ rfl).elim
    | z => exact h
    | w => exact h

private theorem validL_cons_w (d : ℕ) {rest : List (TokL × ℕ)}
    (h : validL rest = true) (hne : ∀ d' r, rest ≠ (.w, d') :: r) :
    validL ((.w, d) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | w => exact (hne d₂ rest₂ rfl).elim
    | z => exact h
    | o => exact h

private theorem validL_peel_o {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.o, d) :: rest) = true) : validL (peelL .o d rest) = true := by
  cases d with
  | zero => exact validL_tail h
  | succ d' =>
    exact validL_cons_o d' (validL_tail h) (fun d₂ r heq => by
      subst heq; exact validL_ne_head h rfl)

private theorem validL_peel_w {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.w, d) :: rest) = true) : validL (peelL .w d rest) = true := by
  cases d with
  | zero => exact validL_tail h
  | succ d' =>
    exact validL_cons_w d' (validL_tail h) (fun d₂ r heq => by
      subst heq; exact validL_ne_head h rfl)

private theorem validL_pushOL (n : ℕ) {L : List (TokL × ℕ)}
    (h : validL L = true) : validL (pushOL n L) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
    cases L with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z => exact h
      | w => exact h
      | o =>
        exact validL_cons_o (d + n' + 1) (validL_tail h) (fun d₂ r heq => by
          subst heq; exact validL_ne_head h rfl)

private theorem validL_pushWL (n : ℕ) {L : List (TokL × ℕ)}
    (h : validL L = true) : validL (pushWL n L) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
    cases L with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z => exact h
      | o => exact h
      | w =>
        exact validL_cons_w (d + n' + 1) (validL_tail h) (fun d₂ r heq => by
          subst heq; exact validL_ne_head h rfl)

private theorem pushOL_head_eq_o (n : ℕ) (L : List (TokL × ℕ)) :
    ∃ d r, pushOL (n + 1) L = (.o, d) :: r := by
  cases L with
  | nil => exact ⟨n, [], rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o => exact ⟨d + n + 1, rest, rfl⟩
    | z => exact ⟨n, (.z, d) :: rest, rfl⟩
    | w => exact ⟨n, (.w, d) :: rest, rfl⟩

private theorem validL_pushZL (n : ℕ) {L : List (TokL × ℕ)}
    (h : validL L = true) : validL (pushZL n L) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
    cases L with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z =>
        rcases validL_z_next h with ⟨d₂, rest₂, rfl, _⟩
        have ht : validL ((.o, d₂) :: rest₂) = true := validL_tail h
        simp only [pushZL, validL]
        exact ht
      | w =>
        have hpo := validL_pushOL 3 (validL_peel_w h)
        rcases pushOL_head_eq_o 2 (peelL .w d rest) with ⟨d', r', heq⟩
        simp only [pushZL]
        rw [heq] at hpo ⊢
        simp only [validL]
        exact hpo
      | o =>
        cases n' with
        | zero =>
          match d with
          | 0 => exact h
          | 1 => exact h
          | 2 => exact validL_pushWL 1 (validL_tail h)
          | d3 + 3 =>
            have hv' : validL ((.o, d3) :: rest) = true :=
              validL_cons_o d3 (validL_tail h) (fun d₂ r heq => by
                subst heq; exact validL_ne_head h rfl)
            exact validL_pushWL 1 hv'
        | succ m =>
          simp only [pushZL, validL]
          exact h

private theorem validR_cons_o (d : ℕ) {rest : List (TokR × ℕ)}
    (h : validR rest = true) (hne : ∀ d' r, rest ≠ (.o, d') :: r) :
    validR ((.o, d) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | o => exact (hne d₂ rest₂ rfl).elim
    | z | w2 | w4 => exact h

private theorem validR_cons_w2 (d : ℕ) {rest : List (TokR × ℕ)}
    (h : validR rest = true) (hne : ∀ d' r, rest ≠ (.w2, d') :: r) :
    validR ((.w2, d) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | w2 => exact (hne d₂ rest₂ rfl).elim
    | z | o | w4 => exact h

private theorem validR_cons_w4 (d : ℕ) {rest : List (TokR × ℕ)}
    (h : validR rest = true) (hne : ∀ d' r, rest ≠ (.w4, d') :: r) :
    validR ((.w4, d) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | w4 => exact (hne d₂ rest₂ rfl).elim
    | z | o | w2 => exact h

private theorem validR_peel_o {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.o, d) :: rest) = true) : validR (peelR .o d rest) = true := by
  cases d with
  | zero => exact validR_tail h
  | succ d' =>
    exact validR_cons_o d' (validR_tail h) (fun d₂ r heq => by
      subst heq; exact validR_ne_head h rfl)

private theorem validR_peel_w2 {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.w2, d) :: rest) = true) : validR (peelR .w2 d rest) = true := by
  cases d with
  | zero => exact validR_tail h
  | succ d' =>
    exact validR_cons_w2 d' (validR_tail h) (fun d₂ r heq => by
      subst heq; exact validR_ne_head h rfl)

private theorem validR_peel_w4 {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.w4, d) :: rest) = true) : validR (peelR .w4 d rest) = true := by
  cases d with
  | zero => exact validR_tail h
  | succ d' =>
    exact validR_cons_w4 d' (validR_tail h) (fun d₂ r heq => by
      subst heq; exact validR_ne_head h rfl)

private theorem validR_pushOR (n : ℕ) {R : List (TokR × ℕ)}
    (h : validR R = true) : validR (pushOR n R) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
    cases R with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | w2 | w4 => exact h
      | o =>
        exact validR_cons_o (d + n' + 1) (validR_tail h) (fun d₂ r heq => by
          subst heq; exact validR_ne_head h rfl)

private theorem validR_pushW2R (n : ℕ) {R : List (TokR × ℕ)}
    (h : validR R = true) : validR (pushW2R n R) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
    cases R with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | o | w4 => exact h
      | w2 =>
        exact validR_cons_w2 (d + n' + 1) (validR_tail h) (fun d₂ r heq => by
          subst heq; exact validR_ne_head h rfl)

private theorem validR_pushW4R (n : ℕ) {R : List (TokR × ℕ)}
    (h : validR R = true) : validR (pushW4R n R) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
    cases R with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | o | w2 => exact h
      | w4 =>
        exact validR_cons_w4 (d + n' + 1) (validR_tail h) (fun d₂ r heq => by
          subst heq; exact validR_ne_head h rfl)

private theorem pushOR_head_eq_o (n : ℕ) (R : List (TokR × ℕ)) :
    ∃ d r, pushOR (n + 1) R = (.o, d) :: r := by
  cases R with
  | nil => exact ⟨n, [], rfl⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o => exact ⟨d + n + 1, rest, rfl⟩
    | z => exact ⟨n, (.z, d) :: rest, rfl⟩
    | w2 => exact ⟨n, (.w2, d) :: rest, rfl⟩
    | w4 => exact ⟨n, (.w4, d) :: rest, rfl⟩

private theorem validR_pushZR (n : ℕ) {R : List (TokR × ℕ)}
    (h : validR R = true) : validR (pushZR n R) = true := by
  cases n with
  | zero => exact h
  | succ n' =>
    cases R with
    | nil => rfl
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o =>
        match n' with
        | 0 => exact validR_pushW2R 1 (validR_peel_o h)
        | 2 => exact validR_pushW4R 1 (validR_peel_o h)
        | 1 => exact h
        | _ + 3 => exact h
      | z =>
        rcases validR_z_next h with ⟨hd0, hd2, d₂, rest₂, rfl⟩
        have ht : validR ((.o, d₂) :: rest₂) = true := validR_tail h
        match n', d with
        | 0, 1 => exact validR_pushW4R 1 (validR_peel_o ht)
        | k + 1, 1 =>
          change validR ((.z, 1 + (k + 1) + 1) :: (.o, d₂) :: rest₂) = true
          have hsum : 1 + (k + 1) + 1 = k + 3 := by omega
          rw [hsum]; exact ht
        | _, 0 => exact (hd0 rfl).elim
        | _, 2 => exact (hd2 rfl).elim
        | k, d' + 3 =>
          change validR ((.z, d' + 3 + k + 1) :: (.o, d₂) :: rest₂) = true
          have hsum : d' + 3 + k + 1 = (d' + k + 1) + 3 := by omega
          rw [hsum]; exact ht
      | w2 =>
        have hrem := validR_peel_w2 h
        match n' with
        | 1 => exact validR_pushW4R 1 hrem
        | 0 =>
          have hpo := validR_pushOR 1 hrem
          rcases pushOR_head_eq_o 0 (peelR .w2 d rest) with ⟨d', r', heq⟩
          change validR ((.z, 1) :: pushOR 1 (peelR .w2 d rest)) = true
          rw [heq] at hpo ⊢; exact hpo
        | k + 2 =>
          have hpo := validR_pushOR 1 hrem
          rcases pushOR_head_eq_o 0 (peelR .w2 d rest) with ⟨d', r', heq⟩
          change validR ((.z, k + 3) :: pushOR 1 (peelR .w2 d rest)) = true
          rw [heq] at hpo ⊢; exact hpo
      | w4 =>
        have hpo := validR_pushOR 1 (validR_peel_w4 h)
        rcases pushOR_head_eq_o 0 (peelR .w4 d rest) with ⟨d', r', heq⟩
        change validR ((.z, n' + 3) :: pushOR 1 (peelR .w4 d rest)) = true
        rw [heq] at hpo ⊢; exact hpo

-- Encoding preservation lemmas for all `push*` and `peel*` operations

private theorem eL_peelL (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) :
    specL.word t +> eL (peelL t d rest) = eL ((t, d) :: rest) := by
  cases d with
  | zero =>
    cases t with
    | z => rw [peelL, eL_cons_z]; rfl
    | o => rw [peelL, eL_cons_o]; rfl
    | w => rw [peelL, eL_cons_w]; rfl
  | succ d' =>
    cases t with
    | z => rw [peelL, eL_cons_z, eL_cons_z, pow_succ_list, lb_append_assoc]; rfl
    | o => rw [peelL, eL_cons_o, eL_cons_o, pow_succ_list, lb_append_assoc]; rfl
    | w => rw [peelL, eL_cons_w, eL_cons_w, pow_succ_list, lb_append_assoc]; rfl

private theorem eR_peelR (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) :
    specR.word t +> eR (peelR t d rest) = eR ((t, d) :: rest) := by
  cases d with
  | zero =>
    cases t with
    | z => rw [peelR, eR_cons_z]; rfl
    | o => rw [peelR, eR_cons_o]; rfl
    | w2 => rw [peelR, eR_cons_w2]; rfl
    | w4 => rw [peelR, eR_cons_w4]; rfl
  | succ d' =>
    cases t with
    | z => rw [peelR, eR_cons_z, eR_cons_z, pow_succ_list, lb_append_assoc]; rfl
    | o => rw [peelR, eR_cons_o, eR_cons_o, pow_succ_list, lb_append_assoc]; rfl
    | w2 => rw [peelR, eR_cons_w2, eR_cons_w2, pow_succ_list, lb_append_assoc]; rfl
    | w4 => rw [peelR, eR_cons_w4, eR_cons_w4, pow_succ_list, lb_append_assoc]; rfl

private theorem eL_pushOL (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushOL n L) = (([1] : List (Fin 2)) ^ n) +> eL L := by
  cases n with
  | zero => rfl
  | succ n' =>
    cases L with
    | nil => simp only [pushOL]; rw [eL_cons_o]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | w => simp only [pushOL]; rw [eL_cons_o]
      | o =>
        simp only [pushOL]
        rw [eL_cons_o, eL_cons_o]
        have hadd : d + n' + 1 + 1 = (n' + 1) + (d + 1) := by omega
        rw [hadd, pow_add_list, lb_append_assoc]

private theorem eL_pushWL (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushWL n L) = (([0, 1, 1, 1] : List (Fin 2)) ^ n) +> eL L := by
  cases n with
  | zero => rfl
  | succ n' =>
    cases L with
    | nil => simp only [pushWL]; rw [eL_cons_w]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | o => simp only [pushWL]; rw [eL_cons_w]
      | w =>
        simp only [pushWL]
        rw [eL_cons_w, eL_cons_w]
        have hadd : d + n' + 1 + 1 = (n' + 1) + (d + 1) := by omega
        rw [hadd, pow_add_list, lb_append_assoc]

private theorem eL_pushZL (n : ℕ) (L : List (TokL × ℕ)) :
    eL (pushZL n L) = (([0] : List (Fin 2)) ^ n) +> eL L := by
  cases n with
  | zero => rfl
  | succ n' =>
    cases L with
    | nil => exact (zeros_append_default (n' + 1)).symm
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z =>
        simp only [pushZL]
        rw [eL_cons_z, eL_cons_z]
        have hadd : d + n' + 1 + 1 = (n' + 1) + (d + 1) := by omega
        rw [hadd, pow_add_list, lb_append_assoc]
      | w =>
        simp only [pushZL]
        rw [eL_cons_z, eL_pushOL]
        have hz : ([0] : List (Fin 2)) ^ (n' + 2) = ([0] : List (Fin 2)) ^ (n' + 1) ++ [0] := by
          rw [show n' + 2 = (n' + 1) + 1 by omega, pow_add_list]; rfl
        rw [hz, lb_append_assoc]
        have h3 : [0] +> (([1] : List (Fin 2)) ^ 3 +> eL (peelL .w d rest)) =
            specL.word .w +> eL (peelL .w d rest) := rfl
        rw [h3, eL_peelL .w d rest]
      | o =>
        cases n' with
        | zero =>
          match d with
          | 0 => simp only [pushZL]; rw [eL_cons_z]
          | 1 => simp only [pushZL]; rw [eL_cons_z]
          | 2 =>
            simp only [pushZL]
            rw [eL_pushWL, eL_cons_o]
            rfl
          | d3 + 3 =>
            simp only [pushZL]
            rw [eL_pushWL]
            have hL : eL ((.o, d3 + 3) :: rest) = ([1] : List (Fin 2)) ^ 3 +> eL ((.o, d3) :: rest) := by
              rw [eL_cons_o, eL_cons_o, show d3 + 3 + 1 = 3 + (d3 + 1) by omega,
                pow_add_list, lb_append_assoc]
            rw [hL]; rfl
        | succ m => simp only [pushZL]; rw [eL_cons_z]

private theorem eR_pushOR (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushOR n R) = (([1] : List (Fin 2)) ^ n) +> eR R := by
  cases n with
  | zero => rfl
  | succ n' =>
    cases R with
    | nil => simp only [pushOR]; rw [eR_cons_o]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | w2 | w4 => simp only [pushOR]; rw [eR_cons_o]
      | o =>
        simp only [pushOR]
        rw [eR_cons_o, eR_cons_o]
        have hadd : d + n' + 1 + 1 = (n' + 1) + (d + 1) := by omega
        rw [hadd, pow_add_list, lb_append_assoc]

private theorem eR_pushW2R (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushW2R n R) = (([0, 1] : List (Fin 2)) ^ n) +> eR R := by
  cases n with
  | zero => rfl
  | succ n' =>
    cases R with
    | nil => simp only [pushW2R]; rw [eR_cons_w2]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | o | w4 => simp only [pushW2R]; rw [eR_cons_w2]
      | w2 =>
        simp only [pushW2R]
        rw [eR_cons_w2, eR_cons_w2]
        have hadd : d + n' + 1 + 1 = (n' + 1) + (d + 1) := by omega
        rw [hadd, pow_add_list, lb_append_assoc]

private theorem eR_pushW4R (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushW4R n R) = (([0, 0, 0, 1] : List (Fin 2)) ^ n) +> eR R := by
  cases n with
  | zero => rfl
  | succ n' =>
    cases R with
    | nil => simp only [pushW4R]; rw [eR_cons_w4]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | o | w2 => simp only [pushW4R]; rw [eR_cons_w4]
      | w4 =>
        simp only [pushW4R]
        rw [eR_cons_w4, eR_cons_w4]
        have hadd : d + n' + 1 + 1 = (n' + 1) + (d + 1) := by omega
        rw [hadd, pow_add_list, lb_append_assoc]

private theorem eR_pushZR (n : ℕ) (R : List (TokR × ℕ)) :
    eR (pushZR n R) = (([0] : List (Fin 2)) ^ n) +> eR R := by
  cases n with
  | zero => rfl
  | succ n' =>
    cases R with
    | nil => exact (zeros_append_default (n' + 1)).symm
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o =>
        match n' with
        | 0 =>
          simp only [pushZR]; rw [eR_pushW2R, ← eR_peelR .o d rest]; rfl
        | 2 =>
          simp only [pushZR]; rw [eR_pushW4R, ← eR_peelR .o d rest]; rfl
        | 1 => simp only [pushZR]; rw [eR_cons_z]
        | _ + 3 => simp only [pushZR]; rw [eR_cons_z]
      | z =>
        cases n' with
        | zero =>
          match d with
          | 1 =>
            cases rest with
            | nil => simp only [pushZR]; rw [eR_cons_z, eR_cons_z]; rfl
            | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | o =>
                simp only [pushZR]
                rw [eR_pushW4R, eR_cons_z, ← eR_peelR .o d₂ rest₂]; rfl
              | z =>
                simp only [pushZR]
                rw [eR_cons_z (d := 1 + 0 + 1), eR_cons_z (d := 1)]; rfl
              | w2 | w4 =>
                simp only [pushZR]
                rw [eR_cons_z, eR_cons_z]; rfl
          | 0 =>
            simp only [pushZR]
            rw [eR_cons_z, eR_cons_z]; rfl
          | d' + 2 =>
            simp only [pushZR]
            rw [eR_cons_z, eR_cons_z]
            have hadd : d' + 2 + 0 + 1 + 1 = 1 + (d' + 2 + 1) := by omega
            rw [hadd, pow_add_list, lb_append_assoc]
        | succ k =>
          simp only [pushZR]
          rw [eR_cons_z, eR_cons_z]
          have hadd : d + (k + 1) + 1 + 1 = (k + 1 + 1) + (d + 1) := by omega
          rw [hadd, pow_add_list, lb_append_assoc]
      | w2 =>
        match n' with
        | 1 => simp only [pushZR]; rw [eR_pushW4R, ← eR_peelR .w2 d rest]; rfl
        | 0 => simp only [pushZR]; rw [eR_cons_z, eR_pushOR, ← eR_peelR .w2 d rest]; rfl
        | k + 2 =>
          simp only [pushZR]
          rw [eR_cons_z, eR_pushOR, ← eR_peelR .w2 d rest]
          have hz : ([0] : List (Fin 2)) ^ (k + 4) = ([0] : List (Fin 2)) ^ (k + 3) ++ [0] := by
            rw [show k + 4 = (k + 3) + 1 by omega, pow_add_list]; rfl
          rw [hz, lb_append_assoc]; rfl
      | w4 =>
        simp only [pushZR]
        rw [eR_cons_z, eR_pushOR, ← eR_peelR .w4 d rest]
        have hz : ([0] : List (Fin 2)) ^ (n' + 4) = ([0] : List (Fin 2)) ^ (n' + 1) ++ [0, 0, 0] := by
          rw [show n' + 4 = (n' + 1) + 3 by omega, pow_add_list]; rfl
        rw [hz, lb_append_assoc]; rfl

-- Bit-length lemmas for all `push*` and `peel*` operations

private theorem body_lenL_z : (specL.word .z).length = 1 := rfl
private theorem body_lenL_o : (specL.word .o).length = 1 := rfl
private theorem body_lenL_w : (specL.word .w).length = 4 := rfl
private theorem body_lenR_z : (specR.word .z).length = 1 := rfl
private theorem body_lenR_o : (specR.word .o).length = 1 := rfl
private theorem body_lenR_w2 : (specR.word .w2).length = 2 := rfl
private theorem body_lenR_w4 : (specR.word .w4).length = 4 := rfl

private theorem bitLenL_peelL {t : TokL} {d : ℕ} {rest : List (TokL × ℕ)} :
    guardedStackBitLen specL (peelL t d rest) + (specL.word t).length =
      guardedStackBitLen specL ((t, d) :: rest) := by
  cases d <;> cases t
  · simp only [peelL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, body_lenL_z]; omega
  · simp only [peelL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o, body_lenL_o]; omega
  · simp only [peelL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w, body_lenL_w]; omega
  · simp only [peelL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, body_lenL_z]; omega
  · simp only [peelL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o, body_lenL_o]; omega
  · simp only [peelL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w, body_lenL_w]; omega

private theorem bitLenR_peelR {t : TokR} {d : ℕ} {rest : List (TokR × ℕ)} :
    guardedStackBitLen specR (peelR t d rest) + (specR.word t).length =
      guardedStackBitLen specR ((t, d) :: rest) := by
  cases d <;> cases t
  · simp only [peelR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, body_lenR_z]; omega
  · simp only [peelR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o, body_lenR_o]; omega
  · simp only [peelR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, body_lenR_w2]; omega
  · simp only [peelR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4, body_lenR_w4]; omega
  · simp only [peelR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, body_lenR_z]; omega
  · simp only [peelR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o, body_lenR_o]; omega
  · simp only [peelR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, body_lenR_w2]; omega
  · simp only [peelR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4, body_lenR_w4]; omega

private theorem bitLenL_pushOL (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushOL n L) = n + guardedStackBitLen specL L := by
  cases n with
  | zero => simp only [pushOL, Nat.zero_add]
  | succ n' =>
    cases L with
    | nil => simp only [pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o, Nat.add_zero]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z => simp only [pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]
      | w => simp only [pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]
      | o => simp only [pushOL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]; omega

private theorem bitLenL_pushWL (n : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushWL n L) = 4 * n + guardedStackBitLen specL L := by
  cases n with
  | zero => simp only [pushWL, Nat.mul_zero, Nat.zero_add]
  | succ n' =>
    cases L with
    | nil => simp only [pushWL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w, Nat.add_zero]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z => simp only [pushWL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w]
      | o => simp only [pushWL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w]
      | w => simp only [pushWL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w]; omega

private theorem bitLenL_pushZL_ne (n : ℕ) {L : List (TokL × ℕ)} (hne : L ≠ []) :
    guardedStackBitLen specL (pushZL n L) = n + guardedStackBitLen specL L := by
  cases n with
  | zero => simp only [pushZL, Nat.zero_add]
  | succ n' =>
    cases L with
    | nil => exact (hne rfl).elim
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z => simp only [pushZL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z]; omega
      | w =>
        have hpeel := @bitLenL_peelL .w d rest
        rw [body_lenL_w] at hpeel
        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hpeel
        simp only [pushZL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, bitLenL_pushOL]
        omega
      | o =>
        cases n' with
        | zero =>
          match d with
          | 0 => simp only [pushZL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z]
          | 1 => simp only [pushZL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z]
          | 2 => simp only [pushZL, bitLenL_pushWL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]; omega
          | _ + 3 => simp only [pushZL, bitLenL_pushWL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]; omega
        | succ _ => simp only [pushZL, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z]

private theorem bitLenR_pushOR (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushOR n R) = n + guardedStackBitLen specR R := by
  cases n with
  | zero => simp only [pushOR, Nat.zero_add]
  | succ n' =>
    cases R with
    | nil => simp only [pushOR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o, Nat.add_zero]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | w2 | w4 => simp only [pushOR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o]
      | o => simp only [pushOR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o]; omega

private theorem bitLenR_pushW2R (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushW2R n R) = 2 * n + guardedStackBitLen specR R := by
  cases n with
  | zero => simp only [pushW2R, Nat.mul_zero, Nat.zero_add]
  | succ n' =>
    cases R with
    | nil => simp only [pushW2R, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, Nat.add_zero]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | o | w4 => simp only [pushW2R, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2]
      | w2 => simp only [pushW2R, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2]; omega

private theorem bitLenR_pushW4R (n : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushW4R n R) = 4 * n + guardedStackBitLen specR R := by
  cases n with
  | zero => simp only [pushW4R, Nat.mul_zero, Nat.zero_add]
  | succ n' =>
    cases R with
    | nil => simp only [pushW4R, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4, Nat.add_zero]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z | o | w2 => simp only [pushW4R, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4]
      | w4 => simp only [pushW4R, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4]; omega

private theorem bitLenR_pushZR_ne (n : ℕ) {R : List (TokR × ℕ)} (hne : R ≠ []) :
    guardedStackBitLen specR (pushZR n R) = n + guardedStackBitLen specR R := by
  cases n with
  | zero => simp only [pushZR, Nat.zero_add]
  | succ n' =>
    cases R with
    | nil => exact (hne rfl).elim
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o =>
        have hpeel := @bitLenR_peelR .o d rest
        rw [body_lenR_o] at hpeel
        match n' with
        | 0 => simp only [pushZR, bitLenR_pushW2R]; omega
        | 2 => simp only [pushZR, bitLenR_pushW4R]; omega
        | 1 => simp only [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]
        | _ + 3 => simp only [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]
      | z =>
        match n', d, rest with
        | 0, 1, (.o, d₂) :: rest₂ =>
          have hpeel := @bitLenR_peelR .o d₂ rest₂
          rw [body_lenR_o] at hpeel
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hpeel
          simp only [pushZR, bitLenR_pushW4R, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]
          omega
        | 0, 1, [] => simp only [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]
        | 0, 1, (.z, _) :: _ | 0, 1, (.w2, _) :: _ | 0, 1, (.w4, _) :: _ =>
          simp only [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]; omega
        | 0, 0, _ | 0, _ + 2, _ | _ + 1, _, _ =>
          simp only [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]; omega
      | w2 =>
        have hpeel := @bitLenR_peelR .w2 d rest
        rw [body_lenR_w2] at hpeel
        match n' with
        | 1 => simp only [pushZR, bitLenR_pushW4R]; omega
        | 0 =>
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hpeel
          simp only [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, bitLenR_pushOR]; omega
        | _ + 2 =>
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hpeel
          simp only [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, bitLenR_pushOR]; omega
      | w4 =>
        have hpeel := @bitLenR_peelR .w4 d rest
        rw [body_lenR_w4] at hpeel
        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hpeel
        simp only [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, bitLenR_pushOR]; omega

-- Structural canonicalization (`GuardedMergedFrames` + `GuardedAnchoredFrames`)


private theorem pushW2R_one_headOkR (x : List (TokR × ℕ)) :
    headOkR .mBR0 (((pushW2R 1 x).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases x with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

private theorem pushW4R_one_headOkR (x : List (TokR × ℕ)) :
    headOkR .mBR0 (((pushW4R 1 x).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases x with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

private theorem pushZR_one_headOkR (R : List (TokR × ℕ)) :
    headOkR .mBR0 (((pushZR 1 R).take 2).map fun f => (f.1, tagWordStackCount f.2)) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o => exact pushW2R_one_headOkR (peelR .o d rest)
    | z =>
      match d, rest with
      | 1, (.o, d₂) :: rest₂ => exact pushW4R_one_headOkR (peelR .o d₂ rest₂)
      | 1, [] => rfl
      | 1, (.z, _) :: _ => rfl
      | 1, (.w2, _) :: _ => rfl
      | 1, (.w4, _) :: _ => rfl
      | 0, _ => rfl
      | _ + 2, _ => rfl
    | w2 => rfl
    | w4 => rfl

-- `GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`, `No3DistinctNonPrimGe2`,
-- `GuardedAnchoredFrames`, `NoAdjNonPrimRawNonComm`, and `GuardedCoalescedWord`

private theorem merged_of_validL : ∀ {L : List (TokL × ℕ)},
    validL L = true → GuardedMergedFrames specL L
  | [], _ => trivial
  | [(_, _)], _ => fun h => by simp [specL] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv =>
    ⟨fun h => by simp [specL] at h,
     fun _ => validL_ne_head hv,
     merged_of_validL (validL_tail hv)⟩

private theorem merged_of_validR : ∀ {R : List (TokR × ℕ)},
    validR R = true → GuardedMergedFrames specR R
  | [], _ => trivial
  | [(_, _)], _ => fun h => by simp [specR] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv =>
    ⟨fun h => by simp [specR] at h,
     fun _ => validR_ne_head hv,
     merged_of_validR (validR_tail hv)⟩

private theorem noAdjStride0_L : ∀ (L : List (TokL × ℕ)), NoAdjStride0 specL L
  | [] => trivial
  | [_] => trivial
  | (_, _) :: f₂ :: rest => ⟨fun h => by simp [specL] at h, noAdjStride0_L (f₂ :: rest)⟩

private theorem noAdjStride0_R : ∀ (R : List (TokR × ℕ)), NoAdjStride0 specR R
  | [] => trivial
  | [_] => trivial
  | (_, _) :: f₂ :: rest => ⟨fun h => by simp [specR] at h, noAdjStride0_R (f₂ :: rest)⟩

private theorem noTripleCommute_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → NoTripleCommute specL L
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
    refine ⟨?_, noTripleCommute_L (validL_tail hv)⟩
    intro ⟨hcomm, _⟩
    have hne := validL_ne_head hv
    cases t₁ <;> cases t₂ <;> first | exact hne rfl | simp [specL] at hcomm

private theorem noTripleCommute_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → NoTripleCommute specR R
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
    refine ⟨?_, noTripleCommute_R (validR_tail hv)⟩
    intro ⟨hcomm, _⟩
    have hne := validR_ne_head hv
    cases t₁ <;> cases t₂ <;> first | exact hne rfl | simp [specR] at hcomm

private theorem no3Distinct_L : ∀ (L : List (TokL × ℕ)), No3DistinctNonPrimGe2 specL L
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
    refine ⟨?_, no3Distinct_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
    intro ⟨h1, h2, _, h12, _, _⟩
    cases t₁ <;> cases t₂ <;> first
      | exact h12 rfl
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)

private theorem no3Distinct_R : ∀ (R : List (TokR × ℕ)), No3DistinctNonPrimGe2 specR R
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
    refine ⟨?_, no3Distinct_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
    intro ⟨h1, h2, h3, h12, h23, h13, _⟩
    cases t₁ <;> cases t₂ <;> cases t₃ <;> first
      | exact h12 rfl | exact h23 rfl | exact h13 rfl
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | exact absurd h3 (by decide)

private theorem anchored_of_validL : ∀ {L : List (TokL × ℕ)},
    validL L = true → GuardedAnchoredFrames specL L
  | [], _ => trivial
  | [(.z, _)], hv => by simp [validL] at hv
  | [(.o, _)], _ => Or.inl ⟨(1 : Fin 2), by simp [specL], by decide⟩
  | [(.w, _)], _ => Or.inl ⟨(1 : Fin 2), by simp [specL], by decide⟩
  | _ :: r₂ :: rest, hv => by
    change GuardedAnchoredFrames specL (r₂ :: rest)
    exact anchored_of_validL (validL_tail hv)

private theorem anchored_of_validR : ∀ {R : List (TokR × ℕ)},
    validR R = true → GuardedAnchoredFrames specR R
  | [], _ => trivial
  | [(.z, _)], hv => by simp [validR] at hv
  | [(.o, _)], _ => Or.inl ⟨(1 : Fin 2), by simp [specR], by decide⟩
  | [(.w2, _)], _ => Or.inl ⟨(1 : Fin 2), by simp [specR], by decide⟩
  | [(.w4, _)], _ => Or.inl ⟨(1 : Fin 2), by simp [specR], by decide⟩
  | _ :: r₂ :: rest, hv => by
    change GuardedAnchoredFrames specR (r₂ :: rest)
    exact anchored_of_validR (validR_tail hv)

-- Index-wise `NoAdjNonPrimRawNonComm` proofs via `w.drop p ++ w.take p = w`
private theorem not_proper_power_of_shift {w : List (Fin 2)}
    (h : ∀ p : ℕ, 1 ≤ p → 2 * p ≤ w.length → w.drop p ++ w.take p = w → False) :
    gsIsProperPower w = true → False := by
  intro hp
  unfold gsIsProperPower at hp
  dsimp only at hp
  split at hp
  · exact Bool.false_ne_true hp
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hp
    rcases hp with ⟨i, hi, hmod, hrot⟩
    have hdvd : (i + 1) ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      match k with
      | 0 => omega
      | 1 => omega
      | _ + 2 => omega
    have h2p : 2 * (i + 1) ≤ w.length := by
      rw [hk]
      calc 2 * (i + 1) = (i + 1) * 2 := Nat.mul_comm 2 (i + 1)
        _ ≤ (i + 1) * k := Nat.mul_le_mul_left (i + 1) hk2
    exact h (i + 1) (by omega) h2p hrot

private theorem getElem_idx_eq {w : List (Fin 2)} {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (h : i = j) :
    w[i]'hi = w[j]'hj := by
  subst h; rfl

private theorem rot_ge {w : List (Fin 2)} {p : ℕ} (hrot : w.drop p ++ w.take p = w)
    {i : ℕ} (hi : p + i < w.length) :
    w[p + i]'hi = w[i]'(by omega) := by
  have hq : (w.drop p ++ w.take p)[i]? = w[i]? := congrArg (fun l : List (Fin 2) => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega),
    List.getElem?_drop, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by omega : i < w.length)] at hq
  exact Option.some.inj hq

private theorem rot_wrap {w : List (Fin 2)} {p : ℕ} (hp : p ≤ w.length)
    (hrot : w.drop p ++ w.take p = w)
    {i : ℕ} (hi : i < p) :
    w[i]'(by omega) = w[w.length - p + i]'(by omega) := by
  have hq : (w.drop p ++ w.take p)[w.length - p + i]? = w[w.length - p + i]? :=
    congrArg (fun l : List (Fin 2) => l[w.length - p + i]?) hrot
  have hlen : (w.drop p).length = w.length - p := List.length_drop
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
    show w.length - p + i - (w.length - p) = i by omega,
    List.getElem?_take_of_lt hi,
    List.getElem?_eq_getElem (by omega : i < w.length),
    List.getElem?_eq_getElem (by omega : w.length - p + i < w.length)] at hq
  exact Option.some.inj hq

private theorem len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by
  rw [pow_len]; simp
private theorem len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by
  rw [pow_len]; simp
private theorem len_pow01 (a : ℕ) : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by
  rw [pow_len]; simp [Nat.mul_comm]
private theorem len_pow0111 (a : ℕ) : (([0, 1, 1, 1] : List (Fin 2)) ^ a).length = 4 * a := by
  rw [pow_len]; simp [Nat.mul_comm]
private theorem len_pow0001 (a : ℕ) : (([0, 0, 0, 1] : List (Fin 2)) ^ a).length = 4 * a := by
  rw [pow_len]; simp [Nat.mul_comm]

private theorem getElem_pow0 (a i : ℕ) (hi : i < (([0] : List (Fin 2)) ^ a).length) :
    (([0] : List (Fin 2)) ^ a)[i]'hi = (0 : Fin 2) := by
  induction a generalizing i with
  | zero => simp [pow_zero_list] at hi
  | succ a ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by rw [len_pow0] at hi ⊢; omega)

private theorem getElem_pow1 (a i : ℕ) (hi : i < (([1] : List (Fin 2)) ^ a).length) :
    (([1] : List (Fin 2)) ^ a)[i]'hi = (1 : Fin 2) := by
  induction a generalizing i with
  | zero => simp [pow_zero_list] at hi
  | succ a ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by rw [len_pow1] at hi ⊢; omega)

private theorem getElem_pow01 (a i : ℕ) (hi : i < (([0, 1] : List (Fin 2)) ^ a).length) :
    (([0, 1] : List (Fin 2)) ^ a)[i]'hi = if i % 2 = 0 then (0 : Fin 2) else 1 := by
  induction a generalizing i with
  | zero => simp [pow_zero_list] at hi
  | succ a ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i' + 2 =>
      have hi' : i' < (([0, 1] : List (Fin 2)) ^ a).length := by rw [len_pow01] at hi ⊢; omega
      change (([0, 1] : List (Fin 2)) ^ a)[i']'hi' = _
      rw [ih i' hi', show (i' + 2) % 2 = i' % 2 by omega]

private theorem getElem_pow0111 (a i : ℕ) (hi : i < (([0, 1, 1, 1] : List (Fin 2)) ^ a).length) :
    (([0, 1, 1, 1] : List (Fin 2)) ^ a)[i]'hi = if i % 4 = 0 then (0 : Fin 2) else 1 := by
  induction a generalizing i with
  | zero => simp [pow_zero_list] at hi
  | succ a ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | i' + 4 =>
      have hi' : i' < (([0, 1, 1, 1] : List (Fin 2)) ^ a).length := by rw [len_pow0111] at hi ⊢; omega
      change (([0, 1, 1, 1] : List (Fin 2)) ^ a)[i']'hi' = _
      rw [ih i' hi', show (i' + 4) % 4 = i' % 4 by omega]

private theorem getElem_pow0001 (a i : ℕ) (hi : i < (([0, 0, 0, 1] : List (Fin 2)) ^ a).length) :
    (([0, 0, 0, 1] : List (Fin 2)) ^ a)[i]'hi = if i % 4 = 3 then (1 : Fin 2) else 0 := by
  induction a generalizing i with
  | zero => simp [pow_zero_list] at hi
  | succ a ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | i' + 4 =>
      have hi' : i' < (([0, 0, 0, 1] : List (Fin 2)) ^ a).length := by rw [len_pow0001] at hi ⊢; omega
      change (([0, 0, 0, 1] : List (Fin 2)) ^ a)[i']'hi' = _
      rw [ih i' hi', show (i' + 4) % 4 = i' % 4 by omega]

private theorem not_pp_0_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ ([1] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ ([1] ^ b)).length = a + b := by
    simp [len_pow0, len_pow1]
  rw [hlen] at h2p
  by_cases hpb : p ≤ b
  · have h := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0,
      List.getElem_append_right (by rw [hlen, len_pow0]; omega), getElem_pow1] at h
    exact absurd h (by decide)
  · have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0,
      List.getElem_append_right (by rw [hlen, len_pow0]; omega), getElem_pow1] at h
    exact absurd h (by decide)

private theorem not_pp_1_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ ([0] ^ b)).length = a + b := by
    simp [len_pow1, len_pow0]
  rw [hlen] at h2p
  by_cases hpb : p ≤ b
  · have h := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1,
      List.getElem_append_right (by rw [hlen, len_pow1]; omega), getElem_pow0] at h
    exact absurd h (by decide)
  · have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1,
      List.getElem_append_right (by rw [hlen, len_pow1]; omega), getElem_pow0] at h
    exact absurd h (by decide)

private theorem not_pp_1_0111 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 4 * b := by simp [w, len_pow1, len_pow0111]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a - p) = a by omega)).trans ?_
      dsimp only [w]
      rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow0111, len_pow1]
      simp
    have hR : w[a - p]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hL, hR] at h; exact absurd h (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := a) (by omega)
    have hwL : w[a]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow0111]
      simp [len_pow1]
    have hwR : w[w.length - p + a]'(by rw [hlen]; omega) =
        if (a + 4 * b - p) % 4 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega)
        (show w.length - p + a = a + 4 * b - p + a by rw [hlen])).trans ?_
      dsimp only [w]
      rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow0111, len_pow1]
      rw [show a + 4 * b - p + a - a = a + 4 * b - p by omega]
    rw [hwL, hwR] at hw
    have hm4 : (a + 4 * b - p) % 4 = 0 := by
      split at hw
      · assumption
      · exact absurd hw (by decide)
    have hpm : (p - a) % 4 = 0 := by omega
    have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgL : w[p + 0]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]
      rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow0111, len_pow1]
      simp [hpm]
    have hgR : w[0]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hgL, hgR] at hg; exact absurd hg (by decide)

private theorem not_pp_0111_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1, 1] : List (Fin 2)) ^ a) ++ ([1] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, len_pow0111, len_pow1]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (4 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0111]; omega), getElem_pow0111]; rfl
    have hgL : w[p + 0]'(by rw [hlen]; omega) = if p % 4 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]
      rw [List.getElem_append_left (by rw [len_pow0111]; omega), getElem_pow0111]
    rw [hgL, hgR] at hg
    have hp4 : p % 4 = 0 := by
      split at hg
      · assumption
      · exact absurd hg (by decide)
    have hg2 := rot_ge hrot (i := 4 * a - p) (by rw [hlen]; omega)
    have hg2L : w[p + (4 * a - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (4 * a - p) = 4 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow0111 a)), getElem_pow1]
    have hg2R : w[4 * a - p]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0111]; omega), getElem_pow0111]
      have hm : (4 * a - p) % 4 = 0 := by omega
      simp [hm]
    rw [hg2L, hg2R] at hg2; exact absurd hg2 (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    have hwL : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0111]; omega), getElem_pow0111]; rfl
    have hwR : w[w.length - p + 0]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero _)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0111]; omega), getElem_pow1]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_0111_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1, 1] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, len_pow0111, len_pow0]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (4 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 4 * a - p) (by rw [hlen]; omega)
    have hgL : w[p + (4 * a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (4 * a - p) = 4 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow0111 a)), getElem_pow0]
    have hgR : w[4 * a - p]'(by rw [hlen]; omega) = if (4 * a - p) % 4 = 0 then (0 : Fin 2) else 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0111]; omega), getElem_pow0111]
    rw [hgL, hgR] at hg
    have hp4 : p % 4 = 0 := by
      split at hg
      · omega
      · exact absurd hg (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hwL : w[p - 1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0111]; omega), getElem_pow0111]
      have hm : (p - 1) % 4 ≠ 0 := by omega
      simp [hm]
    have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0111]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 1) (by omega)
    have hwL : w[1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0111]; omega), getElem_pow0111]; rfl
    have hwR : w[w.length - p + 1]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0111]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_1_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by simp [w, len_pow1, len_pow01]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a - p) = a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow01, len_pow1]
      simp
    have hR : w[a - p]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hL, hR] at h; exact absurd h (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := a) (by omega)
    have hwL : w[a]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow01]
      simp [len_pow1]
    have hwR : w[w.length - p + a]'(by rw [hlen]; omega) =
        if (a + 2 * b - p) % 2 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega)
        (show w.length - p + a = a + 2 * b - p + a by rw [hlen])).trans ?_
      dsimp only [w]
      rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow01, len_pow1]
      rw [show a + 2 * b - p + a - a = a + 2 * b - p by omega]
    rw [hwL, hwR] at hw
    have hm2 : (a + 2 * b - p) % 2 = 0 := by
      split at hw
      · assumption
      · exact absurd hw (by decide)
    have hpm : (p - a) % 2 = 0 := by omega
    have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgL : w[p + 0]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow01, len_pow1]
      simp [hpm]
    have hgR : w[0]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hgL, hgR] at hg; exact absurd hg (by decide)

private theorem not_pp_1_0001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 4 * b := by simp [w, len_pow1, len_pow0001]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (a - p) = a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow1 a)), getElem_pow0001, len_pow1]
      simp
    have hR : w[a - p]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    rw [hL, hR] at h; exact absurd h (by decide)
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgR : w[0]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    have hgL : w[p + 0]'(by rw [hlen]; omega) = if (p - a) % 4 = 3 then (1 : Fin 2) else 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow0001, len_pow1]
    rw [hgL, hgR] at hg
    have hp3 : (p - a) % 4 = 3 := by
      split at hg
      · assumption
      · exact absurd hg (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := a - 1) (by omega)
    have hwL : w[a - 1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
    have hwR : w[w.length - p + (a - 1)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega)
        (show w.length - p + (a - 1) = a + 4 * b - p + (a - 1) by rw [hlen])).trans ?_
      dsimp only [w]
      rw [List.getElem_append_right (by rw [len_pow1]; omega), getElem_pow0001, len_pow1]
      exact if_neg (by omega)
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_01_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by simp [w, len_pow01, len_pow0]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (2 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 2 * a - p) (by rw [hlen]; omega)
    have hgL : w[p + (2 * a - p)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (2 * a - p) = 2 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow01 a)), getElem_pow0]
    have hgR : w[2 * a - p]'(by rw [hlen]; omega) = if (2 * a - p) % 2 = 0 then (0 : Fin 2) else 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
    rw [hgL, hgR] at hg
    have hp2 : p % 2 = 0 := by
      split at hg
      · omega
      · exact absurd hg (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hwL : w[p - 1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
      have hm : (p - 1) % 2 ≠ 0 := by omega
      simp [hm]
    have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 0 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow01]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 1) (by omega)
    have hwL : w[1]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
    have hwR : w[w.length - p + 1]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow01]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_01_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ ([1] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by simp [w, len_pow01, len_pow1]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (2 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
    have hgL : w[p + 0]'(by rw [hlen]; omega) = if p % 2 = 0 then (0 : Fin 2) else 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero p)).trans ?_
      dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
    rw [hgL, hgR] at hg
    have hp2 : p % 2 = 0 := by
      split at hg
      · assumption
      · exact absurd hg (by decide)
    have hg2 := rot_ge hrot (i := 2 * a - p) (by rw [hlen]; omega)
    have hg2L : w[p + (2 * a - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (2 * a - p) = 2 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow01 a)), getElem_pow1]
    have hg2R : w[2 * a - p]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
      have hm : (2 * a - p) % 2 = 0 := by omega
      simp [hm]
    rw [hg2L, hg2R] at hg2; exact absurd hg2 (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    have hwL : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
    have hwR : w[w.length - p + 0]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero _)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow01]; omega), getElem_pow1]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_0001_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, len_pow0001, len_pow0]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (4 * a) with hlt | hge
  · rcases Nat.lt_or_ge p (4 * a - 1) with hlt1 | hge1
    · have hg := rot_ge hrot (i := 4 * a - 1 - p) (by rw [hlen]; omega)
      have hgL : w[p + (4 * a - 1 - p)]'(by rw [hlen]; omega) = 1 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (4 * a - 1 - p) = 4 * a - 1 by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]
        have hm : (4 * a - 1) % 4 = 3 := by omega
        simp [hm]
      have hgR : w[4 * a - 1 - p]'(by rw [hlen]; omega) =
          if (4 * a - 1 - p) % 4 = 3 then (1 : Fin 2) else 0 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]
      rw [hgL, hgR] at hg
      have hp4 : p % 4 = 0 := by
        split at hg
        · omega
        · exact absurd hg (by decide)
      have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
      have hwL : w[p - 1]'(by rw [hlen]; omega) = 1 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]
        have hm : (p - 1) % 4 = 3 := by omega
        simp [hm]
      have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 0 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0001]; omega), getElem_pow0]
      rw [hwL, hwR] at hw; exact absurd hw (by decide)
    · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
      have hgL : w[p + 0]'(by rw [hlen]; omega) = 1 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + 0 = 4 * a - 1 by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]
        have hm : (4 * a - 1) % 4 = 3 := by omega
        simp [hm]
      have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]; rfl
      rw [hgL, hgR] at hg; exact absurd hg (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 3) (by omega)
    have hwL : w[3]'(by rw [hlen]; omega) = 1 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]; rfl
    have hwR : w[w.length - p + 3]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0001]; omega), getElem_pow0]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_0001_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ ([1] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, len_pow0001, len_pow1]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p (4 * a) with hlt | hge
  · have hg := rot_ge hrot (i := 4 * a - p) (by rw [hlen]; omega)
    have hgL : w[p + (4 * a - p)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (4 * a - p) = 4 * a by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow0001 a)), getElem_pow1]
    have hgR : w[4 * a - p]'(by rw [hlen]; omega) =
        if (4 * a - p) % 4 = 3 then (1 : Fin 2) else 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]
    rw [hgL, hgR] at hg
    have hp1 : p % 4 = 1 := by
      split at hg
      · omega
      · exact absurd hg (by decide)
    have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hwL : w[p - 1]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]
      have hm : (p - 1) % 4 ≠ 3 := by omega
      simp [hm]
    have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show w.length - p + (p - 1) = w.length - 1 by rw [hlen]; omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0001]; omega), getElem_pow1]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)
  · have hw := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    have hwL : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]; rfl
    have hwR : w[w.length - p + 0]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (Nat.add_zero _)).trans ?_
      dsimp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0001]; omega), getElem_pow1]
    rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_01_0001 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([0, 0, 0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + 4 * b := by simp [w, len_pow01, len_pow0001]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p 2 with h1 | hp2
  · have hg := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    have hgL : w[p + 0]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + 0 = 1 by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
    have hgR : w[0]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
    rw [hgL, hgR] at hg; exact absurd hg (by decide)
  · rcases Nat.lt_or_ge p (2 * a) with hlt | hge
    · have hg0 := rot_ge hrot (i := 2 * a - p) (by rw [hlen]; omega)
      have hg1 := rot_ge hrot (i := 2 * a - p + 1) (by rw [hlen]; omega)
      have hL0 : w[p + (2 * a - p)]'(by rw [hlen]; omega) = 0 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (2 * a - p) = 2 * a by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (Nat.le_of_eq (len_pow01 a)), getElem_pow0001, len_pow01]; simp
      have hL1 : w[p + (2 * a - p + 1)]'(by rw [hlen]; omega) = 0 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (2 * a - p + 1) = 2 * a + 1 by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow0001, len_pow01]; simp
      have hR0 : w[2 * a - p]'(by rw [hlen]; omega) = if (2 * a - p) % 2 = 0 then (0 : Fin 2) else 1 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
      have hR1 : w[2 * a - p + 1]'(by rw [hlen]; omega) = if (2 * a - p + 1) % 2 = 0 then (0 : Fin 2) else 1 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
      rw [hL0, hR0] at hg0; rw [hL1, hR1] at hg1
      rcases Nat.mod_two_eq_zero_or_one (2 * a - p) with he | ho
      · have hm : (2 * a - p + 1) % 2 = 1 := by omega
        simp [hm] at hg1
      · simp [ho] at hg0
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        have hg := rot_ge hrot (i := 1) (by rw [hlen]; omega)
        have hL : w[2 * a + 1]'(by rw [hlen]; omega) = 0 := by
          simp only [w]; rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow0001, len_pow01]; simp
        have hR : w[1]'(by rw [hlen]; omega) = 1 := by
          simp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
        rw [hL, hR] at hg; exact absurd hg (by decide)
      · have hg1 := rot_ge hrot (i := 1) (by rw [hlen]; omega)
        have hR1 : w[1]'(by rw [hlen]; omega) = 1 := by
          dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]; rfl
        have hL1 : w[p + 1]'(by rw [hlen]; omega) = if (p + 1 - 2 * a) % 4 = 3 then (1 : Fin 2) else 0 := by
          dsimp only [w]
          rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow0001, len_pow01]
        rw [hL1, hR1] at hg1
        have hm1 : (p + 1 - 2 * a) % 4 = 3 := by
          split at hg1
          · assumption
          · exact absurd hg1 (by decide)
        have hw := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
        have hwL : w[p - 1]'(by rw [hlen]; omega) = 0 := by
          dsimp only [w]
          rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow0001, len_pow01]
          have hm : (p - 1 - 2 * a) % 4 ≠ 3 := by omega
          simp [hm]
        have hwR : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 1 := by
          refine (getElem_idx_eq _ (by rw [hlen]; omega)
            (show w.length - p + (p - 1) = 2 * a + 4 * b - 1 by rw [hlen]; omega)).trans ?_
          dsimp only [w]
          rw [List.getElem_append_right (by rw [len_pow01]; omega), getElem_pow0001, len_pow01]
          exact if_pos (by omega)
        rw [hwL, hwR] at hw; exact absurd hw (by decide)

private theorem not_pp_0001_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0, 0, 0, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + 2 * b := by simp [w, len_pow0001, len_pow01]
  rw [hlen] at h2p
  rcases Nat.lt_or_ge p 2 with h1 | hp2
  · have hg := rot_ge hrot (i := 2) (by rw [hlen]; omega)
    have hL : w[p + 2]'(by rw [hlen]; omega) = 1 := by
      refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + 2 = 3 by omega)).trans ?_
      dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]; rfl
    have hR : w[2]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]; rfl
    rw [hL, hR] at hg; exact absurd hg (by decide)
  · by_cases hpb : p ≤ 2 * b
    · have hw0 := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
      have hw1 := rot_wrap (by rw [hlen]; omega) hrot (i := 1) (by omega)
      have hL0 : w[0]'(by rw [hlen]; omega) = 0 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]; rfl
      have hL1 : w[1]'(by rw [hlen]; omega) = 0 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]; rfl
      have hR0 : w[w.length - p + 0]'(by rw [hlen]; omega) =
          if (4 * a + 2 * b - p - 4 * a) % 2 = 0 then (0 : Fin 2) else 1 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega)
          (show w.length - p + 0 = 4 * a + 2 * b - p by rw [hlen]; omega)).trans ?_
        dsimp only [w]
        rw [List.getElem_append_right (by rw [len_pow0001]; omega), getElem_pow01, len_pow0001]
      have hR1 : w[w.length - p + 1]'(by rw [hlen]; omega) =
          if (4 * a + 2 * b - p + 1 - 4 * a) % 2 = 0 then (0 : Fin 2) else 1 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega)
          (show w.length - p + 1 = 4 * a + 2 * b - p + 1 by rw [hlen])).trans ?_
        dsimp only [w]
        rw [List.getElem_append_right (by rw [len_pow0001]; omega), getElem_pow01, len_pow0001]
      rw [hL0, hR0] at hw0; rw [hL1, hR1] at hw1
      rcases Nat.mod_two_eq_zero_or_one (4 * a + 2 * b - p - 4 * a) with he | ho
      · rw [if_neg (by omega)] at hw1; exact absurd hw1 (by decide)
      · rw [if_neg (by omega)] at hw0; exact absurd hw0 (by decide)
    · have hplt : p < 4 * a := by omega
      have hg1 := rot_ge hrot (i := 4 * a - p + 1) (by rw [hlen]; omega)
      have hL1 : w[p + (4 * a - p + 1)]'(by rw [hlen]; omega) = 1 := by
        refine (getElem_idx_eq _ (by rw [hlen]; omega) (show p + (4 * a - p + 1) = 4 * a + 1 by omega)).trans ?_
        dsimp only [w]; rw [List.getElem_append_right (by rw [len_pow0001]; omega), getElem_pow01, len_pow0001]; simp
      have hR1 : w[4 * a - p + 1]'(by rw [hlen]; omega) =
          if (4 * a - p + 1) % 4 = 3 then (1 : Fin 2) else 0 := by
        dsimp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]
      rw [hL1, hR1] at hg1
      have hm : (4 * a - p + 1) % 4 = 3 := by
        split at hg1
        · assumption
        · exact absurd hg1 (by decide)
      have hpmod : p % 4 = 2 := by omega
      have hg2 := rot_ge hrot (i := 1) (by rw [hlen]; omega)
      have hg2L : w[p + 1]'(by rw [hlen]; omega) = 1 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]
        have hm2 : (p + 1) % 4 = 3 := by omega
        simp [hm2]
      have hg2R : w[1]'(by rw [hlen]; omega) = 0 := by
        simp only [w]; rw [List.getElem_append_left (by rw [len_pow0001]; omega), getElem_pow0001]; rfl
      rw [hg2L, hg2R] at hg2; exact absurd hg2 (by decide)

private theorem noAdjNonPrim_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → NoAdjNonPrimRawNonComm specL L
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
    refine ⟨?_, noAdjNonPrim_L (validL_tail hv)⟩
    intro ⟨_, hpp⟩
    have h1 : specL.stride t₁ * d₁ + specL.offset t₁ = d₁ + 1 := by simp [specL]
    have h2 : specL.stride t₂ * d₂ + specL.offset t₂ = d₂ + 1 := by simp [specL]
    rw [h1, h2] at hpp
    cases t₁ <;> cases t₂
    · exact validL_ne_head hv rfl
    · exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · simp [validL] at hv
    · exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact validL_ne_head hv rfl
    · exact not_pp_1_0111 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact not_pp_0111_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact not_pp_0111_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact validL_ne_head hv rfl

private theorem noAdjNonPrim_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → NoAdjNonPrimRawNonComm specR R
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
    refine ⟨?_, noAdjNonPrim_R (validR_tail hv)⟩
    intro ⟨_, hpp⟩
    have h1 : specR.stride t₁ * d₁ + specR.offset t₁ = d₁ + 1 := by simp [specR]
    have h2 : specR.stride t₂ * d₂ + specR.offset t₂ = d₂ + 1 := by simp [specR]
    rw [h1, h2] at hpp
    cases t₁ <;> cases t₂
    · exact validR_ne_head hv rfl
    · exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · rcases validR_z_next hv with ⟨_, _, _, _, hbad⟩; cases hbad
    · rcases validR_z_next hv with ⟨_, _, _, _, hbad⟩; cases hbad
    · exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact validR_ne_head hv rfl
    · exact not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact not_pp_1_0001 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact not_pp_01_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact validR_ne_head hv rfl
    · exact not_pp_01_0001 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact not_pp_0001_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact not_pp_0001_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact not_pp_0001_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
    · exact validR_ne_head hv rfl

-- `GuardedCoalescedWord` for `tL = .w` (`[0,1,1,1]^2` contains `[1,0,1,1,1]`)
-- and `tR = .w4` (`[0,0,0,1]^2` contains `[1,0,0,0,1]`)
private def rawNonTw {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (t_w : Tok) : List (Tok × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest =>
      if spec.word t ≠ spec.word t_w then
        ((spec.word t) ^ (spec.stride t * d + spec.offset t)) ++ rawNonTw spec t_w rest
      else []

private theorem takeNonTwPrefix_eq_take {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (t_w : Tok) : ∀ (xs : List (Tok × ℕ)) (fuel : ℕ),
      takeNonTwPrefix spec t_w xs fuel = (rawNonTw spec t_w xs).take fuel
  | _, 0 => by simp only [takeNonTwPrefix, List.take_zero]
  | [], _ + 1 => rfl
  | (t, d) :: rest, f + 1 => by
    change (if spec.word t ≠ spec.word t_w then
        let chunk := ((spec.word t) ^ (spec.stride t * d + spec.offset t)).take (f + 1)
        chunk ++ takeNonTwPrefix spec t_w rest (f + 1 - chunk.length)
      else []) =
      (if spec.word t ≠ spec.word t_w then
        ((spec.word t) ^ (spec.stride t * d + spec.offset t)) ++ rawNonTw spec t_w rest
      else []).take (f + 1)
    by_cases heq : spec.word t = spec.word t_w
    · have hnot : ¬ (spec.word t ≠ spec.word t_w) := fun h => h heq
      rw [if_neg hnot, if_neg hnot, List.take_nil]
    · have hne : spec.word t ≠ spec.word t_w := heq
      rw [if_pos hne, if_pos hne]
      dsimp only
      rw [List.take_append, takeNonTwPrefix_eq_take spec t_w rest]
      by_cases hle : f + 1 ≤ (spec.word t ^ (spec.stride t * d + spec.offset t)).length
      · have hlen : ((spec.word t ^ (spec.stride t * d + spec.offset t)).take (f + 1)).length = f + 1 := by
          rw [List.length_take, Nat.min_eq_left hle]
        have hsub : (f + 1) - (spec.word t ^ (spec.stride t * d + spec.offset t)).length = 0 := by omega
        rw [hlen, Nat.sub_self, hsub]
      · have hlen : ((spec.word t ^ (spec.stride t * d + spec.offset t)).take (f + 1)).length =
            (spec.word t ^ (spec.stride t * d + spec.offset t)).length := by
          rw [List.length_take, Nat.min_eq_right (by omega)]
        rw [hlen]

private theorem noFactor_of_take {u w : List (Fin 2)} {fuel : ℕ}
    (h : ¬ (u <:+: w)) : ¬ (u <:+: w.take fuel) := by
  intro hinf
  rcases hinf with ⟨p, q, hpq⟩
  exact h ⟨p, q ++ w.drop fuel, by
    rw [← List.append_assoc, hpq, List.take_append_drop]⟩

private theorem no10111_rawNonTwL : ∀ {L : List (TokL × ℕ)},
    validL L = true → ∀ (i : ℕ) (hi : i + 4 < (rawNonTw specL .w L).length),
      ¬ ((rawNonTw specL .w L)[i]'(by omega) = 1 ∧
         (rawNonTw specL .w L)[i + 1]'(by omega) = 0 ∧
         (rawNonTw specL .w L)[i + 2]'(by omega) = 1 ∧
         (rawNonTw specL .w L)[i + 3]'(by omega) = 1 ∧
         (rawNonTw specL .w L)[i + 4]'(by omega) = 1)
  | [], _, _, hi, _ => by simp [rawNonTw] at hi
  | (.w, _) :: _, _, _, hi, _ => by simp [rawNonTw] at hi
  | (.z, d) :: rest, hv, i, hi, ⟨h0, h1, h2, h3, h4⟩ => by
    have heq : rawNonTw specL .w ((.z, d) :: rest) =
        (([0] : List (Fin 2)) ^ (d + 1)) ++ rawNonTw specL .w rest := by
      simp [rawNonTw, specL]
    rcases Nat.lt_or_ge i (d + 1) with hlt | hge
    · have hbit : (rawNonTw specL .w ((.z, d) :: rest))[i]'(by omega) = 0 := by
        simp only [heq]
        rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
      rw [hbit] at h0; exact absurd h0 (by decide)
    · have hi' : (i - (d + 1)) + 4 < (rawNonTw specL .w rest).length := by
        simp only [heq, List.length_append, len_pow0] at hi; omega
      have hidx : ∀ k (hk : i + k < (rawNonTw specL .w ((.z, d) :: rest)).length),
          (rawNonTw specL .w ((.z, d) :: rest))[i + k]'hk =
            (rawNonTw specL .w rest)[i - (d + 1) + k]'(by simp only [heq, List.length_append, len_pow0] at hk; omega) := by
        intro k hk
        have hq : (rawNonTw specL .w ((.z, d) :: rest))[i + k]? =
            (rawNonTw specL .w rest)[i - (d + 1) + k]? := by
          rw [heq, List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0,
            show i + k - (d + 1) = i - (d + 1) + k by omega]
        rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow0] at hk; omega)] at hq
        exact Option.some.inj hq
      exact no10111_rawNonTwL (validL_tail hv) (i - (d + 1)) hi'
        ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1,
         (hidx 2 (by omega)).symm.trans h2, (hidx 3 (by omega)).symm.trans h3,
         (hidx 4 (by omega)).symm.trans h4⟩
  | (.o, d) :: rest, hv, i, hi, ⟨h0, h1, h2, h3, h4⟩ => by
    have heq : rawNonTw specL .w ((.o, d) :: rest) =
        (([1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTw specL .w rest := by
      simp [rawNonTw, specL]
    rcases Nat.lt_or_ge i d with hlt | hge
    · have hbit : (rawNonTw specL .w ((.o, d) :: rest))[i + 1]'(by omega) = 1 := by
        simp only [heq]
        rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
      rw [hbit] at h1; exact absurd h1 (by decide)
    · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · cases rest with
        | nil =>
          have hnil : rawNonTw specL .w [] = [] := rfl
          simp only [heq, hnil, List.append_nil, len_pow1] at hi; omega
        | cons f₂ rest₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | o => exact validL_ne_head hv rfl
          | w =>
            have hw : rawNonTw specL .w ((.w, d₂) :: rest₂) = [] := by simp [rawNonTw, specL]
            simp only [heq, hw, List.length_append, List.length_nil, len_pow1] at hi; omega
          | z =>
            have hv2 := validL_tail hv
            cases d₂ with
            | succ d₂' =>
              have hbit : (rawNonTw specL .w ((.o, d) :: (.z, d₂' + 1) :: rest₂))[d + 2]'(by omega) = 0 := by
                have heq2 : rawNonTw specL .w ((.z, d₂' + 1) :: rest₂) =
                    (([0] : List (Fin 2)) ^ (d₂' + 2)) ++ rawNonTw specL .w rest₂ := by
                  simp [rawNonTw, specL]
                have hq : (rawNonTw specL .w ((.o, d) :: (.z, d₂' + 1) :: rest₂))[d + 2]? = some (0 : Fin 2) := by
                  rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
                    show d + 2 - (d + 1) = 1 by omega, heq2,
                    List.getElem?_append_left (by rw [len_pow0]; omega),
                    List.getElem?_eq_getElem (by rw [len_pow0]; omega), getElem_pow0]
                rw [List.getElem?_eq_getElem (by omega)] at hq
                exact Option.some.inj hq
              rw [hbit] at h2; exact absurd h2 (by decide)
            | zero =>
              rcases validL_z_next hv2 with ⟨d₃, rest₃, rfl, hlt3⟩
              have hd₃ := hlt3 rfl
              have htail_len : rawNonTw specL .w ((.z, 0) :: (.o, d₃) :: rest₃) =
                  [0] ++ ((([1] : List (Fin 2)) ^ (d₃ + 1)) ++ rawNonTw specL .w rest₃) := by
                have hz : rawNonTw specL .w ((.z, 0) :: (.o, d₃) :: rest₃) =
                    [0] ++ rawNonTw specL .w ((.o, d₃) :: rest₃) := by
                  simp [rawNonTw, specL, pow_succ_list, pow_zero_list]
                have ho : rawNonTw specL .w ((.o, d₃) :: rest₃) =
                    (([1] : List (Fin 2)) ^ (d₃ + 1)) ++ rawNonTw specL .w rest₃ := by
                  simp [rawNonTw, specL]
                rw [hz, ho]
              match d₃ with
              | 0 =>
                cases rest₃ with
                | nil =>
                  have hnil : rawNonTw specL .w [] = [] := rfl
                  simp only [heq, htail_len, hnil, List.length_append, len_pow1,
                    List.length_cons, List.length_nil] at hi; omega
                | cons f₄ rest₄ =>
                  rcases f₄ with ⟨t₄, d₄⟩
                  cases t₄ with
                  | o => exact validL_ne_head (validL_tail hv2) rfl
                  | w =>
                    have hw0 : rawNonTw specL .w ((.w, d₄) :: rest₄) = [] := by simp [rawNonTw, specL]
                    simp only [heq, htail_len, hw0, List.length_append, len_pow1,
                      List.length_cons, List.length_nil] at hi; omega
                  | z =>
                    have hz4 : rawNonTw specL .w ((.z, d₄) :: rest₄) =
                        0 :: ((([0] : List (Fin 2)) ^ d₄) ++ rawNonTw specL .w rest₄) := by
                      simp [rawNonTw, specL, pow_succ_list]
                    have hq : (rawNonTw specL .w ((.o, d) :: (.z, 0) :: (.o, 0) :: (.z, d₄) :: rest₄))[d + 3]? = some (0 : Fin 2) := by
                      rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
                        show d + 3 - (d + 1) = 2 by omega, htail_len, hz4, pow_succ_list, pow_zero_list]
                      rfl
                    rw [List.getElem?_eq_getElem (by omega)] at hq
                    have hbit := Option.some.inj hq
                    rw [hbit] at h3; exact absurd h3 (by decide)
              | 1 =>
                cases rest₃ with
                | nil =>
                  have hnil : rawNonTw specL .w [] = [] := rfl
                  simp only [heq, htail_len, hnil, List.length_append, len_pow1,
                    List.length_cons, List.length_nil] at hi; omega
                | cons f₄ rest₄ =>
                  rcases f₄ with ⟨t₄, d₄⟩
                  cases t₄ with
                  | o => exact validL_ne_head (validL_tail hv2) rfl
                  | w =>
                    have hw0 : rawNonTw specL .w ((.w, d₄) :: rest₄) = [] := by simp [rawNonTw, specL]
                    simp only [heq, htail_len, hw0, List.length_append, len_pow1,
                      List.length_cons, List.length_nil] at hi; omega
                  | z =>
                    have hz4 : rawNonTw specL .w ((.z, d₄) :: rest₄) =
                        0 :: ((([0] : List (Fin 2)) ^ d₄) ++ rawNonTw specL .w rest₄) := by
                      simp [rawNonTw, specL, pow_succ_list]
                    have hq : (rawNonTw specL .w ((.o, d) :: (.z, 0) :: (.o, 1) :: (.z, d₄) :: rest₄))[d + 4]? = some (0 : Fin 2) := by
                      rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
                        show d + 4 - (d + 1) = 3 by omega, htail_len, hz4, pow_succ_list, pow_succ_list, pow_zero_list]
                      rfl
                    rw [List.getElem?_eq_getElem (by omega)] at hq
                    have hbit := Option.some.inj hq
                    rw [hbit] at h4; exact absurd h4 (by decide)
              | _ + 2 => omega
      · have hi' : (i - (d + 1)) + 4 < (rawNonTw specL .w rest).length := by
          simp only [heq, List.length_append, len_pow1] at hi; omega
        have hidx : ∀ k (hk : i + k < (rawNonTw specL .w ((.o, d) :: rest)).length),
            (rawNonTw specL .w ((.o, d) :: rest))[i + k]'hk =
              (rawNonTw specL .w rest)[i - (d + 1) + k]'(by simp only [heq, List.length_append, len_pow1] at hk; omega) := by
          intro k hk
          have hq : (rawNonTw specL .w ((.o, d) :: rest))[i + k]? =
              (rawNonTw specL .w rest)[i - (d + 1) + k]? := by
            rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
              show i + k - (d + 1) = i - (d + 1) + k by omega]
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow1] at hk; omega)] at hq
          exact Option.some.inj hq
        exact no10111_rawNonTwL (validL_tail hv) (i - (d + 1)) hi'
          ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1,
           (hidx 2 (by omega)).symm.trans h2, (hidx 3 (by omega)).symm.trans h3,
           (hidx 4 (by omega)).symm.trans h4⟩

private theorem coalesced_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → GuardedCoalescedWord specL .w L
  | [], _ => trivial
  | f :: rest, hv => by
    refine ⟨?_, coalesced_L (validL_tail hv)⟩
    rw [takeNonTwPrefix_eq_take]
    refine noFactor_of_take ?_
    intro ⟨p, q, hpq⟩
    have hinf : (rawNonTw specL .w (f :: rest)) =
        (p ++ [0, 1, 1]) ++ ([1, 0, 1, 1, 1] : List (Fin 2)) ++ q := by
      have hw2 : (specL.word .w) ^ 2 = ([0, 1, 1] ++ [1, 0, 1, 1, 1] : List (Fin 2)) := rfl
      rw [← hpq, hw2]; simp only [List.append_assoc]
    set i := (p ++ [0, 1, 1]).length
    have hi : i + 4 < (rawNonTw specL .w (f :: rest)).length := by
      rw [hinf]; simp [i]; omega
    have hget : ∀ k (hk : k < 5),
        (rawNonTw specL .w (f :: rest))[i + k]'(by omega) =
          ([1, 0, 1, 1, 1] : List (Fin 2))[k]'hk := by
      intro k hk
      have hq : (rawNonTw specL .w (f :: rest))[i + k]? =
          some (([1, 0, 1, 1, 1] : List (Fin 2))[k]'hk) := by
        rw [hinf, List.append_assoc, List.getElem?_append_right (show i ≤ i + k by omega),
          show i + k - i = k by omega, List.getElem?_append_left (by simp; omega),
          List.getElem?_eq_getElem hk]
      rw [List.getElem?_eq_getElem (by omega)] at hq
      exact Option.some.inj hq
    exact no10111_rawNonTwL hv i hi
      ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide),
       hget 3 (by decide), hget 4 (by decide)⟩

private theorem no10001_rawNonTwR : ∀ {R : List (TokR × ℕ)},
    validR R = true → ∀ (i : ℕ) (hi : i + 4 < (rawNonTw specR .w4 R).length),
      ¬ ((rawNonTw specR .w4 R)[i]'(by omega) = 1 ∧
         (rawNonTw specR .w4 R)[i + 1]'(by omega) = 0 ∧
         (rawNonTw specR .w4 R)[i + 2]'(by omega) = 0 ∧
         (rawNonTw specR .w4 R)[i + 3]'(by omega) = 0 ∧
         (rawNonTw specR .w4 R)[i + 4]'(by omega) = 1)
  | [], _, _, hi, _ => by simp [rawNonTw] at hi
  | (.w4, _) :: _, _, _, hi, _ => by simp [rawNonTw] at hi
  | (.z, d) :: rest, hv, i, hi, ⟨h0, h1, h2, h3, h4⟩ => by
    have heq : rawNonTw specR .w4 ((.z, d) :: rest) =
        (([0] : List (Fin 2)) ^ (d + 1)) ++ rawNonTw specR .w4 rest := by
      simp [rawNonTw, specR]
    rcases Nat.lt_or_ge i (d + 1) with hlt | hge
    · have hbit : (rawNonTw specR .w4 ((.z, d) :: rest))[i]'(by omega) = 0 := by
        simp only [heq]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
      rw [hbit] at h0; exact absurd h0 (by decide)
    · have hi' : (i - (d + 1)) + 4 < (rawNonTw specR .w4 rest).length := by
        simp only [heq, List.length_append, len_pow0] at hi; omega
      have hidx : ∀ k (hk : i + k < (rawNonTw specR .w4 ((.z, d) :: rest)).length),
          (rawNonTw specR .w4 ((.z, d) :: rest))[i + k]'hk =
            (rawNonTw specR .w4 rest)[i - (d + 1) + k]'(by simp only [heq, List.length_append, len_pow0] at hk; omega) := by
        intro k hk
        have hq : (rawNonTw specR .w4 ((.z, d) :: rest))[i + k]? =
            (rawNonTw specR .w4 rest)[i - (d + 1) + k]? := by
          rw [heq, List.getElem?_append_right (by rw [len_pow0]; omega), len_pow0,
            show i + k - (d + 1) = i - (d + 1) + k by omega]
        rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow0] at hk; omega)] at hq
        exact Option.some.inj hq
      exact no10001_rawNonTwR (validR_tail hv) (i - (d + 1)) hi'
        ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1,
         (hidx 2 (by omega)).symm.trans h2, (hidx 3 (by omega)).symm.trans h3,
         (hidx 4 (by omega)).symm.trans h4⟩
  | (.o, d) :: rest, hv, i, hi, ⟨h0, h1, h2, h3, h4⟩ => by
    have heq : rawNonTw specR .w4 ((.o, d) :: rest) =
        (([1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTw specR .w4 rest := by
      simp [rawNonTw, specR]
    rcases Nat.lt_or_ge i d with hlt | hge
    · have hbit : (rawNonTw specR .w4 ((.o, d) :: rest))[i + 1]'(by omega) = 1 := by
        simp only [heq]; rw [List.getElem_append_left (by rw [len_pow1]; omega), getElem_pow1]
      rw [hbit] at h1; exact absurd h1 (by decide)
    · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · cases rest with
        | nil =>
          have hnil : rawNonTw specR .w4 [] = [] := rfl
          simp only [heq, hnil, List.append_nil, len_pow1] at hi; omega
        | cons f₂ rest₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | o => exact validR_ne_head hv rfl
          | w4 =>
            have hw4 : rawNonTw specR .w4 ((.w4, d₂) :: rest₂) = [] := by simp [rawNonTw, specR]
            simp only [heq, hw4, List.length_append, List.length_nil, len_pow1] at hi; omega
          | w2 =>
            have hbit : (rawNonTw specR .w4 ((.o, d) :: (.w2, d₂) :: rest₂))[d + 2]'(by omega) = 1 := by
              have heq2 : rawNonTw specR .w4 ((.w2, d₂) :: rest₂) =
                  (([0, 1] : List (Fin 2)) ^ (d₂ + 1)) ++ rawNonTw specR .w4 rest₂ := by
                simp [rawNonTw, specR]
              have hq : (rawNonTw specR .w4 ((.o, d) :: (.w2, d₂) :: rest₂))[d + 2]? = some (1 : Fin 2) := by
                rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
                  show d + 2 - (d + 1) = 1 by omega, heq2,
                  List.getElem?_append_left (by rw [len_pow01]; omega),
                  List.getElem?_eq_getElem (by rw [len_pow01]; omega), getElem_pow01]; rfl
              rw [List.getElem?_eq_getElem (by omega)] at hq
              exact Option.some.inj hq
            rw [hbit] at h2; exact absurd h2 (by decide)
          | z =>
            rcases validR_z_next (validR_tail hv) with ⟨hd0, hd2, d₃, rest₃, rfl⟩
            match d₂ with
            | 0 => exact (hd0 rfl).elim
            | 2 => exact (hd2 rfl).elim
            | 1 =>
              have hbit : (rawNonTw specR .w4 ((.o, d) :: (.z, 1) :: (.o, d₃) :: rest₃))[d + 3]'(by omega) = 1 := by
                have heq2 : rawNonTw specR .w4 ((.z, 1) :: (.o, d₃) :: rest₃) =
                    [0, 0, 1] ++ (([1] : List (Fin 2)) ^ d₃ ++ rawNonTw specR .w4 rest₃) := by
                  have hz : rawNonTw specR .w4 ((.z, 1) :: (.o, d₃) :: rest₃) =
                      [0, 0] ++ rawNonTw specR .w4 ((.o, d₃) :: rest₃) := by
                    simp [rawNonTw, specR, pow_succ_list, pow_zero_list]
                  have ho : rawNonTw specR .w4 ((.o, d₃) :: rest₃) =
                      [1] ++ (([1] : List (Fin 2)) ^ d₃ ++ rawNonTw specR .w4 rest₃) := by
                    simp [rawNonTw, specR, pow_succ_list]
                  rw [hz, ho]; rfl
                have hq : (rawNonTw specR .w4 ((.o, d) :: (.z, 1) :: (.o, d₃) :: rest₃))[d + 3]? = some (1 : Fin 2) := by
                  rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
                    show d + 3 - (d + 1) = 2 by omega, heq2]; rfl
                rw [List.getElem?_eq_getElem (by omega)] at hq
                exact Option.some.inj hq
              rw [hbit] at h3; exact absurd h3 (by decide)
            | d₂' + 3 =>
              have hbit : (rawNonTw specR .w4 ((.o, d) :: (.z, d₂' + 3) :: (.o, d₃) :: rest₃))[d + 4]'(by omega) = 0 := by
                have heq2 : rawNonTw specR .w4 ((.z, d₂' + 3) :: (.o, d₃) :: rest₃) =
                    (([0] : List (Fin 2)) ^ (d₂' + 4)) ++ rawNonTw specR .w4 ((.o, d₃) :: rest₃) := by
                  simp [rawNonTw, specR]
                have hq : (rawNonTw specR .w4 ((.o, d) :: (.z, d₂' + 3) :: (.o, d₃) :: rest₃))[d + 4]? = some (0 : Fin 2) := by
                  rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
                    show d + 4 - (d + 1) = 3 by omega, heq2,
                    List.getElem?_append_left (by rw [len_pow0]; omega),
                    List.getElem?_eq_getElem (by rw [len_pow0]; omega), getElem_pow0]
                rw [List.getElem?_eq_getElem (by omega)] at hq
                exact Option.some.inj hq
              rw [hbit] at h4; exact absurd h4 (by decide)
      · have hi' : (i - (d + 1)) + 4 < (rawNonTw specR .w4 rest).length := by
          simp only [heq, List.length_append, len_pow1] at hi; omega
        have hidx : ∀ k (hk : i + k < (rawNonTw specR .w4 ((.o, d) :: rest)).length),
            (rawNonTw specR .w4 ((.o, d) :: rest))[i + k]'hk =
              (rawNonTw specR .w4 rest)[i - (d + 1) + k]'(by simp only [heq, List.length_append, len_pow1] at hk; omega) := by
          intro k hk
          have hq : (rawNonTw specR .w4 ((.o, d) :: rest))[i + k]? =
              (rawNonTw specR .w4 rest)[i - (d + 1) + k]? := by
            rw [heq, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
              show i + k - (d + 1) = i - (d + 1) + k by omega]
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow1] at hk; omega)] at hq
          exact Option.some.inj hq
        exact no10001_rawNonTwR (validR_tail hv) (i - (d + 1)) hi'
          ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1,
           (hidx 2 (by omega)).symm.trans h2, (hidx 3 (by omega)).symm.trans h3,
           (hidx 4 (by omega)).symm.trans h4⟩
  | (.w2, d) :: rest, hv, i, hi, ⟨h0, h1, h2, h3, h4⟩ => by
    have heq : rawNonTw specR .w4 ((.w2, d) :: rest) =
        (([0, 1] : List (Fin 2)) ^ (d + 1)) ++ rawNonTw specR .w4 rest := by
      simp [rawNonTw, specR]
    rcases Nat.lt_or_ge i (2 * d + 1) with hlt | hge
    · rcases Nat.mod_two_eq_zero_or_one i with he | ho
      · have hbit : (rawNonTw specR .w4 ((.w2, d) :: rest))[i]'(by omega) = 0 := by
          simp only [heq]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
          simp [he]
        rw [hbit] at h0; exact absurd h0 (by decide)
      · have hbit : (rawNonTw specR .w4 ((.w2, d) :: rest))[i + 2]'(by omega) = 1 := by
          simp only [heq]; rw [List.getElem_append_left (by rw [len_pow01]; omega), getElem_pow01]
          have hm : (i + 2) % 2 = 1 := by omega
          simp [hm]
        rw [hbit] at h2; exact absurd h2 (by decide)
    · rcases Nat.eq_or_lt_of_le hge with hpeq | hgt
      · cases rest with
        | nil =>
          have hnil : rawNonTw specR .w4 [] = [] := rfl
          simp only [heq, hnil, List.append_nil, len_pow01] at hi; omega
        | cons f₂ rest₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | w2 => exact validR_ne_head hv rfl
          | w4 =>
            have hw4 : rawNonTw specR .w4 ((.w4, d₂) :: rest₂) = [] := by simp [rawNonTw, specR]
            simp only [heq, hw4, List.length_append, List.length_nil, len_pow01] at hi; omega
          | o =>
            have hbit : (rawNonTw specR .w4 ((.w2, d) :: (.o, d₂) :: rest₂))[i + 1]'(by omega) = 1 := by
              have heq2 : rawNonTw specR .w4 ((.o, d₂) :: rest₂) =
                  (([1] : List (Fin 2)) ^ (d₂ + 1)) ++ rawNonTw specR .w4 rest₂ := by
                simp [rawNonTw, specR]
              have hq : (rawNonTw specR .w4 ((.w2, d) :: (.o, d₂) :: rest₂))[i + 1]? = some (1 : Fin 2) := by
                rw [heq, List.getElem?_append_right (by rw [len_pow01]; omega), len_pow01,
                  show i + 1 - 2 * (d + 1) = 0 by omega, heq2,
                  List.getElem?_append_left (by rw [len_pow1]; omega),
                  List.getElem?_eq_getElem (by rw [len_pow1]; omega), getElem_pow1]
              rw [List.getElem?_eq_getElem (by omega)] at hq
              exact Option.some.inj hq
            rw [hbit] at h1; exact absurd h1 (by decide)
          | z =>
            rcases validR_z_next (validR_tail hv) with ⟨hd0, hd2, d₃, rest₃, rfl⟩
            match d₂ with
            | 0 => exact (hd0 rfl).elim
            | 2 => exact (hd2 rfl).elim
            | 1 =>
              have hbit : (rawNonTw specR .w4 ((.w2, d) :: (.z, 1) :: (.o, d₃) :: rest₃))[i + 3]'(by omega) = 1 := by
                have heq2 : rawNonTw specR .w4 ((.z, 1) :: (.o, d₃) :: rest₃) =
                    [0, 0, 1] ++ (([1] : List (Fin 2)) ^ d₃ ++ rawNonTw specR .w4 rest₃) := by
                  have hz : rawNonTw specR .w4 ((.z, 1) :: (.o, d₃) :: rest₃) =
                      [0, 0] ++ rawNonTw specR .w4 ((.o, d₃) :: rest₃) := by
                    simp [rawNonTw, specR, pow_succ_list, pow_zero_list]
                  have ho : rawNonTw specR .w4 ((.o, d₃) :: rest₃) =
                      [1] ++ (([1] : List (Fin 2)) ^ d₃ ++ rawNonTw specR .w4 rest₃) := by
                    simp [rawNonTw, specR, pow_succ_list]
                  rw [hz, ho]; rfl
                have hq : (rawNonTw specR .w4 ((.w2, d) :: (.z, 1) :: (.o, d₃) :: rest₃))[i + 3]? = some (1 : Fin 2) := by
                  rw [heq, List.getElem?_append_right (by rw [len_pow01]; omega), len_pow01,
                    show i + 3 - 2 * (d + 1) = 2 by omega, heq2]; rfl
                rw [List.getElem?_eq_getElem (by omega)] at hq
                exact Option.some.inj hq
              rw [hbit] at h3; exact absurd h3 (by decide)
            | d₂' + 3 =>
              have hbit : (rawNonTw specR .w4 ((.w2, d) :: (.z, d₂' + 3) :: (.o, d₃) :: rest₃))[i + 4]'(by omega) = 0 := by
                have heq2 : rawNonTw specR .w4 ((.z, d₂' + 3) :: (.o, d₃) :: rest₃) =
                    (([0] : List (Fin 2)) ^ (d₂' + 4)) ++ rawNonTw specR .w4 ((.o, d₃) :: rest₃) := by
                  simp [rawNonTw, specR]
                have hq : (rawNonTw specR .w4 ((.w2, d) :: (.z, d₂' + 3) :: (.o, d₃) :: rest₃))[i + 4]? = some (0 : Fin 2) := by
                  rw [heq, List.getElem?_append_right (by rw [len_pow01]; omega), len_pow01,
                    show i + 4 - 2 * (d + 1) = 3 by omega, heq2,
                    List.getElem?_append_left (by rw [len_pow0]; omega),
                    List.getElem?_eq_getElem (by rw [len_pow0]; omega), getElem_pow0]
                rw [List.getElem?_eq_getElem (by omega)] at hq
                exact Option.some.inj hq
              rw [hbit] at h4; exact absurd h4 (by decide)
      · have hi' : (i - 2 * (d + 1)) + 4 < (rawNonTw specR .w4 rest).length := by
          simp only [heq, List.length_append, len_pow01] at hi; omega
        have hidx : ∀ k (hk : i + k < (rawNonTw specR .w4 ((.w2, d) :: rest)).length),
            (rawNonTw specR .w4 ((.w2, d) :: rest))[i + k]'hk =
              (rawNonTw specR .w4 rest)[i - 2 * (d + 1) + k]'(by simp only [heq, List.length_append, len_pow01] at hk; omega) := by
          intro k hk
          have hq : (rawNonTw specR .w4 ((.w2, d) :: rest))[i + k]? =
              (rawNonTw specR .w4 rest)[i - 2 * (d + 1) + k]? := by
            rw [heq, List.getElem?_append_right (by rw [len_pow01]; omega), len_pow01,
              show i + k - 2 * (d + 1) = i - 2 * (d + 1) + k by omega]
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simp only [heq, List.length_append, len_pow01] at hk; omega)] at hq
          exact Option.some.inj hq
        exact no10001_rawNonTwR (validR_tail hv) (i - 2 * (d + 1)) hi'
          ⟨(hidx 0 (by omega)).symm.trans h0, (hidx 1 (by omega)).symm.trans h1,
           (hidx 2 (by omega)).symm.trans h2, (hidx 3 (by omega)).symm.trans h3,
           (hidx 4 (by omega)).symm.trans h4⟩

private theorem coalesced_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → GuardedCoalescedWord specR .w4 R
  | [], _ => trivial
  | f :: rest, hv => by
    refine ⟨?_, coalesced_R (validR_tail hv)⟩
    rw [takeNonTwPrefix_eq_take]
    refine noFactor_of_take ?_
    intro ⟨p, q, hpq⟩
    have hinf : (rawNonTw specR .w4 (f :: rest)) =
        (p ++ [0, 0, 0]) ++ ([1, 0, 0, 0, 1] : List (Fin 2)) ++ q := by
      have hw2 : (specR.word .w4) ^ 2 = ([0, 0, 0] ++ [1, 0, 0, 0, 1] : List (Fin 2)) := rfl
      rw [← hpq, hw2]; simp only [List.append_assoc]
    set i := (p ++ [0, 0, 0]).length
    have hi : i + 4 < (rawNonTw specR .w4 (f :: rest)).length := by
      rw [hinf]; simp [i]; omega
    have hget : ∀ k (hk : k < 5),
        (rawNonTw specR .w4 (f :: rest))[i + k]'(by omega) =
          ([1, 0, 0, 0, 1] : List (Fin 2))[k]'hk := by
      intro k hk
      have hq : (rawNonTw specR .w4 (f :: rest))[i + k]? =
          some (([1, 0, 0, 0, 1] : List (Fin 2))[k]'hk) := by
        rw [hinf, List.append_assoc, List.getElem?_append_right (show i ≤ i + k by omega),
          show i + k - i = k by omega, List.getElem?_append_left (by simp; omega),
          List.getElem?_eq_getElem hk]
      rw [List.getElem?_eq_getElem (by omega)] at hq
      exact Option.some.inj hq
    exact no10001_rawNonTwR hv i hi
      ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide),
       hget 3 (by decide), hget 4 (by decide)⟩

private theorem audit_frame_hygiene :
    ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hv
  rcases (evalValid_iff s).mp hv with ⟨_, hvL, hvR, _⟩
  exact ⟨merged_of_validL hvL, merged_of_validR hvR,
    noAdjStride0_L s.L, noAdjStride0_R s.R,
    noTripleCommute_L hvL, noTripleCommute_R hvR,
    noAdjNonPrim_L hvL, noAdjNonPrim_R hvR,
    no3Distinct_L s.L, no3Distinct_R s.R,
    anchored_of_validL hvL, anchored_of_validR hvR⟩

-- Global injectivity (`encL_inj`, `encR_inj`, `evalStackCfg_inj`)

private theorem lb_cons_inj {a b : Fin 2} {s t : ListBlank (Fin 2)}
    (h : a >> s = b >> t) : a = b ∧ s = t := by
  have hh := congrArg ListBlank.head h
  have ht := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at hh ht
  exact ⟨hh, ht⟩

private theorem lb_default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem lb_default_tail : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem one_cons_ne_default (s : ListBlank (Fin 2)) : c1 s ≠ default := by
  intro h
  have hh := congrArg ListBlank.head h
  simp only [c1, ListBlank.head_cons, lb_default_head] at hh
  exact absurd hh (by decide)

private theorem zeros_one_ne_default : ∀ (n : ℕ) (s : ListBlank (Fin 2)),
    (([0] : List (Fin 2)) ^ n) +> c1 s ≠ default
  | 0, s => one_cons_ne_default s
  | n + 1, s => fun h => by
    rw [pow_succ_list, lb_append_assoc] at h
    have ht := congrArg ListBlank.tail h
    simp only [lb_append_cons, lb_append_nil, ListBlank.tail_cons, lb_default_tail] at ht
    exact zeros_one_ne_default n s ht

private theorem ones_cancel : ∀ {a b : ℕ} {s t : ListBlank (Fin 2)},
    s.head = 0 → t.head = 0 →
    (([1] : List (Fin 2)) ^ a) +> s = (([1] : List (Fin 2)) ^ b) +> t →
    a = b ∧ s = t
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, _ + 1, s, _, hs, _, heq => by
    have hh := congrArg ListBlank.head heq
    rw [pow_succ_list, lb_append_assoc] at hh
    simp only [pow_zero_list, lb_append_nil, lb_append_cons, ListBlank.head_cons, hs] at hh
    exact absurd hh (by decide)
  | _ + 1, 0, _, t, _, ht, heq => by
    have hh := congrArg ListBlank.head heq
    rw [pow_succ_list, lb_append_assoc] at hh
    simp only [pow_zero_list, lb_append_nil, lb_append_cons, ListBlank.head_cons, ht] at hh
    exact absurd hh (by decide)
  | a + 1, b + 1, s, t, hs, ht, heq => by
    rw [pow_succ_list, pow_succ_list, lb_append_assoc, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    have htail := (lb_cons_inj heq).2
    rcases ones_cancel hs ht htail with ⟨hab, hst⟩
    exact ⟨congrArg Nat.succ hab, hst⟩

private theorem zeros_cancel : ∀ {a b : ℕ} {s t : ListBlank (Fin 2)},
    s.head = 1 → t.head = 1 →
    (([0] : List (Fin 2)) ^ a) +> s = (([0] : List (Fin 2)) ^ b) +> t →
    a = b ∧ s = t
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, _ + 1, s, _, hs, _, heq => by
    have hh := congrArg ListBlank.head heq
    rw [pow_succ_list, lb_append_assoc] at hh
    simp only [pow_zero_list, lb_append_nil, lb_append_cons, ListBlank.head_cons, hs] at hh
    exact absurd hh (by decide)
  | _ + 1, 0, _, t, _, ht, heq => by
    have hh := congrArg ListBlank.head heq
    rw [pow_succ_list, lb_append_assoc] at hh
    simp only [pow_zero_list, lb_append_nil, lb_append_cons, ListBlank.head_cons, ht] at hh
    exact absurd hh (by decide)
  | a + 1, b + 1, s, t, hs, ht, heq => by
    rw [pow_succ_list, pow_succ_list, lb_append_assoc, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    have htail := (lb_cons_inj heq).2
    rcases zeros_cancel hs ht htail with ⟨hab, hst⟩
    exact ⟨congrArg Nat.succ hab, hst⟩

private theorem lb_head_append_cons (b : Fin 2) (u : List (Fin 2)) (t : ListBlank (Fin 2)) :
    ((b :: u) +> t).head = b := by
  rw [lb_append_cons, ListBlank.head_cons]

private theorem eL_head_o (d : ℕ) (rest : List (TokL × ℕ)) :
    (eL ((.o, d) :: rest)).head = 1 := by
  rw [eL_cons_o, pow_succ_list, lb_append_assoc]; exact lb_head_append_cons _ _ _

private theorem eL_head_z (d : ℕ) (rest : List (TokL × ℕ)) :
    (eL ((.z, d) :: rest)).head = 0 := by
  rw [eL_cons_z, pow_succ_list, lb_append_assoc]; exact lb_head_append_cons _ _ _

private theorem eL_head_w (d : ℕ) (rest : List (TokL × ℕ)) :
    (eL ((.w, d) :: rest)).head = 0 := by
  rw [eL_cons_w, pow_succ_list, lb_append_assoc]; exact lb_head_append_cons _ _ _

private theorem eR_head_o (d : ℕ) (rest : List (TokR × ℕ)) :
    (eR ((.o, d) :: rest)).head = 1 := by
  rw [eR_cons_o, pow_succ_list, lb_append_assoc]; exact lb_head_append_cons _ _ _

private theorem eR_head_z (d : ℕ) (rest : List (TokR × ℕ)) :
    (eR ((.z, d) :: rest)).head = 0 := by
  rw [eR_cons_z, pow_succ_list, lb_append_assoc]; exact lb_head_append_cons _ _ _

private theorem eR_head_w2 (d : ℕ) (rest : List (TokR × ℕ)) :
    (eR ((.w2, d) :: rest)).head = 0 := by
  rw [eR_cons_w2, pow_succ_list, lb_append_assoc]; exact lb_head_append_cons _ _ _

private theorem eR_head_w4 (d : ℕ) (rest : List (TokR × ℕ)) :
    (eR ((.w4, d) :: rest)).head = 0 := by
  rw [eR_cons_w4, pow_succ_list, lb_append_assoc]; exact lb_head_append_cons _ _ _

private theorem eL_head_zero_of_ne_o {L : List (TokL × ℕ)}
    (h : ∀ d r, L ≠ (.o, d) :: r) : (eL L).head = 0 := by
  cases L with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o => exact (h d rest rfl).elim
    | z => exact eL_head_z d rest
    | w => exact eL_head_w d rest

private theorem eL_ne_default {L : List (TokL × ℕ)} (hv : validL L = true) (hne : L ≠ []) :
    eL L ≠ default := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o =>
      rw [eL_cons_o, pow_succ_list, lb_append_assoc, lb_append_cons, lb_append_nil]
      exact one_cons_ne_default _
    | w =>
      rw [eL_cons_w, pow_succ_list, lb_append_assoc]
      simp only [lb_append_cons, lb_append_nil]
      exact zeros_one_ne_default 1 _
    | z =>
      rcases validL_z_next hv with ⟨d₂, rest₂, rfl, _⟩
      rw [eL_cons_z, eL_cons_o, pow_succ_list (u := [1]), lb_append_assoc, lb_append_cons, lb_append_nil]
      exact zeros_one_ne_default (d + 1) _

private theorem eL_z_ne_0111 {d : ℕ} {rest : List (TokL × ℕ)} (hv : validL ((.z, d) :: rest) = true)
    (u : ListBlank (Fin 2)) :
    eL ((.z, d) :: rest) ≠ c0 (c1 (c1 (c1 u))) := by
  rcases validL_z_next hv with ⟨d₂, rest₂, rfl, hlt⟩
  have hrest_ne_o : ∀ d' r', rest₂ ≠ (.o, d') :: r' := by
    intro d' r' heq; subst heq
    exact validL_ne_head (validL_tail hv) rfl
  have hr2h : (eL rest₂).head = 0 := eL_head_zero_of_ne_o hrest_ne_o
  intro heq
  cases d with
  | succ d' =>
    rw [eL_cons_z, pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    exact absurd (lb_cons_inj (lb_cons_inj heq).2).1 (by decide)
  | zero =>
    have hd2 := hlt rfl
    match d₂ with
    | 0 =>
      rw [eL_cons_z, eL_cons_o] at heq
      have hheq : c0 (c1 (eL rest₂)) = c0 (c1 (c1 (c1 u))) := by
        simpa only [pow_succ_list, pow_zero_list, lb_append_assoc, lb_append_cons, lb_append_nil] using heq
      have h3 := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj hheq).2).2
      simp only [c1, ListBlank.head_cons, hr2h] at h3
      exact absurd h3 (by decide)
    | 1 =>
      rw [eL_cons_z, eL_cons_o] at heq
      have hheq : c0 (c1 (c1 (eL rest₂))) = c0 (c1 (c1 (c1 u))) := by
        simpa only [pow_succ_list, pow_zero_list, lb_append_assoc, lb_append_cons, lb_append_nil] using heq
      have h4 := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj (lb_cons_inj hheq).2).2).2
      simp only [c1, ListBlank.head_cons, hr2h] at h4
      exact absurd h4 (by decide)
    | _ + 2 => omega

private theorem eL_ne_0111_of_ne_w {L : List (TokL × ℕ)} (hv : validL L = true)
    (h : ∀ d r, L ≠ (.w, d) :: r) (u : ListBlank (Fin 2)) :
    eL L ≠ c0 (c1 (c1 (c1 u))) := by
  cases L with
  | nil => exact (zeros_one_ne_default 1 (c1 (c1 u))).symm
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | w => exact (h d rest rfl).elim
    | o =>
      intro heq
      have hh := congrArg ListBlank.head heq
      rw [eL_head_o, c0, ListBlank.head_cons] at hh
      exact absurd hh (by decide)
    | z => exact eL_z_ne_0111 hv u

private theorem w_cancel : ∀ {d₁ d₂ : ℕ} {r₁ r₂ : List (TokL × ℕ)},
    validL r₁ = true → validL r₂ = true →
    (∀ d r, r₁ ≠ (.w, d) :: r) → (∀ d r, r₂ ≠ (.w, d) :: r) →
    (([0, 1, 1, 1] : List (Fin 2)) ^ d₁) +> eL r₁ =
      (([0, 1, 1, 1] : List (Fin 2)) ^ d₂) +> eL r₂ →
    d₁ = d₂ ∧ eL r₁ = eL r₂
  | 0, 0, _, _, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, _ + 1, _, _, hv1, _, hnw1, _, heq => by
    rw [pow_zero_list, lb_append_nil, pow_succ_list, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    exact (eL_ne_0111_of_ne_w hv1 hnw1 _ heq).elim
  | _ + 1, 0, _, _, _, hv2, _, hnw2, heq => by
    rw [pow_zero_list, lb_append_nil, pow_succ_list, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    exact (eL_ne_0111_of_ne_w hv2 hnw2 _ heq.symm).elim
  | d₁ + 1, d₂ + 1, r₁, r₂, hv1, hv2, hnw1, hnw2, heq => by
    rw [pow_succ_list, pow_succ_list, lb_append_assoc, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    have h4 := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
    rcases w_cancel hv1 hv2 hnw1 hnw2 h4 with ⟨hd, hr⟩
    exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true → eL L₁ = eL L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv2, heq => (eL_ne_default hv2 (List.cons_ne_nil _ _) heq.symm).elim
  | _ :: _, [], hv1, _, heq => (eL_ne_default hv1 (List.cons_ne_nil _ _) heq).elim
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv1, hv2, heq => by
    cases t₁ with
    | o =>
      cases t₂ with
      | z =>
        have hh := congrArg ListBlank.head heq
        rw [eL_head_o, eL_head_z] at hh; exact absurd hh (by decide)
      | w =>
        have hh := congrArg ListBlank.head heq
        rw [eL_head_o, eL_head_w] at hh; exact absurd hh (by decide)
      | o =>
        have hr1 : (eL r₁).head = 0 := eL_head_zero_of_ne_o (fun d r h => by
          subst h; exact validL_ne_head hv1 rfl)
        have hr2 : (eL r₂).head = 0 := eL_head_zero_of_ne_o (fun d r h => by
          subst h; exact validL_ne_head hv2 rfl)
        rw [eL_cons_o, eL_cons_o] at heq
        rcases ones_cancel hr1 hr2 heq with ⟨hd, hr⟩
        have hd' : d₁ = d₂ := by omega
        subst hd'
        exact congrArg ((.o, d₁) :: ·) (encL_inj (validL_tail hv1) (validL_tail hv2) hr)
    | z =>
      cases t₂ with
      | o =>
        have hh := congrArg ListBlank.head heq
        rw [eL_head_z, eL_head_o] at hh; exact absurd hh (by decide)
      | w =>
        have hw : eL ((.w, d₂) :: r₂) = c0 (c1 (c1 (c1 (([0, 1, 1, 1] : List (Fin 2)) ^ d₂ +> eL r₂)))) := by
          rw [eL_cons_w, pow_succ_list, lb_append_assoc]
          simp only [lb_append_cons, lb_append_nil]
        rw [hw] at heq
        exact (eL_z_ne_0111 hv1 _ heq).elim
      | z =>
        rcases validL_z_next hv1 with ⟨k₁, s₁, hr1eq, _⟩
        rcases validL_z_next hv2 with ⟨k₂, s₂, hr2eq, _⟩
        have hr1 : (eL r₁).head = 1 := by rw [hr1eq]; exact eL_head_o k₁ s₁
        have hr2 : (eL r₂).head = 1 := by rw [hr2eq]; exact eL_head_o k₂ s₂
        rw [eL_cons_z, eL_cons_z] at heq
        rcases zeros_cancel hr1 hr2 heq with ⟨hd, hr⟩
        have hd' : d₁ = d₂ := by omega
        subst hd'
        exact congrArg ((.z, d₁) :: ·) (encL_inj (validL_tail hv1) (validL_tail hv2) hr)
    | w =>
      cases t₂ with
      | o =>
        have hh := congrArg ListBlank.head heq
        rw [eL_head_w, eL_head_o] at hh; exact absurd hh (by decide)
      | z =>
        have hw : eL ((.w, d₁) :: r₁) = c0 (c1 (c1 (c1 (([0, 1, 1, 1] : List (Fin 2)) ^ d₁ +> eL r₁)))) := by
          rw [eL_cons_w, pow_succ_list, lb_append_assoc]
          simp only [lb_append_cons, lb_append_nil]
        rw [hw] at heq
        exact (eL_z_ne_0111 hv2 _ heq.symm).elim
      | w =>
        have hnw1 : ∀ d r, r₁ ≠ (.w, d) :: r := fun d r h => by
          subst h; exact validL_ne_head hv1 rfl
        have hnw2 : ∀ d r, r₂ ≠ (.w, d) :: r := fun d r h => by
          subst h; exact validL_ne_head hv2 rfl
        rw [eL_cons_w, eL_cons_w] at heq
        rcases w_cancel (validL_tail hv1) (validL_tail hv2) hnw1 hnw2 heq with ⟨hd, hr⟩
        have hd' : d₁ = d₂ := by omega
        subst hd'
        exact congrArg ((.w, d₁) :: ·) (encL_inj (validL_tail hv1) (validL_tail hv2) hr)

-- Right-side injectivity (`encR_inj`)

private theorem eR_head_zero_of_ne_o {R : List (TokR × ℕ)}
    (h : ∀ d r, R ≠ (.o, d) :: r) : (eR R).head = 0 := by
  cases R with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o => exact (h d rest rfl).elim
    | z => exact eR_head_z d rest
    | w2 => exact eR_head_w2 d rest
    | w4 => exact eR_head_w4 d rest

private theorem eR_ne_default {R : List (TokR × ℕ)} (hv : validR R = true) (hne : R ≠ []) :
    eR R ≠ default := by
  cases R with
  | nil => exact (hne rfl).elim
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o =>
      rw [eR_cons_o, pow_succ_list, lb_append_assoc, lb_append_cons, lb_append_nil]
      exact one_cons_ne_default _
    | w2 =>
      rw [eR_cons_w2, pow_succ_list, lb_append_assoc]
      simp only [lb_append_cons, lb_append_nil]
      exact zeros_one_ne_default 1 _
    | w4 =>
      rw [eR_cons_w4, pow_succ_list, lb_append_assoc]
      simp only [lb_append_cons, lb_append_nil]
      exact zeros_one_ne_default 3 _
    | z =>
      rcases validR_z_next hv with ⟨_, _, d₂, rest₂, rfl⟩
      rw [eR_cons_z, eR_cons_o, pow_succ_list (u := [1]), lb_append_assoc, lb_append_cons, lb_append_nil]
      exact zeros_one_ne_default (d + 1) _

private theorem eR_ne_01_of_ne_w2 {R : List (TokR × ℕ)} (hv : validR R = true)
    (h : ∀ d r, R ≠ (.w2, d) :: r) (u : ListBlank (Fin 2)) :
    eR R ≠ c0 (c1 u) := by
  cases R with
  | nil => exact (zeros_one_ne_default 1 u).symm
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | w2 => exact (h d rest rfl).elim
    | o =>
      intro heq
      have hh := congrArg ListBlank.head heq
      rw [eR_head_o, c0, ListBlank.head_cons] at hh; exact absurd hh (by decide)
    | w4 =>
      intro heq
      rw [eR_cons_w4, pow_succ_list, lb_append_assoc] at heq
      simp only [lb_append_cons, lb_append_nil] at heq
      exact absurd (lb_cons_inj (lb_cons_inj heq).2).1 (by decide)
    | z =>
      rcases validR_z_next hv with ⟨hd0, _, _, _, _⟩
      intro heq
      cases d with
      | zero => exact hd0 rfl
      | succ _ =>
        rw [eR_cons_z, pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc] at heq
        simp only [lb_append_cons, lb_append_nil] at heq
        exact absurd (lb_cons_inj (lb_cons_inj heq).2).1 (by decide)

private theorem eR_ne_0001_of_ne_w4 {R : List (TokR × ℕ)} (hv : validR R = true)
    (h : ∀ d r, R ≠ (.w4, d) :: r) (u : ListBlank (Fin 2)) :
    eR R ≠ c0 (c0 (c0 (c1 u))) := by
  cases R with
  | nil => exact (zeros_one_ne_default 3 u).symm
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | w4 => exact (h d rest rfl).elim
    | o =>
      intro heq
      have hh := congrArg ListBlank.head heq
      rw [eR_head_o, c0, ListBlank.head_cons] at hh; exact absurd hh (by decide)
    | w2 =>
      intro heq
      rw [eR_cons_w2, pow_succ_list, lb_append_assoc] at heq
      simp only [lb_append_cons, lb_append_nil] at heq
      exact absurd (lb_cons_inj (lb_cons_inj heq).2).1 (by decide)
    | z =>
      rcases validR_z_next hv with ⟨_, hd2, d₂, rest₂, rfl⟩
      intro heq
      have h1h : (eR ((.o, d₂) :: rest₂)).head = 1 := eR_head_o d₂ rest₂
      rw [eR_cons_z] at heq
      have hzeq : (([0] : List (Fin 2)) ^ (d + 1)) +> eR ((.o, d₂) :: rest₂) =
          (([0] : List (Fin 2)) ^ 3) +> c1 u := by
        simpa only [pow_succ_list, pow_zero_list, lb_append_assoc, lb_append_cons, lb_append_nil] using heq
      have hc1h : (c1 u).head = 1 := by rw [c1, ListBlank.head_cons]
      rcases zeros_cancel h1h hc1h hzeq with ⟨hd, _⟩
      exact hd2 (by omega)

private theorem w2_cancel : ∀ {d₁ d₂ : ℕ} {r₁ r₂ : List (TokR × ℕ)},
    validR r₁ = true → validR r₂ = true →
    (∀ d r, r₁ ≠ (.w2, d) :: r) → (∀ d r, r₂ ≠ (.w2, d) :: r) →
    (([0, 1] : List (Fin 2)) ^ d₁) +> eR r₁ =
      (([0, 1] : List (Fin 2)) ^ d₂) +> eR r₂ →
    d₁ = d₂ ∧ eR r₁ = eR r₂
  | 0, 0, _, _, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, _ + 1, _, _, hv1, _, hnw1, _, heq => by
    rw [pow_zero_list, lb_append_nil, pow_succ_list, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    exact (eR_ne_01_of_ne_w2 hv1 hnw1 _ heq).elim
  | _ + 1, 0, _, _, _, hv2, _, hnw2, heq => by
    rw [pow_zero_list, lb_append_nil, pow_succ_list, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    exact (eR_ne_01_of_ne_w2 hv2 hnw2 _ heq.symm).elim
  | d₁ + 1, d₂ + 1, r₁, r₂, hv1, hv2, hnw1, hnw2, heq => by
    rw [pow_succ_list, pow_succ_list, lb_append_assoc, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    have h2 := (lb_cons_inj (lb_cons_inj heq).2).2
    rcases w2_cancel hv1 hv2 hnw1 hnw2 h2 with ⟨hd, hr⟩
    exact ⟨congrArg Nat.succ hd, hr⟩

private theorem w4_cancel : ∀ {d₁ d₂ : ℕ} {r₁ r₂ : List (TokR × ℕ)},
    validR r₁ = true → validR r₂ = true →
    (∀ d r, r₁ ≠ (.w4, d) :: r) → (∀ d r, r₂ ≠ (.w4, d) :: r) →
    (([0, 0, 0, 1] : List (Fin 2)) ^ d₁) +> eR r₁ =
      (([0, 0, 0, 1] : List (Fin 2)) ^ d₂) +> eR r₂ →
    d₁ = d₂ ∧ eR r₁ = eR r₂
  | 0, 0, _, _, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, _ + 1, _, _, hv1, _, hnw1, _, heq => by
    rw [pow_zero_list, lb_append_nil, pow_succ_list, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    exact (eR_ne_0001_of_ne_w4 hv1 hnw1 _ heq).elim
  | _ + 1, 0, _, _, _, hv2, _, hnw2, heq => by
    rw [pow_zero_list, lb_append_nil, pow_succ_list, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    exact (eR_ne_0001_of_ne_w4 hv2 hnw2 _ heq.symm).elim
  | d₁ + 1, d₂ + 1, r₁, r₂, hv1, hv2, hnw1, hnw2, heq => by
    rw [pow_succ_list, pow_succ_list, lb_append_assoc, lb_append_assoc] at heq
    simp only [lb_append_cons, lb_append_nil] at heq
    have h4 := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
    rcases w4_cancel hv1 hv2 hnw1 hnw2 h4 with ⟨hd, hr⟩
    exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    validR R₁ = true → validR R₂ = true → eR R₁ = eR R₂ → R₁ = R₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv2, heq => (eR_ne_default hv2 (List.cons_ne_nil _ _) heq.symm).elim
  | _ :: _, [], hv1, _, heq => (eR_ne_default hv1 (List.cons_ne_nil _ _) heq).elim
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, hv1, hv2, heq => by
    cases t₁ with
    | o =>
      cases t₂ with
      | o =>
        have hr1 : (eR r₁).head = 0 := eR_head_zero_of_ne_o (fun d r h => by
          subst h; exact validR_ne_head hv1 rfl)
        have hr2 : (eR r₂).head = 0 := eR_head_zero_of_ne_o (fun d r h => by
          subst h; exact validR_ne_head hv2 rfl)
        rw [eR_cons_o, eR_cons_o] at heq
        rcases ones_cancel hr1 hr2 heq with ⟨hd, hr⟩
        have hd' : d₁ = d₂ := by omega
        subst hd'
        exact congrArg ((.o, d₁) :: ·) (encR_inj (validR_tail hv1) (validR_tail hv2) hr)
      | z =>
        have hh := congrArg ListBlank.head heq
        rw [eR_head_o, eR_head_z] at hh; exact absurd hh (by decide)
      | w2 =>
        have hh := congrArg ListBlank.head heq
        rw [eR_head_o, eR_head_w2] at hh; exact absurd hh (by decide)
      | w4 =>
        have hh := congrArg ListBlank.head heq
        rw [eR_head_o, eR_head_w4] at hh; exact absurd hh (by decide)
    | w2 =>
      cases t₂ with
      | w2 =>
        have hnw1 : ∀ d r, r₁ ≠ (.w2, d) :: r := fun d r h => by
          subst h; exact validR_ne_head hv1 rfl
        have hnw2 : ∀ d r, r₂ ≠ (.w2, d) :: r := fun d r h => by
          subst h; exact validR_ne_head hv2 rfl
        rw [eR_cons_w2, eR_cons_w2] at heq
        rcases w2_cancel (validR_tail hv1) (validR_tail hv2) hnw1 hnw2 heq with ⟨hd, hr⟩
        have hd' : d₁ = d₂ := by omega
        subst hd'
        exact congrArg ((.w2, d₁) :: ·) (encR_inj (validR_tail hv1) (validR_tail hv2) hr)
      | o | z | w4 =>
        have hw : eR ((.w2, d₁) :: r₁) = c0 (c1 (([0, 1] : List (Fin 2)) ^ d₁ +> eR r₁)) := by
          rw [eR_cons_w2, pow_succ_list, lb_append_assoc]
          simp only [lb_append_cons, lb_append_nil]
        rw [hw] at heq
        exact (eR_ne_01_of_ne_w2 hv2 (fun _ _ h => by cases h) _ heq.symm).elim
    | w4 =>
      cases t₂ with
      | w4 =>
        have hnw1 : ∀ d r, r₁ ≠ (.w4, d) :: r := fun d r h => by
          subst h; exact validR_ne_head hv1 rfl
        have hnw2 : ∀ d r, r₂ ≠ (.w4, d) :: r := fun d r h => by
          subst h; exact validR_ne_head hv2 rfl
        rw [eR_cons_w4, eR_cons_w4] at heq
        rcases w4_cancel (validR_tail hv1) (validR_tail hv2) hnw1 hnw2 heq with ⟨hd, hr⟩
        have hd' : d₁ = d₂ := by omega
        subst hd'
        exact congrArg ((.w4, d₁) :: ·) (encR_inj (validR_tail hv1) (validR_tail hv2) hr)
      | o | z | w2 =>
        have hw : eR ((.w4, d₁) :: r₁) = c0 (c0 (c0 (c1 (([0, 0, 0, 1] : List (Fin 2)) ^ d₁ +> eR r₁)))) := by
          rw [eR_cons_w4, pow_succ_list, lb_append_assoc]
          simp only [lb_append_cons, lb_append_nil]
        rw [hw] at heq
        exact (eR_ne_0001_of_ne_w4 hv2 (fun _ _ h => by cases h) _ heq.symm).elim
    | z =>
      cases t₂ with
      | z =>
        rcases validR_z_next hv1 with ⟨_, _, k₁, s₁, hr1eq⟩
        rcases validR_z_next hv2 with ⟨_, _, k₂, s₂, hr2eq⟩
        have hr1 : (eR r₁).head = 1 := by rw [hr1eq]; exact eR_head_o k₁ s₁
        have hr2 : (eR r₂).head = 1 := by rw [hr2eq]; exact eR_head_o k₂ s₂
        rw [eR_cons_z, eR_cons_z] at heq
        rcases zeros_cancel hr1 hr2 heq with ⟨hd, hr⟩
        have hd' : d₁ = d₂ := by omega
        subst hd'
        exact congrArg ((.z, d₁) :: ·) (encR_inj (validR_tail hv1) (validR_tail hv2) hr)
      | o =>
        have hh := congrArg ListBlank.head heq
        rw [eR_head_z, eR_head_o] at hh; exact absurd hh (by decide)
      | w2 =>
        have hw : eR ((.w2, d₂) :: r₂) = c0 (c1 (([0, 1] : List (Fin 2)) ^ d₂ +> eR r₂)) := by
          rw [eR_cons_w2, pow_succ_list, lb_append_assoc]
          simp only [lb_append_cons, lb_append_nil]
        rw [hw] at heq
        exact (eR_ne_01_of_ne_w2 hv1 (fun _ _ h => by cases h) _ heq).elim
      | w4 =>
        have hw : eR ((.w4, d₂) :: r₂) = c0 (c0 (c0 (c1 (([0, 0, 0, 1] : List (Fin 2)) ^ d₂ +> eR r₂)))) := by
          rw [eR_cons_w4, pow_succ_list, lb_append_assoc]
          simp only [lb_append_cons, lb_append_nil]
        rw [hw] at heq
        exact (eR_ne_0001_of_ne_w4 hv1 (fun _ _ h => by cases h) _ heq).elim


private theorem eR_head_zero_of_mBR0 {R : List (TokR × ℕ)}
    (hh : headOkR .mBR0 ((R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true) :
    (eR R).head = 0 := by
  cases R with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | z => exact eR_head_z d rest
    | w2 => exact eR_head_w2 d rest
    | w4 => exact eR_head_w4 d rest
    | o => simp [headOkR] at hh

private theorem evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  rintro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv₁ hv₂ hcfg
  rcases (evalValid_iff ⟨m₁, L₁, R₁⟩).mp hv₁ with ⟨hhR₁, hvL₁, hvR₁, _⟩
  rcases (evalValid_iff ⟨m₂, L₂, R₂⟩).mp hv₂ with ⟨hhR₂, hvL₂, hvR₂, _⟩
  have hq := congrArg Cfg.q hcfg
  have hm : m₁ = m₂ := by
    cases m₁ <;> cases m₂ <;> first
      | rfl
      | (simp [evalStackCfg] at hq; done)
      | (have hh := congrArg (fun c : Cfg (Fin 2) (Fin 6) => c.tape.head) hcfg
         first
         | (simp only [evalStackCfg, ListBlank.head_cons] at hh
            rw [eR_head_zero_of_mBR0 hhR₁] at hh; exact absurd hh (by decide))
         | (simp only [evalStackCfg, ListBlank.head_cons] at hh
            rw [eR_head_zero_of_mBR0 hhR₂] at hh; exact absurd hh (by decide)))
  subst hm
  have hLR : eL L₁ = eL L₂ ∧ eR R₁ = eR R₂ := by
    cases m₁ with
    | mAR | mBR0 | mDR =>
      simp only [evalStackCfg, Cfg.mk.injEq, Turing.Tape.mk.injEq] at hcfg
      rcases hcfg with ⟨_, hhd, hl, htl⟩
      refine ⟨hl, ?_⟩
      calc eR R₁ = (eR R₁).head >> (eR R₁).tail := (ListBlank.cons_head_tail _).symm
        _ = (eR R₂).head >> (eR R₂).tail := by rw [hhd, htl]
        _ = eR R₂ := ListBlank.cons_head_tail _
    | mBR1 =>
      simp only [evalStackCfg, Cfg.mk.injEq, Turing.Tape.mk.injEq,
        ListBlank.tail_cons] at hcfg
      rcases hcfg with ⟨_, _, hl, hr⟩
      exact ⟨hl, hr⟩
    | mCL | mEL =>
      simp only [evalStackCfg, Cfg.mk.injEq, Turing.Tape.mk.injEq] at hcfg
      rcases hcfg with ⟨_, hhd, htl, hr⟩
      refine ⟨?_, hr⟩
      calc eL L₁ = (eL L₁).head >> (eL L₁).tail := (ListBlank.cons_head_tail _).symm
        _ = (eL L₂).head >> (eL L₂).tail := by rw [hhd, htl]
        _ = eL L₂ := ListBlank.cons_head_tail _
  have hL := encL_inj hvL₁ hvL₂ hLR.1
  have hR := encR_inj hvR₁ hvR₂ hLR.2
  subst hL; subst hR; rfl

-- Section 5: `HalfUpdate` Composition Helpers & `pack_sound` Assemblers
-- ============================================================================

private theorem strideL_eq (t : TokL) : specL.stride t = 1 := rfl
private theorem strideR_eq (t : TokR) : specR.stride t = 1 := rfl

private theorem pushZL_head_ne_o (n : ℕ) (L : List (TokL × ℕ)) (d : ℕ) (r : List (TokL × ℕ)) :
    pushZL (n + 1) L ≠ (.o, d) :: r := by
  cases L with
  | nil => simp [pushZL]
  | cons f rest =>
    rcases f with ⟨t, d₀⟩
    cases t with
    | z => simp [pushZL]
    | w => simp [pushZL]
    | o =>
      cases n with
      | zero =>
        match d₀ with
        | 0 => simp [pushZL]
        | 1 => simp [pushZL]
        | 2 =>
          cases rest with
          | nil => simp [pushZL, pushWL]
          | cons f₂ _ => rcases f₂ with ⟨t₂, _⟩; cases t₂ <;> simp [pushZL, pushWL]
        | _ + 3 => simp [pushZL, pushWL]
      | succ _ => simp [pushZL]

private theorem pushOL_after_pushZL (m n : ℕ) (L : List (TokL × ℕ)) :
    pushOL (m + 1) (pushZL (n + 1) L) = (.o, m) :: pushZL (n + 1) L := by
  cases h : pushZL (n + 1) L with
  | nil => rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o => exact (pushZL_head_ne_o n L d rest h).elim
    | z => rfl
    | w => rfl

private theorem pushOL_ne_nil (n : ℕ) (L : List (TokL × ℕ)) : pushOL (n + 1) L ≠ [] := by
  cases L with
  | nil => simp [pushOL]
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushOL]

private theorem pushOR_ne_nil (n : ℕ) (R : List (TokR × ℕ)) : pushOR (n + 1) R ≠ [] := by
  cases R with
  | nil => simp [pushOR]
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> simp [pushOR]

private theorem half_id {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (X : List (Tok × ℕ)) :
    HalfUpdate spec X X 0 0 false :=
  Or.inl ⟨[], [], X, rfl, rfl, rfl, rfl, rfl⟩

private theorem half_prepend_cons {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    {X Y : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate spec X Y rd wr p) (a : Tok × ℕ) :
    HalfUpdate spec X (a :: Y) rd (guardedFrameBitLen spec a + wr) p := by
  rcases h with ⟨u, v, rest, hX, hY, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hX, hY, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨u, a :: v, rest, hX, by rw [hY]; rfl, hrd,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hwr], hp⟩
  · exact Or.inr ⟨u, a :: v, t, d, d', rest, hX, by rw [hY]; rfl, hst, hrd,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hwr]; omega, hp⟩

private theorem half_drop_head_cons {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    {X Y : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate spec X Y rd wr p) (a : Tok × ℕ) :
    HalfUpdate spec (a :: X) Y (guardedFrameBitLen spec a + rd) wr p := by
  rcases h with ⟨u, v, rest, hX, hY, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hX, hY, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨a :: u, v, rest, by rw [hX]; rfl, hY,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hrd], hwr, hp⟩
  · exact Or.inr ⟨a :: u, v, t, d, d', rest, by rw [hX]; rfl, hY, hst,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hrd]; omega, hwr, hp⟩

private theorem decide_grow_false (d k : ℕ) : false = decide (d + k + 1 < d ∧ 2 ≤ d) := by
  rw [eq_comm, decide_eq_false_iff_not]; omega

private theorem half_pushOL_direct (k : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (pushOL k L) 0 k false := by
  cases k with
  | zero => exact half_id specL L
  | succ k' =>
    cases L with
    | nil =>
      refine Or.inl ⟨[], [(.o, k')], [], rfl, by simp [pushOL], rfl, ?_, rfl⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z =>
        refine Or.inl ⟨[], [(.o, k')], (.z, d) :: rest, rfl, by simp [pushOL], rfl, ?_, rfl⟩
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]
      | w =>
        refine Or.inl ⟨[], [(.o, k')], (.w, d) :: rest, rfl, by simp [pushOL], rfl, ?_, rfl⟩
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]
      | o =>
        refine Or.inr ⟨[], [], .o, d, d + k' + 1, rest, rfl, by simp [pushOL], by decide, ?_, ?_, ?_⟩
        · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_o]; omega
        · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_o]; omega
        · exact decide_grow_false d k'

private theorem half_pushOL_comp (k : ℕ) {X Y : List (TokL × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate specL X Y rd wr p) :
    ∃ rd' wr' p', HalfUpdate specL X (pushOL k Y) rd' wr' p' ∧
      rd' ≤ rd ∧ wr' ≤ wr + k ∧ (p' = true → p = true) := by
  cases k with
  | zero => exact ⟨rd, wr, p, h, Nat.le_refl _, by omega, id⟩
  | succ k' =>
    rcases h with ⟨u, v, rest, hX, hY, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hX, hY, hst, hrd, hwr, hp⟩
    · cases v with
      | nil =>
        simp only [List.nil_append] at hY; rw [hY]
        cases rest with
        | nil =>
          refine ⟨rd, k' + 1, false, Or.inl ⟨u, [(.o, k')], [], hX, by simp [pushOL], hrd, ?_, rfl⟩,
            Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]
        | cons f rest₂ =>
          rcases f with ⟨t, d⟩
          cases t with
          | z =>
            refine ⟨rd, k' + 1, false, Or.inl ⟨u, [(.o, k')], (.z, d) :: rest₂, hX, by simp [pushOL], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]
          | w =>
            refine ⟨rd, k' + 1, false, Or.inl ⟨u, [(.o, k')], (.w, d) :: rest₂, hX, by simp [pushOL], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]
          | o =>
            refine ⟨rd, k' + 1, false, Or.inr ⟨u, [], .o, d, d + k' + 1, rest₂, hX, by simp [pushOL], by decide, ?_, ?_, ?_⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            · simp only [hrd, strideL_eq, body_lenL_o]; omega
            · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_o]; omega
            · exact decide_grow_false d k'
      | cons f vrest =>
        have hp_app : pushOL (k' + 1) ((f :: vrest) ++ rest) = pushOL (k' + 1) (f :: vrest) ++ rest := by
          rcases f with ⟨t, d⟩; cases t <;> rfl
        rw [hY, hp_app]
        refine ⟨rd, wr + (k' + 1), false, Or.inl ⟨u, pushOL (k' + 1) (f :: vrest), rest, hX, rfl, hrd, ?_, rfl⟩,
          Nat.le_refl _, Nat.le_refl _, by intro h; cases h⟩
        rw [bitLenL_pushOL, hwr]; omega
    · cases v with
      | nil =>
        simp only [List.nil_append] at hY; rw [hY]
        cases t with
        | z =>
          refine ⟨rd, wr + (k' + 1), p, Or.inr ⟨u, [(.o, k')], .z, d, d', rest, hX, by simp [pushOL], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o] at hwr ⊢; omega
        | w =>
          refine ⟨rd, wr + (k' + 1), p, Or.inr ⟨u, [(.o, k')], .w, d, d', rest, hX, by simp [pushOL], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o] at hwr ⊢; omega
        | o =>
          set d'' := d' + k' + 1
          set rd' := guardedStackBitLen specL u + (d - d'') * specL.stride .o * (specL.word .o).length
          set wr' := guardedStackBitLen specL [] + (d'' - d) * specL.stride .o * (specL.word .o).length
          set p' := decide (d'' < d ∧ 2 ≤ d)
          refine ⟨rd', wr', p', Or.inr ⟨u, [], .o, d, d'', rest, hX, by simp [pushOL, d''], by decide, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
          · simp only [rd', hrd, strideL_eq, body_lenL_o]; omega
          · simp only [wr', hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_o]; omega
          · intro hp'; simp only [p', decide_eq_true_eq] at hp'
            rw [hp]; exact decide_eq_true ⟨by omega, hp'.2⟩
      | cons f vrest =>
        have hp_app : pushOL (k' + 1) ((f :: vrest) ++ (t, d') :: rest) =
            pushOL (k' + 1) (f :: vrest) ++ (t, d') :: rest := by
          rcases f with ⟨t₀, d₀⟩; cases t₀ <;> rfl
        rw [hY, hp_app]
        refine ⟨rd, wr + (k' + 1), p, Or.inr ⟨u, pushOL (k' + 1) (f :: vrest), t, d, d', rest, hX, rfl, hst, hrd, ?_, hp⟩,
          Nat.le_refl _, Nat.le_refl _, id⟩
        rw [bitLenL_pushOL, hwr]; omega

private theorem half_pushWL_comp (k : ℕ) {X Y : List (TokL × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate specL X Y rd wr p) :
    ∃ rd' wr' p', HalfUpdate specL X (pushWL k Y) rd' wr' p' ∧
      rd' ≤ rd ∧ wr' ≤ wr + 4 * k ∧ (p' = true → p = true) := by
  cases k with
  | zero => exact ⟨rd, wr, p, h, Nat.le_refl _, by omega, id⟩
  | succ k' =>
    rcases h with ⟨u, v, rest, hX, hY, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hX, hY, hst, hrd, hwr, hp⟩
    · cases v with
      | nil =>
        simp only [List.nil_append] at hY; rw [hY]
        cases rest with
        | nil =>
          refine ⟨rd, 4 * (k' + 1), false, Or.inl ⟨u, [(.w, k')], [], hX, by simp [pushWL], hrd, ?_, rfl⟩,
            Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w]
        | cons f rest₂ =>
          rcases f with ⟨t, d⟩
          cases t with
          | z =>
            refine ⟨rd, 4 * (k' + 1), false, Or.inl ⟨u, [(.w, k')], (.z, d) :: rest₂, hX, by simp [pushWL], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w]
          | o =>
            refine ⟨rd, 4 * (k' + 1), false, Or.inl ⟨u, [(.w, k')], (.o, d) :: rest₂, hX, by simp [pushWL], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w]
          | w =>
            refine ⟨rd, 4 * (k' + 1), false, Or.inr ⟨u, [], .w, d, d + k' + 1, rest₂, hX, by simp [pushWL], by decide, ?_, ?_, ?_⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            · simp only [hrd, strideL_eq, body_lenL_w]; omega
            · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_w]; omega
            · exact decide_grow_false d k'
      | cons f vrest =>
        have hp_app : pushWL (k' + 1) ((f :: vrest) ++ rest) = pushWL (k' + 1) (f :: vrest) ++ rest := by
          rcases f with ⟨t, d⟩; cases t <;> rfl
        rw [hY, hp_app]
        refine ⟨rd, wr + 4 * (k' + 1), false, Or.inl ⟨u, pushWL (k' + 1) (f :: vrest), rest, hX, rfl, hrd, ?_, rfl⟩,
          Nat.le_refl _, Nat.le_refl _, by intro h; cases h⟩
        rw [bitLenL_pushWL, hwr]; omega
    · cases v with
      | nil =>
        simp only [List.nil_append] at hY; rw [hY]
        cases t with
        | z =>
          refine ⟨rd, wr + 4 * (k' + 1), p, Or.inr ⟨u, [(.w, k')], .z, d, d', rest, hX, by simp [pushWL], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w] at hwr ⊢; omega
        | o =>
          refine ⟨rd, wr + 4 * (k' + 1), p, Or.inr ⟨u, [(.w, k')], .o, d, d', rest, hX, by simp [pushWL], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w] at hwr ⊢; omega
        | w =>
          set d'' := d' + k' + 1
          set rd' := guardedStackBitLen specL u + (d - d'') * specL.stride .w * (specL.word .w).length
          set wr' := guardedStackBitLen specL [] + (d'' - d) * specL.stride .w * (specL.word .w).length
          set p' := decide (d'' < d ∧ 2 ≤ d)
          refine ⟨rd', wr', p', Or.inr ⟨u, [], .w, d, d'', rest, hX, by simp [pushWL, d''], by decide, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
          · simp only [rd', hrd, strideL_eq, body_lenL_w]; omega
          · simp only [wr', hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_w]; omega
          · intro hp'; simp only [p', decide_eq_true_eq] at hp'
            rw [hp]; exact decide_eq_true ⟨by omega, hp'.2⟩
      | cons f vrest =>
        have hp_app : pushWL (k' + 1) ((f :: vrest) ++ (t, d') :: rest) =
            pushWL (k' + 1) (f :: vrest) ++ (t, d') :: rest := by
          rcases f with ⟨t₀, d₀⟩; cases t₀ <;> rfl
        rw [hY, hp_app]
        refine ⟨rd, wr + 4 * (k' + 1), p, Or.inr ⟨u, pushWL (k' + 1) (f :: vrest), t, d, d', rest, hX, rfl, hst, hrd, ?_, hp⟩,
          Nat.le_refl _, Nat.le_refl _, id⟩
        rw [bitLenL_pushWL, hwr]; omega

private theorem half_pushOR_direct (k : ℕ) (R : List (TokR × ℕ)) :
    HalfUpdate specR R (pushOR k R) 0 k false := by
  cases k with
  | zero => exact half_id specR R
  | succ k' =>
    cases R with
    | nil =>
      refine Or.inl ⟨[], [(.o, k')], [], rfl, by simp [pushOR], rfl, ?_, rfl⟩
      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o]
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z =>
        refine Or.inl ⟨[], [(.o, k')], (.z, d) :: rest, rfl, by simp [pushOR], rfl, ?_, rfl⟩
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o]
      | w2 =>
        refine Or.inl ⟨[], [(.o, k')], (.w2, d) :: rest, rfl, by simp [pushOR], rfl, ?_, rfl⟩
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o]
      | w4 =>
        refine Or.inl ⟨[], [(.o, k')], (.w4, d) :: rest, rfl, by simp [pushOR], rfl, ?_, rfl⟩
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o]
      | o =>
        refine Or.inr ⟨[], [], .o, d, d + k' + 1, rest, rfl, by simp [pushOR], by decide, ?_, ?_, ?_⟩
        · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_o]; omega
        · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_o]; omega
        · exact decide_grow_false d k'

private theorem half_pushW2R_comp (k : ℕ) {X Y : List (TokR × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate specR X Y rd wr p) :
    ∃ rd' wr' p', HalfUpdate specR X (pushW2R k Y) rd' wr' p' ∧
      rd' ≤ rd ∧ wr' ≤ wr + 2 * k ∧ (p' = true → p = true) := by
  cases k with
  | zero => exact ⟨rd, wr, p, h, Nat.le_refl _, by omega, id⟩
  | succ k' =>
    rcases h with ⟨u, v, rest, hX, hY, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hX, hY, hst, hrd, hwr, hp⟩
    · cases v with
      | nil =>
        simp only [List.nil_append] at hY; rw [hY]
        cases rest with
        | nil =>
          refine ⟨rd, 2 * (k' + 1), false, Or.inl ⟨u, [(.w2, k')], [], hX, by simp [pushW2R], hrd, ?_, rfl⟩,
            Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2]
        | cons f rest₂ =>
          rcases f with ⟨t, d⟩
          cases t with
          | z =>
            refine ⟨rd, 2 * (k' + 1), false, Or.inl ⟨u, [(.w2, k')], (.z, d) :: rest₂, hX, by simp [pushW2R], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2]
          | o =>
            refine ⟨rd, 2 * (k' + 1), false, Or.inl ⟨u, [(.w2, k')], (.o, d) :: rest₂, hX, by simp [pushW2R], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2]
          | w4 =>
            refine ⟨rd, 2 * (k' + 1), false, Or.inl ⟨u, [(.w2, k')], (.w4, d) :: rest₂, hX, by simp [pushW2R], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2]
          | w2 =>
            refine ⟨rd, 2 * (k' + 1), false, Or.inr ⟨u, [], .w2, d, d + k' + 1, rest₂, hX, by simp [pushW2R], by decide, ?_, ?_, ?_⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            · simp only [hrd, strideR_eq, body_lenR_w2]; omega
            · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w2]; omega
            · exact decide_grow_false d k'
      | cons f vrest =>
        have hp_app : pushW2R (k' + 1) ((f :: vrest) ++ rest) = pushW2R (k' + 1) (f :: vrest) ++ rest := by
          rcases f with ⟨t, d⟩; cases t <;> rfl
        rw [hY, hp_app]
        refine ⟨rd, wr + 2 * (k' + 1), false, Or.inl ⟨u, pushW2R (k' + 1) (f :: vrest), rest, hX, rfl, hrd, ?_, rfl⟩,
          Nat.le_refl _, Nat.le_refl _, by intro h; cases h⟩
        rw [bitLenR_pushW2R, hwr]; omega
    · cases v with
      | nil =>
        simp only [List.nil_append] at hY; rw [hY]
        cases t with
        | z =>
          refine ⟨rd, wr + 2 * (k' + 1), p, Or.inr ⟨u, [(.w2, k')], .z, d, d', rest, hX, by simp [pushW2R], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2] at hwr ⊢; omega
        | o =>
          refine ⟨rd, wr + 2 * (k' + 1), p, Or.inr ⟨u, [(.w2, k')], .o, d, d', rest, hX, by simp [pushW2R], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2] at hwr ⊢; omega
        | w4 =>
          refine ⟨rd, wr + 2 * (k' + 1), p, Or.inr ⟨u, [(.w2, k')], .w4, d, d', rest, hX, by simp [pushW2R], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2] at hwr ⊢; omega
        | w2 =>
          set d'' := d' + k' + 1
          set rd' := guardedStackBitLen specR u + (d - d'') * specR.stride .w2 * (specR.word .w2).length
          set wr' := guardedStackBitLen specR [] + (d'' - d) * specR.stride .w2 * (specR.word .w2).length
          set p' := decide (d'' < d ∧ 2 ≤ d)
          refine ⟨rd', wr', p', Or.inr ⟨u, [], .w2, d, d'', rest, hX, by simp [pushW2R, d''], by decide, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
          · simp only [rd', hrd, strideR_eq, body_lenR_w2]; omega
          · simp only [wr', hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w2]; omega
          · intro hp'; simp only [p', decide_eq_true_eq] at hp'
            rw [hp]; exact decide_eq_true ⟨by omega, hp'.2⟩
      | cons f vrest =>
        have hp_app : pushW2R (k' + 1) ((f :: vrest) ++ (t, d') :: rest) =
            pushW2R (k' + 1) (f :: vrest) ++ (t, d') :: rest := by
          rcases f with ⟨t₀, d₀⟩; cases t₀ <;> rfl
        rw [hY, hp_app]
        refine ⟨rd, wr + 2 * (k' + 1), p, Or.inr ⟨u, pushW2R (k' + 1) (f :: vrest), t, d, d', rest, hX, rfl, hst, hrd, ?_, hp⟩,
          Nat.le_refl _, Nat.le_refl _, id⟩
        rw [bitLenR_pushW2R, hwr]; omega

private theorem half_pushW4R_comp (k : ℕ) {X Y : List (TokR × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate specR X Y rd wr p) :
    ∃ rd' wr' p', HalfUpdate specR X (pushW4R k Y) rd' wr' p' ∧
      rd' ≤ rd ∧ wr' ≤ wr + 4 * k ∧ (p' = true → p = true) := by
  cases k with
  | zero => exact ⟨rd, wr, p, h, Nat.le_refl _, by omega, id⟩
  | succ k' =>
    rcases h with ⟨u, v, rest, hX, hY, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, hX, hY, hst, hrd, hwr, hp⟩
    · cases v with
      | nil =>
        simp only [List.nil_append] at hY; rw [hY]
        cases rest with
        | nil =>
          refine ⟨rd, 4 * (k' + 1), false, Or.inl ⟨u, [(.w4, k')], [], hX, by simp [pushW4R], hrd, ?_, rfl⟩,
            Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4]
        | cons f rest₂ =>
          rcases f with ⟨t, d⟩
          cases t with
          | z =>
            refine ⟨rd, 4 * (k' + 1), false, Or.inl ⟨u, [(.w4, k')], (.z, d) :: rest₂, hX, by simp [pushW4R], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4]
          | o =>
            refine ⟨rd, 4 * (k' + 1), false, Or.inl ⟨u, [(.w4, k')], (.o, d) :: rest₂, hX, by simp [pushW4R], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4]
          | w2 =>
            refine ⟨rd, 4 * (k' + 1), false, Or.inl ⟨u, [(.w4, k')], (.w2, d) :: rest₂, hX, by simp [pushW4R], hrd, ?_, rfl⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4]
          | w4 =>
            refine ⟨rd, 4 * (k' + 1), false, Or.inr ⟨u, [], .w4, d, d + k' + 1, rest₂, hX, by simp [pushW4R], by decide, ?_, ?_, ?_⟩,
              Nat.le_refl _, by simp [hwr, guardedStackBitLen_nil, guardedStackBitLen_cons], by intro h; cases h⟩
            · simp only [hrd, strideR_eq, body_lenR_w4]; omega
            · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w4]; omega
            · exact decide_grow_false d k'
      | cons f vrest =>
        have hp_app : pushW4R (k' + 1) ((f :: vrest) ++ rest) = pushW4R (k' + 1) (f :: vrest) ++ rest := by
          rcases f with ⟨t, d⟩; cases t <;> rfl
        rw [hY, hp_app]
        refine ⟨rd, wr + 4 * (k' + 1), false, Or.inl ⟨u, pushW4R (k' + 1) (f :: vrest), rest, hX, rfl, hrd, ?_, rfl⟩,
          Nat.le_refl _, Nat.le_refl _, by intro h; cases h⟩
        rw [bitLenR_pushW4R, hwr]; omega
    · cases v with
      | nil =>
        simp only [List.nil_append] at hY; rw [hY]
        cases t with
        | z =>
          refine ⟨rd, wr + 4 * (k' + 1), p, Or.inr ⟨u, [(.w4, k')], .z, d, d', rest, hX, by simp [pushW4R], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4] at hwr ⊢; omega
        | o =>
          refine ⟨rd, wr + 4 * (k' + 1), p, Or.inr ⟨u, [(.w4, k')], .o, d, d', rest, hX, by simp [pushW4R], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4] at hwr ⊢; omega
        | w2 =>
          refine ⟨rd, wr + 4 * (k' + 1), p, Or.inr ⟨u, [(.w4, k')], .w2, d, d', rest, hX, by simp [pushW4R], hst, hrd, ?_, hp⟩,
            Nat.le_refl _, Nat.le_refl _, id⟩
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4] at hwr ⊢; omega
        | w4 =>
          set d'' := d' + k' + 1
          set rd' := guardedStackBitLen specR u + (d - d'') * specR.stride .w4 * (specR.word .w4).length
          set wr' := guardedStackBitLen specR [] + (d'' - d) * specR.stride .w4 * (specR.word .w4).length
          set p' := decide (d'' < d ∧ 2 ≤ d)
          refine ⟨rd', wr', p', Or.inr ⟨u, [], .w4, d, d'', rest, hX, by simp [pushW4R, d''], by decide, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
          · simp only [rd', hrd, strideR_eq, body_lenR_w4]; omega
          · simp only [wr', hwr, guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w4]; omega
          · intro hp'; simp only [p', decide_eq_true_eq] at hp'
            rw [hp]; exact decide_eq_true ⟨by omega, hp'.2⟩
      | cons f vrest =>
        have hp_app : pushW4R (k' + 1) ((f :: vrest) ++ (t, d') :: rest) =
            pushW4R (k' + 1) (f :: vrest) ++ (t, d') :: rest := by
          rcases f with ⟨t₀, d₀⟩; cases t₀ <;> rfl
        rw [hY, hp_app]
        refine ⟨rd, wr + 4 * (k' + 1), p, Or.inr ⟨u, pushW4R (k' + 1) (f :: vrest), t, d, d', rest, hX, rfl, hst, hrd, ?_, hp⟩,
          Nat.le_refl _, Nat.le_refl _, id⟩
        rw [bitLenR_pushW4R, hwr]; omega

private theorem half_pushZL (k : ℕ) (L : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL L (pushZL k L) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ k + 4 ∧ (p = true → L ≠ [] ∧ k ≠ 0) := by
  cases k with
  | zero => exact ⟨0, 0, false, half_id specL L, by omega, by omega, by intro h; cases h⟩
  | succ k' =>
    cases L with
    | nil => exact ⟨0, 0, false, half_id specL [], by omega, by omega, by intro h; cases h⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z =>
        refine ⟨0, k' + 1, false,
          Or.inr ⟨[], [], .z, d, d + k' + 1, rest, rfl, by simp [pushZL], by decide,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_z]; omega,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_z]; omega,
            decide_grow_false d k'⟩,
          by omega, by omega, by intro h; cases h⟩
      | w =>
        cases d with
        | zero =>
          have h1 := half_pushOL_direct 3 rest
          have h2 := half_drop_head_cons specL h1 (.w, 0)
          have h3 := half_prepend_cons specL h2 (.z, k' + 1)
          refine ⟨4, k' + 5, false, ?_, by omega, by omega, by intro h; cases h⟩
          simpa [pushZL, peelL, recBitLenL_w, recBitLenL_z] using h3
        | succ d' =>
          have h1 : HalfUpdate specL ((.w, d' + 1) :: rest) ((.o, 2) :: (.w, d') :: rest)
              4 3 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
            Or.inr ⟨[], [(.o, 2)], .w, d' + 1, d', rest, rfl, rfl, by decide,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_w]; omega,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o, strideL_eq, body_lenL_w]; omega, rfl⟩
          have h2 := half_prepend_cons specL h1 (.z, k' + 1)
          refine ⟨4, k' + 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega,
            fun _ => ⟨by simp, by omega⟩⟩
          have heq : pushZL (k' + 1) ((.w, d' + 1) :: rest) = (.z, k' + 1) :: (.o, 2) :: (.w, d') :: rest := rfl
          rw [heq]
          have h2' : HalfUpdate specL ((.w, d' + 1) :: rest)
              ((.z, k' + 1) :: (.o, 2) :: (.w, d') :: rest) 4 (k' + 5)
              (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) := by
            have hz : guardedFrameBitLen specL (.z, k' + 1) + 3 = k' + 5 := by
              rw [recBitLenL_z]
            rwa [hz] at h2
          exact h2'
      | o =>
        cases k' with
        | zero =>
          match d with
          | 0 =>
            exact ⟨0, 1, false, Or.inl ⟨[], [(.z, 0)], (.o, 0) :: rest, rfl, by simp [pushZL], rfl,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z], rfl⟩,
              by omega, by omega, by intro h; cases h⟩
          | 1 =>
            exact ⟨0, 1, false, Or.inl ⟨[], [(.z, 0)], (.o, 1) :: rest, rfl, by simp [pushZL], rfl,
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z], rfl⟩,
              by omega, by omega, by intro h; cases h⟩
          | 2 =>
            have h1 := half_drop_head_cons specL (half_id specL rest) (.o, 2)
            rcases half_pushWL_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, hp⟩
            refine ⟨rd', wr', p', ?_, ?_, ?_, fun h => by have := hp h; cases this⟩
            · simpa [pushZL] using hc
            · simp [recBitLenL_o] at hrd; omega
            · omega
          | d' + 3 =>
            have h1 : HalfUpdate specL ((.o, d' + 3) :: rest) ((.w, 0) :: (.o, d') :: rest)
                3 4 true :=
              Or.inr ⟨[], [(.w, 0)], .o, d' + 3, d', rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_o]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w, strideL_eq, body_lenL_o]; omega,
                by rw [eq_comm, decide_eq_true_iff]; omega⟩
            exact ⟨3, 4, true, by simpa [pushZL, pushWL] using h1, by omega, by omega,
              fun _ => ⟨by simp, by omega⟩⟩
        | succ m =>
          exact ⟨0, m + 2, false, Or.inl ⟨[], [(.z, m + 1)], (.o, d) :: rest, rfl, by simp [pushZL], rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z], rfl⟩,
            by omega, by omega, by intro h; cases h⟩

private theorem half_pushZL1_pushOL1 (L : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL L (pushZL 1 (pushOL 1 L)) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 6 ∧ guardedStackBitLen specL L < guardedStackBitLen specL (pushZL 1 (pushOL 1 L)) := by
  have hlen : guardedStackBitLen specL L < guardedStackBitLen specL (pushZL 1 (pushOL 1 L)) := by
    rw [bitLenL_pushZL_ne 1 (pushOL_ne_nil 0 L), bitLenL_pushOL]; omega
  cases L with
  | nil =>
    exact ⟨0, 2, false, Or.inl ⟨[], [(.z, 0), (.o, 0)], [], rfl, by simp [pushOL, pushZL], rfl,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o], rfl⟩,
      by omega, by omega, hlen⟩
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | z =>
      exact ⟨0, 2, false, Or.inl ⟨[], [(.z, 0), (.o, 0)], (.z, d) :: rest, rfl, by simp [pushOL, pushZL], rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o], rfl⟩,
        by omega, by omega, hlen⟩
    | w =>
      exact ⟨0, 2, false, Or.inl ⟨[], [(.z, 0), (.o, 0)], (.w, d) :: rest, rfl, by simp [pushOL, pushZL], rfl,
        by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o], rfl⟩,
        by omega, by omega, hlen⟩
    | o =>
      match d with
      | 0 =>
        refine ⟨0, 2, false, Or.inr ⟨[], [(.z, 0)], .o, 0, 1, rest, rfl, by simp [pushOL, pushZL], by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_o],
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, strideL_eq, body_lenL_o],
          by decide⟩,
          by omega, by omega, hlen⟩
      | 1 =>
        have h1 := half_drop_head_cons specL (half_id specL rest) (.o, 1)
        rcases half_pushWL_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, _⟩
        refine ⟨rd', wr', p', ?_, ?_, ?_, hlen⟩
        · simpa [pushOL, pushZL] using hc
        · simp [recBitLenL_o] at hrd; omega
        · omega
      | d' + 2 =>
        have h1 : HalfUpdate specL ((.o, d' + 2) :: rest) ((.w, 0) :: (.o, d') :: rest)
            2 4 true :=
          Or.inr ⟨[], [(.w, 0)], .o, d' + 2, d', rest, rfl, rfl, by decide,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_o]; omega,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w, strideL_eq, body_lenL_o]; omega,
            by rw [eq_comm, decide_eq_true_iff]; omega⟩
        have heq : pushZL 1 (pushOL 1 ((.o, d' + 2) :: rest)) = (.w, 0) :: (.o, d') :: rest := by
          simp [pushOL, pushZL, pushWL]
        exact ⟨2, 4, true, by rw [heq]; exact h1, by omega, by omega, hlen⟩

private theorem half_pushZR_z_grow (k' d : ℕ) (rest : List (TokR × ℕ))
    (heq : pushZR (k' + 1) ((.z, d) :: rest) = (.z, d + k' + 1) :: rest) :
    ∃ rd wr p, HalfUpdate specR ((.z, d) :: rest) (pushZR (k' + 1) ((.z, d) :: rest)) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ (k' + 1) + 4 ∧ (p = true → ((.z, d) :: rest) ≠ [] ∧ k' + 1 ≠ 0) :=
  ⟨0, k' + 1, false,
    Or.inr ⟨[], [], .z, d, d + k' + 1, rest, rfl, by rw [heq]; rfl, by decide,
      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_z]; omega,
      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_z]; omega,
      decide_grow_false d k'⟩,
    by omega, by omega, by intro h; cases h⟩

private theorem half_pushZR (k : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR R (pushZR k R) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ k + 4 ∧ (p = true → R ≠ [] ∧ k ≠ 0) := by
  cases k with
  | zero => exact ⟨0, 0, false, half_id specR R, by omega, by omega, by intro h; cases h⟩
  | succ k' =>
    cases R with
    | nil => exact ⟨0, 0, false, half_id specR [], by omega, by omega, by intro h; cases h⟩
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o =>
        match k' with
        | 0 =>
          cases d with
          | zero =>
            have h1 := half_drop_head_cons specR (half_id specR rest) (.o, 0)
            rcases half_pushW2R_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, hp⟩
            exact ⟨rd', wr', p', by simpa [pushZR, peelR] using hc,
              by simp [recBitLenR_o] at hrd; omega, by omega, fun h => by have := hp h; cases this⟩
          | succ d' =>
            have h1 : HalfUpdate specR ((.o, d' + 1) :: rest) ((.w2, 0) :: (.o, d') :: rest)
                1 2 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
              Or.inr ⟨[], [(.w2, 0)], .o, d' + 1, d', rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_o]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, strideR_eq, body_lenR_o]; omega, rfl⟩
            exact ⟨1, 2, _, by simpa [pushZR, peelR, pushW2R] using h1,
              by omega, by omega, fun _ => ⟨by simp, by omega⟩⟩
        | 2 =>
          cases d with
          | zero =>
            have h1 := half_drop_head_cons specR (half_id specR rest) (.o, 0)
            rcases half_pushW4R_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, hp⟩
            exact ⟨rd', wr', p', by simpa [pushZR, peelR] using hc,
              by simp [recBitLenR_o] at hrd; omega, by omega, fun h => by have := hp h; cases this⟩
          | succ d' =>
            have h1 : HalfUpdate specR ((.o, d' + 1) :: rest) ((.w4, 0) :: (.o, d') :: rest)
                1 4 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
              Or.inr ⟨[], [(.w4, 0)], .o, d' + 1, d', rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_o]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4, strideR_eq, body_lenR_o]; omega, rfl⟩
            exact ⟨1, 4, _, by simpa [pushZR, peelR, pushW4R] using h1,
              by omega, by omega, fun _ => ⟨by simp, by omega⟩⟩
        | 1 =>
          exact ⟨0, 2, false, Or.inl ⟨[], [(.z, 1)], (.o, d) :: rest, rfl, by simp [pushZR], rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z], rfl⟩,
            by omega, by omega, by intro h; cases h⟩
        | m + 3 =>
          exact ⟨0, m + 4, false, Or.inl ⟨[], [(.z, m + 3)], (.o, d) :: rest, rfl, by simp [pushZR], rfl,
            by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z], rfl⟩,
            by omega, by omega, by intro h; cases h⟩
      | z =>
        cases k' with
        | zero =>
          match d with
          | 1 =>
            cases rest with
            | nil => exact half_pushZR_z_grow 0 1 [] (by simp [pushZR])
            | cons f₂ rest₂ =>
              rcases f₂ with ⟨t₂, d₂⟩
              cases t₂ with
              | o =>
                cases d₂ with
                | zero =>
                  have h1 := half_drop_head_cons specR (half_drop_head_cons specR (half_id specR rest₂) (.o, 0)) (.z, 1)
                  rcases half_pushW4R_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, hp⟩
                  exact ⟨rd', wr', p', by simpa [pushZR, peelR] using hc,
                    by simp [recBitLenR_z, recBitLenR_o] at hrd; omega, by omega,
                    fun h => by have := hp h; cases this⟩
                | succ d₂' =>
                  have h1 : HalfUpdate specR ((.z, 1) :: (.o, d₂' + 1) :: rest₂)
                      ((.w4, 0) :: (.o, d₂') :: rest₂)
                      3 4 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) :=
                    Or.inr ⟨[(.z, 1)], [(.w4, 0)], .o, d₂' + 1, d₂', rest₂, rfl, rfl, by decide,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, strideR_eq, body_lenR_o]; omega,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4, strideR_eq, body_lenR_o]; omega, rfl⟩
                  exact ⟨3, 4, _, by simpa [pushZR, peelR, pushW4R] using h1,
                    by omega, by omega, fun _ => ⟨by simp, by omega⟩⟩
              | z => exact half_pushZR_z_grow 0 1 ((.z, d₂) :: rest₂) (by simp [pushZR])
              | w2 => exact half_pushZR_z_grow 0 1 ((.w2, d₂) :: rest₂) (by simp [pushZR])
              | w4 => exact half_pushZR_z_grow 0 1 ((.w4, d₂) :: rest₂) (by simp [pushZR])
          | 0 => exact half_pushZR_z_grow 0 0 rest (by simp [pushZR])
          | d' + 2 => exact half_pushZR_z_grow 0 (d' + 2) rest (by simp [pushZR])
        | succ m => exact half_pushZR_z_grow (m + 1) d rest (by simp [pushZR])
      | w2 =>
        match k' with
        | 1 =>
          cases d with
          | zero =>
            have h1 := half_drop_head_cons specR (half_id specR rest) (.w2, 0)
            rcases half_pushW4R_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, hp⟩
            exact ⟨rd', wr', p', by simpa [pushZR, peelR] using hc,
              by simp [recBitLenR_w2] at hrd; omega, by omega, fun h => by have := hp h; cases this⟩
          | succ d' =>
            have h1 : HalfUpdate specR ((.w2, d' + 1) :: rest) ((.w4, 0) :: (.w2, d') :: rest)
                2 4 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
              Or.inr ⟨[], [(.w4, 0)], .w2, d' + 1, d', rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w2]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4, strideR_eq, body_lenR_w2]; omega, rfl⟩
            exact ⟨2, 4, _, by simpa [pushZR, peelR, pushW4R] using h1,
              by omega, by omega, fun _ => ⟨by simp, by omega⟩⟩
        | 0 =>
          cases d with
          | zero =>
            have h1 := half_drop_head_cons specR (half_pushOR_direct 1 rest) (.w2, 0)
            have h2 := half_prepend_cons specR h1 (.z, 1)
            refine ⟨2, 3, false, ?_, by omega, by omega, by intro h; cases h⟩
            simpa [pushZR, peelR, recBitLenR_w2, recBitLenR_z] using h2
          | succ d' =>
            have h1 : HalfUpdate specR ((.w2, d' + 1) :: rest) ((.o, 0) :: (.w2, d') :: rest)
                2 1 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
              Or.inr ⟨[], [(.o, 0)], .w2, d' + 1, d', rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w2]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o, strideR_eq, body_lenR_w2]; omega, rfl⟩
            have h2 := half_prepend_cons specR h1 (.z, 1)
            refine ⟨2, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega, fun _ => ⟨by simp, by omega⟩⟩
            have heq : pushZR 1 ((.w2, d' + 1) :: rest) = (.z, 1) :: (.o, 0) :: (.w2, d') :: rest := by
              simp [pushZR, peelR, pushOR]
            rw [heq]; simpa [recBitLenR_z] using h2
        | m + 2 =>
          cases d with
          | zero =>
            have h1 := half_drop_head_cons specR (half_pushOR_direct 1 rest) (.w2, 0)
            have h2 := half_prepend_cons specR h1 (.z, m + 3)
            refine ⟨2, m + 5, false, ?_, by omega, by omega, by intro h; cases h⟩
            have hz : guardedFrameBitLen specR (.z, m + 3) + 1 = m + 5 := by rw [recBitLenR_z]
            have hw : guardedFrameBitLen specR (.w2, 0) + 0 = 2 := by rw [recBitLenR_w2]
            rw [hz, hw] at h2
            simpa [pushZR, peelR] using h2
          | succ d' =>
            have h1 : HalfUpdate specR ((.w2, d' + 1) :: rest) ((.o, 0) :: (.w2, d') :: rest)
                2 1 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
              Or.inr ⟨[], [(.o, 0)], .w2, d' + 1, d', rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w2]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o, strideR_eq, body_lenR_w2]; omega, rfl⟩
            have h2 := half_prepend_cons specR h1 (.z, m + 3)
            refine ⟨2, m + 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega, fun _ => ⟨by simp, by omega⟩⟩
            have heq : pushZR (m + 3) ((.w2, d' + 1) :: rest) = (.z, m + 3) :: (.o, 0) :: (.w2, d') :: rest := by
              simp [pushZR, peelR, pushOR]
            have hz : guardedFrameBitLen specR (.z, m + 3) + 1 = m + 5 := by rw [recBitLenR_z]
            rw [heq]; rwa [hz] at h2
      | w4 =>
        cases d with
        | zero =>
          have h1 := half_drop_head_cons specR (half_pushOR_direct 1 rest) (.w4, 0)
          have h2 := half_prepend_cons specR h1 (.z, k' + 3)
          refine ⟨4, k' + 5, false, ?_, by omega, by omega, by intro h; cases h⟩
          have hz : guardedFrameBitLen specR (.z, k' + 3) + 1 = k' + 5 := by rw [recBitLenR_z]
          have hw : guardedFrameBitLen specR (.w4, 0) + 0 = 4 := by rw [recBitLenR_w4]
          rw [hz, hw] at h2
          simpa [pushZR, peelR] using h2
        | succ d' =>
          have h1 : HalfUpdate specR ((.w4, d' + 1) :: rest) ((.o, 0) :: (.w4, d') :: rest)
              4 1 (decide (d' < d' + 1 ∧ 2 ≤ d' + 1)) :=
            Or.inr ⟨[], [(.o, 0)], .w4, d' + 1, d', rest, rfl, rfl, by decide,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w4]; omega,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o, strideR_eq, body_lenR_w4]; omega, rfl⟩
          have h2 := half_prepend_cons specR h1 (.z, k' + 3)
          refine ⟨4, k' + 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega, fun _ => ⟨by simp, by omega⟩⟩
          have heq : pushZR (k' + 1) ((.w4, d' + 1) :: rest) = (.z, k' + 3) :: (.o, 0) :: (.w4, d') :: rest := rfl
          have hz : guardedFrameBitLen specR (.z, k' + 3) + 1 = k' + 5 := by rw [recBitLenR_z]
          rw [heq]; rwa [hz] at h2

private theorem half_peelL (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd p, HalfUpdate specL ((t, d) :: rest) (peelL t d rest) rd 0 p ∧
      rd = (specL.word t).length := by
  cases d with
  | zero =>
    refine ⟨(specL.word t).length, false, Or.inl ⟨[(t, 0)], [], rest, rfl, rfl, ?_, rfl, rfl⟩, rfl⟩
    cases t
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, body_lenL_z]
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o, body_lenL_o]
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w, body_lenL_w]
  | succ d' =>
    refine ⟨(specL.word t).length, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
      Or.inr ⟨[], [], t, d' + 1, d', rest, rfl, rfl, by cases t <;> decide, ?_, ?_, rfl⟩, rfl⟩
    · have hs : d' + 1 - d' = 1 := by omega
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, hs, Nat.mul_one, Nat.one_mul, Nat.zero_add]
    · have hs : d' - (d' + 1) = 0 := by omega
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, hs, Nat.zero_mul, Nat.zero_add]

private theorem half_peelR (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd p, HalfUpdate specR ((t, d) :: rest) (peelR t d rest) rd 0 p ∧
      rd = (specR.word t).length := by
  cases d with
  | zero =>
    refine ⟨(specR.word t).length, false, Or.inl ⟨[(t, 0)], [], rest, rfl, rfl, ?_, rfl, rfl⟩, rfl⟩
    cases t
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, body_lenR_z]
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o, body_lenR_o]
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, body_lenR_w2]
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4, body_lenR_w4]
  | succ d' =>
    refine ⟨(specR.word t).length, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
      Or.inr ⟨[], [], t, d' + 1, d', rest, rfl, rfl, by cases t <;> decide, ?_, ?_, rfl⟩, rfl⟩
    · have hs : d' + 1 - d' = 1 := by omega
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, hs, Nat.mul_one, Nat.one_mul, Nat.zero_add]
    · have hs : d' - (d' + 1) = 0 := by omega
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, hs, Nat.zero_mul, Nat.zero_add]

-- Helper: `(.z, d) :: rest ↦ pushOL 1 (pushZL d rest)` has `rd ≤ 6, wr ≤ 6`!
private theorem half_L_z_to_o_z (d : ℕ) (rest : List (TokL × ℕ)) (hv : validL ((.z, d) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specL ((.z, d) :: rest) (pushOL 1 (pushZL d rest)) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 6 := by
  rcases validL_z_next hv with ⟨d₂, rest₂, rfl, _⟩
  cases d with
  | zero =>
    have h1 := half_drop_head_cons specL (half_pushOL_direct 1 ((.o, d₂) :: rest₂)) (.z, 0)
    exact ⟨1, 1, false, by simpa [pushZL, recBitLenL_z] using h1, by omega, by omega⟩
  | succ d' =>
    cases d' with
    | zero =>
      rcases half_pushZL 1 ((.o, d₂) :: rest₂) with ⟨rd1, wr1, p1, h1, hrd1, hwr1, _⟩
      have h2 := half_drop_head_cons specL h1 (.z, 1)
      rcases half_pushOL_comp 1 h2 with ⟨rd2, wr2, p2, h3, hrd2, hwr2, _⟩
      exact ⟨rd2, wr2, p2, h3, by rw [recBitLenL_z] at hrd2; omega, by omega⟩
    | succ d'' =>
      have h1 : HalfUpdate specL ((.z, d'' + 2) :: (.o, d₂) :: rest₂)
          ((.o, 0) :: (.z, d'' + 1) :: (.o, d₂) :: rest₂)
          1 1 (decide (d'' + 1 < d'' + 2 ∧ 2 ≤ d'' + 2)) :=
        Or.inr ⟨[], [(.o, 0)], .z, d'' + 2, d'' + 1, (.o, d₂) :: rest₂, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_z]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o, strideL_eq, body_lenL_z]; omega, rfl⟩
      exact ⟨1, 1, _, by simpa [pushZL, pushOL] using h1, by omega, by omega⟩

private theorem half_L_z_dec2 (d : ℕ) (rest : List (TokL × ℕ)) (hv : validL ((.z, d + 1) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specL ((.z, d + 1) :: rest) (pushOL 1 (pushZL d rest)) rd wr p ∧
      rd ≤ 7 ∧ wr ≤ 6 := by
  rcases validL_z_next hv with ⟨d₂, rest₂, rfl, _⟩
  cases d with
  | zero =>
    have h1 := half_drop_head_cons specL (half_pushOL_direct 1 ((.o, d₂) :: rest₂)) (.z, 1)
    exact ⟨2, 1, false, by simpa [pushZL, recBitLenL_z] using h1, by omega, by omega⟩
  | succ d' =>
    cases d' with
    | zero =>
      rcases half_pushZL 1 ((.o, d₂) :: rest₂) with ⟨rd1, wr1, p1, h1, hrd1, hwr1, _⟩
      have h2 := half_drop_head_cons specL h1 (.z, 2)
      rcases half_pushOL_comp 1 h2 with ⟨rd2, wr2, p2, h3, hrd2, hwr2, _⟩
      exact ⟨rd2, wr2, p2, h3, by rw [recBitLenL_z] at hrd2; omega, by omega⟩
    | succ d'' =>
      have h1 : HalfUpdate specL ((.z, d'' + 3) :: (.o, d₂) :: rest₂)
          ((.o, 0) :: (.z, d'' + 1) :: (.o, d₂) :: rest₂)
          2 1 (decide (d'' + 1 < d'' + 3 ∧ 2 ≤ d'' + 3)) :=
        Or.inr ⟨[], [(.o, 0)], .z, d'' + 3, d'' + 1, (.o, d₂) :: rest₂, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_z]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o, strideL_eq, body_lenL_z]; omega, rfl⟩
      exact ⟨2, 1, _, by simpa [pushZL, pushOL] using h1, by omega, by omega⟩

private theorem half_R_z_dec (k d : ℕ) (rest : List (TokR × ℕ))
    (hk : k ≤ d) (hsub : d - k ≤ 3) (hv : validR ((.z, d) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specR ((.z, d) :: rest) (pushZR k rest) rd wr p ∧
      rd ≤ 8 ∧ wr ≤ 6 := by
  rcases validR_z_next hv with ⟨_, _, d₂, rest₂, rfl⟩
  match k with
  | 0 =>
    refine ⟨d + 1, 0, false, Or.inl ⟨[(.z, d)], [], (.o, d₂) :: rest₂, rfl, rfl, ?_, rfl, rfl⟩,
      by omega, by omega⟩
    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]
  | 1 =>
    cases d₂ with
    | zero =>
      have h1 := half_drop_head_cons specR (half_drop_head_cons specR (half_id specR rest₂) (.o, 0)) (.z, d)
      rcases half_pushW2R_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, _⟩
      exact ⟨rd', wr', p', by simpa [pushZR, peelR] using hc,
        by simp [recBitLenR_z, recBitLenR_o] at hrd; omega, by omega⟩
    | succ d₂' =>
      have h1 : HalfUpdate specR ((.z, d) :: (.o, d₂' + 1) :: rest₂)
          ((.w2, 0) :: (.o, d₂') :: rest₂)
          (d + 2) 2 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) :=
        Or.inr ⟨[(.z, d)], [(.w2, 0)], .o, d₂' + 1, d₂', rest₂, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, strideR_eq, body_lenR_o]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, strideR_eq, body_lenR_o]; omega, rfl⟩
      exact ⟨d + 2, 2, decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1),
        by simpa [pushZR, peelR, pushW2R] using h1, by omega, by omega⟩
  | 3 =>
    cases d₂ with
    | zero =>
      have h1 := half_drop_head_cons specR (half_drop_head_cons specR (half_id specR rest₂) (.o, 0)) (.z, d)
      rcases half_pushW4R_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, _⟩
      exact ⟨rd', wr', p', by simpa [pushZR, peelR] using hc,
        by simp [recBitLenR_z, recBitLenR_o] at hrd; omega, by omega⟩
    | succ d₂' =>
      have h1 : HalfUpdate specR ((.z, d) :: (.o, d₂' + 1) :: rest₂)
          ((.w4, 0) :: (.o, d₂') :: rest₂)
          (d + 2) 4 (decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1)) :=
        Or.inr ⟨[(.z, d)], [(.w4, 0)], .o, d₂' + 1, d₂', rest₂, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, strideR_eq, body_lenR_o]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w4, strideR_eq, body_lenR_o]; omega, rfl⟩
      exact ⟨d + 2, 4, decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1),
        by simpa [pushZR, peelR, pushW4R] using h1, by omega, by omega⟩
  | 2 =>
    have h1 : HalfUpdate specR ((.z, d) :: (.o, d₂) :: rest₂)
        ((.z, 1) :: (.o, d₂) :: rest₂)
        (d - 1) 0 (decide (1 < d ∧ 2 ≤ d)) :=
      Or.inr ⟨[], [], .z, d, 1, (.o, d₂) :: rest₂, rfl, rfl, by decide,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_z]; omega,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_z]; omega, rfl⟩
    exact ⟨d - 1, 0, _, by simpa [pushZR] using h1, by omega, by omega⟩
  | m + 4 =>
    have h1 : HalfUpdate specR ((.z, d) :: (.o, d₂) :: rest₂)
        ((.z, m + 3) :: (.o, d₂) :: rest₂)
        (d - (m + 3)) 0 (decide (m + 3 < d ∧ 2 ≤ d)) :=
      Or.inr ⟨[], [], .z, d, m + 3, (.o, d₂) :: rest₂, rfl, rfl, by decide,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_z]; omega,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_z]; omega, rfl⟩
    exact ⟨d - (m + 3), 0, _, by simpa [pushZR] using h1, by omega, by omega⟩

private theorem half_push1_nil {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (a : Tok × ℕ) {wr : ℕ} (hwr : guardedFrameBitLen spec a = wr) :
    HalfUpdate spec [] [a] 0 wr false :=
  Or.inl ⟨[], [a], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hwr], rfl⟩

private theorem half_drop1 {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (a : Tok × ℕ) (rest : List (Tok × ℕ)) {rd : ℕ} (hrd : guardedFrameBitLen spec a = rd) :
    HalfUpdate spec (a :: rest) rest rd 0 false :=
  Or.inl ⟨[a], [], rest, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hrd], rfl, rfl⟩

private theorem half_drop2 {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (a b : Tok × ℕ) (rest : List (Tok × ℕ)) {rd : ℕ}
    (hrd : guardedFrameBitLen spec a + guardedFrameBitLen spec b = rd) :
    HalfUpdate spec (a :: b :: rest) rest rd 0 false :=
  Or.inl ⟨[a, b], [], rest, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, hrd], rfl, rfl⟩

-- Unified `pack_sound` assemblers (automatic DFA validity via `multiStep_preserves_dirInv`!)


private def mCushR : StackMode → ℕ
  | .mBR1 => 1
  | _ => 0

private theorem effCushionL_eq (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = 0 := by
  cases m <;> cases L <;> rfl

private theorem effCushionR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = mCushR m := by
  cases m <;> cases R <;> rfl

private theorem pack_sound_same {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k : ℕ} (hk : 1 ≤ k) (hm : modeIsRight m = modeIsRight m')
    (hvs : evalOneSidedValid guardSpec ⟨m, L, R⟩ = true)
    (hhR' : headOkR m' ((R'.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hvL' : validL L' = true) (hvR' : validR R' = true)
    (hms : multiStep target_tm (evalStackCfg ⟨m, L, R⟩) k = some (evalStackCfg ⟨m', L', R'⟩))
    (hdir : GSFinalStepDir target_tm (evalStackCfg ⟨m, L, R⟩) k
      (if modeIsRight m' then Dir.right else Dir.left))
    (hJBLU : UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      0 (mCushR m) 0 (mCushR m') L L' R R' k) :
    evalOneSidedValid guardSpec ⟨m', L', R'⟩ = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
        (gsEffCushionLen specL (modePfxL m) L)
        (gsEffCushionLen specR (modePfxR m) R)
        (gsEffCushionLen specL (modePfxL m') L')
        (gsEffCushionLen specR (modePfxR m') R')
        L L' R R' n ∧
      (modeIsRight m = true → modeIsRight m' = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨m, L, R⟩) n Dir.left) ∧
      (modeIsRight m = false → modeIsRight m' = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨m, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨m, L, R⟩) [target_tm]⊢^{n} evalStackCfg ⟨m', L', R'⟩) := by
  have hinv : dirInv (modeIsRight m) (evalStackCfg ⟨m, L, R⟩) :=
    (dirInv_evalCfg ⟨m, L, R⟩).mpr ((evalValid_iff ⟨m, L, R⟩).mp hvs).2.2.2
  have hinv' := multiStep_preserves_dirInv hk hinv hms (modeIsRight m') hdir
  have hdfa' := (dirInv_evalCfg ⟨m', L', R'⟩).mp hinv'
  refine ⟨(evalValid_iff ⟨m', L', R'⟩).mpr ⟨hhR', hvL', hvR', hdfa'⟩, k, ?_, ?_, ?_, hms⟩
  · rw [effCushionL_eq m L, effCushionR_eq m R, effCushionL_eq m' L', effCushionR_eq m' R']
    exact hJBLU
  · intro h1 h2; rw [hm, h2] at h1; exact Bool.noConfusion h1
  · intro h1 h2; rw [hm, h2] at h1; exact Bool.noConfusion h1

private theorem pack_sound_flip {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k : ℕ} (hk : 1 ≤ k)
    (hvs : evalOneSidedValid guardSpec ⟨m, L, R⟩ = true)
    (hhR' : headOkR m' ((R'.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true)
    (hvL' : validL L' = true) (hvR' : validR R' = true)
    (hms : multiStep target_tm (evalStackCfg ⟨m, L, R⟩) k = some (evalStackCfg ⟨m', L', R'⟩))
    (hdir : GSFinalStepDir target_tm (evalStackCfg ⟨m, L, R⟩) k
      (if modeIsRight m' then Dir.right else Dir.left))
    (hJBLU : UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      0 (mCushR m) 0 (mCushR m') L L' R R' k) :
    evalOneSidedValid guardSpec ⟨m', L', R'⟩ = true ∧
    ∃ n,
      UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
        (gsEffCushionLen specL (modePfxL m) L)
        (gsEffCushionLen specR (modePfxR m) R)
        (gsEffCushionLen specL (modePfxL m') L')
        (gsEffCushionLen specR (modePfxR m') R')
        L L' R R' n ∧
      (modeIsRight m = true → modeIsRight m' = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨m, L, R⟩) n Dir.left) ∧
      (modeIsRight m = false → modeIsRight m' = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨m, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨m, L, R⟩) [target_tm]⊢^{n} evalStackCfg ⟨m', L', R'⟩) := by
  have hinv : dirInv (modeIsRight m) (evalStackCfg ⟨m, L, R⟩) :=
    (dirInv_evalCfg ⟨m, L, R⟩).mpr ((evalValid_iff ⟨m, L, R⟩).mp hvs).2.2.2
  have hinv' := multiStep_preserves_dirInv hk hinv hms (modeIsRight m') hdir
  have hdfa' := (dirInv_evalCfg ⟨m', L', R'⟩).mp hinv'
  refine ⟨(evalValid_iff ⟨m', L', R'⟩).mpr ⟨hhR', hvL', hvR', hdfa'⟩, k, ?_, ?_, ?_, hms⟩
  · rw [effCushionL_eq m L, effCushionR_eq m R, effCushionL_eq m' L', effCushionR_eq m' R']
    exact hJBLU
  · intro _ h2; simpa [h2] using hdir
  · intro _ h2; simpa [h2] using hdir

private theorem mk_jblu_sameL {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {k rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hk : 1 ≤ k)
    (hL : HalfUpdate specL L L' rdL wrL false)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hRmono : R' = [] ∨ guardedStackBitLen specR R ≤ guardedStackBitLen specR R')
    (hpR : pR = true → guardedStackBitLen specR R < guardedStackBitLen specR R') :
    UnifiedJBLU specL specR false false 0 0 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, false, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · intro h; exact Bool.noConfusion h.1.1
  · intro _; exact ⟨by simpa using hRmono, rfl⟩
  · intro h; exact Bool.noConfusion h
  · intro h; left; simpa using hpR h

private theorem mk_jblu_sameR {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {cR cR' k rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hk : 1 ≤ k)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hLmono : L' = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL L')
    (hpL : pL = true → guardedStackBitLen specL L < guardedStackBitLen specL L') :
    UnifiedJBLU specL specR true true 0 cR 0 cR' L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, pL, false, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · intro h; exact Bool.noConfusion h.2.1
  · intro _; exact ⟨by simpa using hLmono, rfl⟩
  · intro h; left; simpa using hpL h
  · intro h; exact Bool.noConfusion h

private theorem mk_jblu_flipLR {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {cR' k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hk : 1 ≤ k)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpR : pR = true → guardedStackBitLen specR R < cR' + guardedStackBitLen specR R')
    (hpL : pL = true → guardedStackBitLen specL L < guardedStackBitLen specL L' ∨
      guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R') :
    UnifiedJBLU specL specR false true 0 0 0 cR' L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, hpR_t, hngR⟩; exact hngR (by have := hpR hpR_t; omega)
  · intro h; exact Bool.noConfusion h
  · intro h; rcases hpL h with hg | htot
    · left; omega
    · right; exact ⟨rfl, rfl, by omega⟩
  · intro h; left; have := hpR h; omega

private theorem mk_jblu_flipRL {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {cR k rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hk : 1 ≤ k)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ k + 16) (hwr : wrL + wrR ≤ k + 16)
    (hpL : pL = true → guardedStackBitLen specL L < guardedStackBitLen specL L')
    (hpR : pR = true → cR + guardedStackBitLen specR R < guardedStackBitLen specR R' ∨
      cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R') :
    UnifiedJBLU specL specR true false 0 cR 0 0 L L' R R' k := by
  refine ⟨hk, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨hpL_t, hngL⟩, _⟩; exact hngL (by have := hpL hpL_t; omega)
  · intro h; exact Bool.noConfusion h
  · intro h; left; have := hpL h; omega
  · intro h; rcases hpR h with hg | htot
    · left; omega
    · right; exact ⟨rfl, rfl, by omega⟩

-- ============================================================================
-- Section 6: Raw TM Step Lemmas & Inductive Multi-Step Sweeps
-- ============================================================================

private theorem step_A0 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 0, ⟨0, l, r⟩⟩) = some (⟨some 1, ⟨r.head, ListBlank.cons (1 : Fin 2) l, r.tail⟩⟩) := rfl
private theorem step_A1 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 0, ⟨1, l, r⟩⟩) = some (⟨some 4, ⟨l.head, l.tail, ListBlank.cons (0 : Fin 2) r⟩⟩) := rfl
private theorem step_B0 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 1, ⟨0, l, r⟩⟩) = some (⟨some 2, ⟨l.head, l.tail, ListBlank.cons (0 : Fin 2) r⟩⟩) := rfl
private theorem step_B1 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 1, ⟨1, l, r⟩⟩) = some (⟨some 5, ⟨r.head, ListBlank.cons (0 : Fin 2) l, r.tail⟩⟩) := rfl
private theorem step_C0 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 2, ⟨0, l, r⟩⟩) = some (⟨some 3, ⟨l.head, l.tail, ListBlank.cons (1 : Fin 2) r⟩⟩) := rfl
private theorem step_C1 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 2, ⟨1, l, r⟩⟩) = some (⟨some 2, ⟨l.head, l.tail, ListBlank.cons (1 : Fin 2) r⟩⟩) := rfl
private theorem step_D0 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 3, ⟨0, l, r⟩⟩) = some (⟨some 0, ⟨r.head, ListBlank.cons (1 : Fin 2) l, r.tail⟩⟩) := rfl
private theorem step_D1 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 3, ⟨1, l, r⟩⟩) = some (⟨some 3, ⟨r.head, ListBlank.cons (0 : Fin 2) l, r.tail⟩⟩) := rfl
private theorem step_E0 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 4, ⟨0, l, r⟩⟩) = some (⟨some 0, ⟨l.head, l.tail, ListBlank.cons (0 : Fin 2) r⟩⟩) := rfl
private theorem step_E1 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 4, ⟨1, l, r⟩⟩) = some (⟨some 0, ⟨l.head, l.tail, ListBlank.cons (1 : Fin 2) r⟩⟩) := rfl
private theorem step_F0 (l r : ListBlank (Fin 2)) :
    step target_tm (⟨some 5, ⟨0, l, r⟩⟩) = some (⟨some 3, ⟨r.head, ListBlank.cons (1 : Fin 2) l, r.tail⟩⟩) := rfl
private theorem step_F1_halt (l r : ListBlank (Fin 2)) :
    (step target_tm (⟨some 5, ⟨1, l, r⟩⟩)).isNone := rfl

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {a b : ℕ}
    (h1 : multiStep target_tm c₁ a = some c₂)
    (h2 : multiStep target_tm c₂ b = some c₃) :
    multiStep target_tm c₁ (a + b) = some c₃ := by
  induction a generalizing c₁ with
  | zero => simp [multiStep] at h1; subst h1; simpa using h2
  | succ a ih =>
    rw [multiStep_succ_left] at h1
    cases hs : step target_tm c₁ with
    | none => simp only [hs] at h1; cases h1
    | some cm =>
      rw [hs] at h1
      rw [Nat.succ_add, multiStep_succ_left, hs]
      exact ih h1

private theorem ms_one {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : step target_tm c₁ = some c₂) :
    multiStep target_tm c₁ 1 = some c₂ := by
  simp [multiStep, h]

private theorem ms_cons {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {k : ℕ}
    (h1 : step target_tm c₁ = some c₂)
    (h2 : multiStep target_tm c₂ k = some c₃) :
    multiStep target_tm c₁ (k + 1) = some c₃ := by
  have heq : k + 1 = 1 + k := by omega
  rw [heq]
  exact ms_add (ms_one h1) h2

private theorem finalDir_add {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {a b : ℕ} {d : Dir}
    (hb : 1 ≤ b)
    (h1 : multiStep target_tm c₁ a = some c₂)
    (h2 : GSFinalStepDir target_tm c₂ b d) :
    GSFinalStepDir target_tm c₁ (a + b) d := by
  rcases h2 with ⟨c_prev, hprev, hd⟩
  refine ⟨c_prev, ?_, hd⟩
  have heq : a + b - 1 = a + (b - 1) := by omega
  rw [heq]
  exact ms_add h1 hprev

-- Inductively verified multi-step sweeps (directly referencing `multiStep` and `target_tm`!)

private theorem sweep_C_ones : ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm ((([1] : List (Fin 2)) ^ (n + 1) +> l) <{{(2 : Fin 6)}} r) (n + 1) =
      some (l <{{(2 : Fin 6)}} (([1] : List (Fin 2)) ^ (n + 1) +> r)) ∧
    GSFinalStepDir target_tm ((([1] : List (Fin 2)) ^ (n + 1) +> l) <{{(2 : Fin 6)}} r) (n + 1) Dir.left
  | 0, l, r => by
    refine ⟨by simp [pow_succ_list, pow_zero_list, multiStep, step_C1, ListBlank.head_cons, ListBlank.tail_cons], ?_⟩
    exact ⟨_, rfl, by simp [gsStepMoveDir_none, gsStepMoveDir_some, target_tm, pow_succ_list, pow_zero_list, ListBlank.head_cons]⟩
  | n + 1, l, r => by
    have h1 : step target_tm ((([1] : List (Fin 2)) ^ (n + 2) +> l) <{{(2 : Fin 6)}} r) =
        some ((([1] : List (Fin 2)) ^ (n + 1) +> l) <{{(2 : Fin 6)}} (ListBlank.cons (1 : Fin 2) r)) := by
      rw [pow_succ_list, lb_append_assoc]
      simp [step_C1, ListBlank.head_cons, ListBlank.tail_cons]
    rcases sweep_C_ones n l (ListBlank.cons (1 : Fin 2) r) with ⟨hms, hdir⟩
    have hrr : (([1] : List (Fin 2)) ^ (n + 1) +> (ListBlank.cons (1 : Fin 2) r)) = (([1] : List (Fin 2)) ^ (n + 2) +> r) := by
      have heq : ([1] : List (Fin 2)) ^ (n + 2) = ([1] : List (Fin 2)) ^ (n + 1) ++ [1] := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_add_list]; rfl
      rw [heq, lb_append_assoc]; rfl
    rw [hrr] at hms
    refine ⟨ms_cons h1 hms, ?_⟩
    have hf := finalDir_add (by omega) (ms_one h1) hdir
    rw [show 1 + (n + 1) = n + 2 by omega] at hf
    exact hf

private theorem sweep_D_ones : ∀ (n : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm (l {{(3 : Fin 6)}}> (([1] : List (Fin 2)) ^ (n + 1) +> r)) (n + 1) =
      some (((([0] : List (Fin 2)) ^ (n + 1) +> l)) {{(3 : Fin 6)}}> r) ∧
    GSFinalStepDir target_tm (l {{(3 : Fin 6)}}> (([1] : List (Fin 2)) ^ (n + 1) +> r)) (n + 1) Dir.right
  | 0, l, r => by
    refine ⟨by simp [pow_succ_list, pow_zero_list, multiStep, step_D1, ListBlank.head_cons, ListBlank.tail_cons], ?_⟩
    exact ⟨_, rfl, by simp [gsStepMoveDir_none, gsStepMoveDir_some, target_tm, pow_succ_list, pow_zero_list, ListBlank.head_cons]⟩
  | n + 1, l, r => by
    have h1 : step target_tm (l {{(3 : Fin 6)}}> (([1] : List (Fin 2)) ^ (n + 2) +> r)) =
        some ((ListBlank.cons (0 : Fin 2) l) {{(3 : Fin 6)}}> (([1] : List (Fin 2)) ^ (n + 1) +> r)) := by
      rw [pow_succ_list, lb_append_assoc]
      simp [step_D1, ListBlank.head_cons, ListBlank.tail_cons]
    rcases sweep_D_ones n (ListBlank.cons (0 : Fin 2) l) r with ⟨hms, hdir⟩
    have hll : (([0] : List (Fin 2)) ^ (n + 1) +> (ListBlank.cons (0 : Fin 2) l)) = (([0] : List (Fin 2)) ^ (n + 2) +> l) := by
      have heq : ([0] : List (Fin 2)) ^ (n + 2) = ([0] : List (Fin 2)) ^ (n + 1) ++ [0] := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_add_list]; rfl
      rw [heq, lb_append_assoc]; rfl
    rw [hll] at hms
    refine ⟨ms_cons h1 hms, ?_⟩
    have hf := finalDir_add (by omega) (ms_one h1) hdir
    rw [show 1 + (n + 1) = n + 2 by omega] at hf
    exact hf

private theorem sweep_E_11 : ∀ (q : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm ((([1] : List (Fin 2)) ^ (2 * q) +> l) <{{(4 : Fin 6)}} r) (2 * q) =
      some (l <{{(4 : Fin 6)}} (([0, 1] : List (Fin 2)) ^ q +> r)) ∧
    (1 ≤ q → GSFinalStepDir target_tm ((([1] : List (Fin 2)) ^ (2 * q) +> l) <{{(4 : Fin 6)}} r) (2 * q) Dir.left)
  | 0, l, r => ⟨by simp [pow_zero_list, multiStep], fun h => by omega⟩
  | q + 1, l, r => by
    have hpow : ([1] : List (Fin 2)) ^ (2 * (q + 1)) = [1, 1] ++ ([1] : List (Fin 2)) ^ (2 * q) := by
      have heq : 2 * (q + 1) = 2 + 2 * q := by omega
      rw [heq, pow_add_list]; rfl
    have h1 : step target_tm ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (([1] : List (Fin 2)) ^ (2 * q) +> l))) <{{(4 : Fin 6)}} r) =
        some ((ListBlank.cons (1 : Fin 2) (([1] : List (Fin 2)) ^ (2 * q) +> l)) <{{(0 : Fin 6)}} (ListBlank.cons (1 : Fin 2) r)) := by
      simp [step_E1, ListBlank.head_cons, ListBlank.tail_cons]
    have h2 : step target_tm ((ListBlank.cons (1 : Fin 2) (([1] : List (Fin 2)) ^ (2 * q) +> l)) <{{(0 : Fin 6)}} (ListBlank.cons (1 : Fin 2) r)) =
        some (((([1] : List (Fin 2)) ^ (2 * q) +> l)) <{{(4 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) r))) := by
      simp [step_A1, ListBlank.head_cons, ListBlank.tail_cons]
    have h12 : multiStep target_tm ((([1] : List (Fin 2)) ^ (2 * (q + 1)) +> l) <{{(4 : Fin 6)}} r) 2 =
        some (((([1] : List (Fin 2)) ^ (2 * q) +> l)) <{{(4 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) r))) := by
      rw [hpow, lb_append_assoc]
      exact ms_add (ms_one h1) (ms_one h2)
    have hdir2 : GSFinalStepDir target_tm ((([1] : List (Fin 2)) ^ (2 * (q + 1)) +> l) <{{(4 : Fin 6)}} r) 2 Dir.left := by
      rw [hpow, lb_append_assoc]
      refine ⟨(ListBlank.cons (1 : Fin 2) (([1] : List (Fin 2)) ^ (2 * q) +> l)) <{{(0 : Fin 6)}} (ListBlank.cons (1 : Fin 2) r), ms_one h1, ?_⟩
      simp [gsStepMoveDir_none, gsStepMoveDir_some, target_tm, ListBlank.head_cons]
    rcases sweep_E_11 q l (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) r)) with ⟨hms, hdir⟩
    have hrr : (([0, 1] : List (Fin 2)) ^ q +> (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) r))) = (([0, 1] : List (Fin 2)) ^ (q + 1) +> r) := by
      have heq : ([0, 1] : List (Fin 2)) ^ (q + 1) = ([0, 1] : List (Fin 2)) ^ q ++ [0, 1] := by
        rw [pow_add_list]; rfl
      rw [heq, lb_append_assoc]; rfl
    rw [hrr] at hms
    refine ⟨?_, fun _ => ?_⟩
    · have hm := ms_add h12 hms
      rw [show 2 + 2 * q = 2 * (q + 1) by omega] at hm
      exact hm
    · cases q with
      | zero => simpa using hdir2
      | succ q' =>
        have hf := finalDir_add (by omega) h12 (hdir (by omega))
        rw [show 2 + 2 * (q' + 1) = 2 * (q' + 1 + 1) by omega] at hf
        exact hf

-- Helper list identity: `[0, 1, 0, 0]^(n+1) = [0, 1] ++ [0, 0, 0, 1]^n ++ [0, 0]`!
private theorem w0100_pow_eq : ∀ n : ℕ,
    ([0, 1, 0, 0] : List (Fin 2)) ^ (n + 1) =
      [0, 1] ++ ([0, 0, 0, 1] : List (Fin 2)) ^ n ++ [0, 0]
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ_list (u := [0, 1, 0, 0]), w0100_pow_eq n]
    have hstep : ([0, 0, 0, 1] : List (Fin 2)) ^ (n + 1) = [0, 0, 0, 1] ++ ([0, 0, 0, 1] : List (Fin 2)) ^ n := rfl
    rw [hstep]; simp

private theorem sweep_E_w_step (l r : ListBlank (Fin 2)) :
    multiStep target_tm ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) l)))) <{{(4 : Fin 6)}} r) 4 =
      some (l <{{(4 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))))) ∧
    GSFinalStepDir target_tm ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) l)))) <{{(4 : Fin 6)}} r) 4 Dir.left := by
  have h1 : step target_tm ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) l)))) <{{(4 : Fin 6)}} r) =
      some ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) l))) <{{(0 : Fin 6)}} (ListBlank.cons (0 : Fin 2) r)) := by
    simp [step_E0, ListBlank.head_cons, ListBlank.tail_cons]
  have h2 : step target_tm ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) l))) <{{(0 : Fin 6)}} (ListBlank.cons (0 : Fin 2) r)) =
      some ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) l)) <{{(4 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))) := by
    simp [step_A1, ListBlank.head_cons, ListBlank.tail_cons]
  have h3 : step target_tm ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) l)) <{{(4 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))) =
      some ((ListBlank.cons (1 : Fin 2) l) <{{(0 : Fin 6)}} (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r)))) := by
    simp [step_E1, ListBlank.head_cons, ListBlank.tail_cons]
  have h4 : step target_tm ((ListBlank.cons (1 : Fin 2) l) <{{(0 : Fin 6)}} (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r)))) =
      some (l <{{(4 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))))) := by
    simp [step_A1, ListBlank.head_cons, ListBlank.tail_cons]
  have h123 : multiStep target_tm ((ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) l)))) <{{(4 : Fin 6)}} r) 3 =
      some ((ListBlank.cons (1 : Fin 2) l) <{{(0 : Fin 6)}} (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r)))) :=
    ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)
  refine ⟨ms_add h123 (ms_one h4), ⟨_, h123, ?_⟩⟩
  simp [gsStepMoveDir_none, gsStepMoveDir_some, target_tm, ListBlank.head_cons]

/-- BIG SWEEP (`4*(d+1)` steps!): `<E` drains `(.w, d) = [0,1,1,1]^(d+1)` pushing `[0,1] ++ [0,0,0,1]^d ++ [0,0]` onto `R`! -/
private theorem sweep_E_w : ∀ (d : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm ((([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1) +> l) <{{(4 : Fin 6)}} r) (4 * (d + 1)) =
      some (l <{{(4 : Fin 6)}} (([0, 1, 0, 0] : List (Fin 2)) ^ (d + 1) +> r)) ∧
    GSFinalStepDir target_tm ((([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1) +> l) <{{(4 : Fin 6)}} r) (4 * (d + 1)) Dir.left
  | 0, l, r => by
    rcases sweep_E_w_step l r with ⟨h1, h2⟩
    simpa [pow_succ_list, pow_zero_list, lb_append_cons, lb_append_nil] using And.intro h1 h2
  | d + 1, l, r => by
    rw [pow_succ_list (u := [0, 1, 1, 1]), lb_append_assoc]
    rcases sweep_E_w_step (([0, 1, 1, 1] : List (Fin 2)) ^ (d + 1) +> l) r with ⟨h1, _⟩
    rcases sweep_E_w d l (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r)))) with ⟨hms, hdir⟩
    have hrr : (([0, 1, 0, 0] : List (Fin 2)) ^ (d + 1) +> (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))))) =
        (([0, 1, 0, 0] : List (Fin 2)) ^ (d + 2) +> r) := by
      have heq : ([0, 1, 0, 0] : List (Fin 2)) ^ (d + 2) = ([0, 1, 0, 0] : List (Fin 2)) ^ (d + 1) ++ [0, 1, 0, 0] := by
        rw [show d + 2 = (d + 1) + 1 by omega, pow_add_list]; rfl
      rw [heq, lb_append_assoc]; rfl
    rw [hrr] at hms
    have hstep_eq : 4 * (d + 2) = 4 + 4 * (d + 1) := by omega
    rw [hstep_eq]
    exact ⟨ms_add h1 hms, finalDir_add (by omega) h1 hdir⟩

-- Helper list identities for `mBR` / `mAR` `w4` sweep!
private theorem w1110_pow_eq : ∀ n : ℕ,
    ([1, 1, 1, 0] : List (Fin 2)) ^ (n + 1) =
      [1, 1, 1] ++ ([0, 1, 1, 1] : List (Fin 2)) ^ n ++ [0]
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ_list (u := [1, 1, 1, 0]), w1110_pow_eq n]
    have hstep : ([0, 1, 1, 1] : List (Fin 2)) ^ (n + 1) = [0, 1, 1, 1] ++ ([0, 1, 1, 1] : List (Fin 2)) ^ n := rfl
    rw [hstep]; simp

private theorem w1000_pow_eq : ∀ n : ℕ,
    ([1] : List (Fin 2)) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ n =
      ([1, 0, 0, 0] : List (Fin 2)) ^ n ++ [1]
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ_list (u := [0, 0, 0, 1]), pow_succ_list (u := [1, 0, 0, 0])]
    have ih := w1000_pow_eq n
    calc [1] ++ ([0, 0, 0, 1] ++ ([0, 0, 0, 1] : List (Fin 2)) ^ n)
      _ = [1, 0, 0, 0] ++ ([1] ++ ([0, 0, 0, 1] : List (Fin 2)) ^ n) := rfl
      _ = [1, 0, 0, 0] ++ (([1, 0, 0, 0] : List (Fin 2)) ^ n ++ [1]) := by rw [ih]
      _ = ([1, 0, 0, 0] ++ ([1, 0, 0, 0] : List (Fin 2)) ^ n) ++ [1] := by simp

private theorem sweep_B_w4_step (l r : ListBlank (Fin 2)) :
    multiStep target_tm (l {{(1 : Fin 6)}}> (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))))) 4 =
      some ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l)))) {{(1 : Fin 6)}}> r) ∧
    GSFinalStepDir target_tm (l {{(1 : Fin 6)}}> (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))))) 4 Dir.right := by
  have h1 : step target_tm (l {{(1 : Fin 6)}}> (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))))) =
      some ((ListBlank.cons (0 : Fin 2) l) {{(5 : Fin 6)}}> (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r)))) := by
    simp [step_B1, ListBlank.head_cons, ListBlank.tail_cons]
  have h2 : step target_tm ((ListBlank.cons (0 : Fin 2) l) {{(5 : Fin 6)}}> (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r)))) =
      some ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l)) {{(3 : Fin 6)}}> (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))) := by
    simp [step_F0, ListBlank.head_cons, ListBlank.tail_cons]
  have h3 : step target_tm ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l)) {{(3 : Fin 6)}}> (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))) =
      some ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l))) {{(0 : Fin 6)}}> (ListBlank.cons (0 : Fin 2) r)) := by
    simp [step_D0, ListBlank.head_cons, ListBlank.tail_cons]
  have h4 : step target_tm ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l))) {{(0 : Fin 6)}}> (ListBlank.cons (0 : Fin 2) r)) =
      some ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l)))) {{(1 : Fin 6)}}> r) := by
    simp [step_A0, ListBlank.head_cons, ListBlank.tail_cons]
  have h123 : multiStep target_tm (l {{(1 : Fin 6)}}> (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) r))))) 3 =
      some ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l))) {{(0 : Fin 6)}}> (ListBlank.cons (0 : Fin 2) r)) :=
    ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)
  refine ⟨ms_add h123 (ms_one h4), ⟨_, h123, ?_⟩⟩
  simp [gsStepMoveDir_none, gsStepMoveDir_some, target_tm, ListBlank.head_cons]

/-- BIG RIGHT-SWEEP (`4*(d+1)` steps!): `B>` drains `[1,0,0,0]^(d+1)` pushing `[1,1,1,0]^(d+1)` onto `L`! -/
private theorem sweep_B_w4 : ∀ (d : ℕ) (l r : ListBlank (Fin 2)),
    multiStep target_tm (l {{(1 : Fin 6)}}> (([1, 0, 0, 0] : List (Fin 2)) ^ (d + 1) +> r)) (4 * (d + 1)) =
      some (((([1, 1, 1, 0] : List (Fin 2)) ^ (d + 1) +> l)) {{(1 : Fin 6)}}> r) ∧
    GSFinalStepDir target_tm (l {{(1 : Fin 6)}}> (([1, 0, 0, 0] : List (Fin 2)) ^ (d + 1) +> r)) (4 * (d + 1)) Dir.right
  | 0, l, r => by
    rcases sweep_B_w4_step l r with ⟨h1, h2⟩
    simpa [pow_succ_list, pow_zero_list, lb_append_cons, lb_append_nil] using And.intro h1 h2
  | d + 1, l, r => by
    rw [pow_succ_list (u := [1, 0, 0, 0]), lb_append_assoc]
    rcases sweep_B_w4_step l (([1, 0, 0, 0] : List (Fin 2)) ^ (d + 1) +> r) with ⟨h1, _⟩
    rcases sweep_B_w4 d (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l)))) r with ⟨hms, hdir⟩
    have hll : (([1, 1, 1, 0] : List (Fin 2)) ^ (d + 1) +> (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) l))))) =
        (([1, 1, 1, 0] : List (Fin 2)) ^ (d + 2) +> l) := by
      have heq : ([1, 1, 1, 0] : List (Fin 2)) ^ (d + 2) = ([1, 1, 1, 0] : List (Fin 2)) ^ (d + 1) ++ [1, 1, 1, 0] := by
        rw [show d + 2 = (d + 1) + 1 by omega, pow_add_list]; rfl
      rw [heq, lb_append_assoc]; rfl
    rw [hll] at hms
    have hstep_eq : 4 * (d + 2) = 4 + 4 * (d + 1) := by omega
    rw [hstep_eq]
    exact ⟨ms_add h1 hms, finalDir_add (by omega) h1 hdir⟩

-- Helper: `stepAZeroL` validity, encoding, `bitLen`, TM step (`A(0)→1RB`), and `HalfUpdate`!
private theorem stepAZeroL_props {L L' : List (TokL × ℕ)} (hv : validL L = true)
    (hs : stepAZeroL L = some L') :
    validL L' = true ∧
    (∀ r : ListBlank (Fin 2), step target_tm (eL L <{{(0 : Fin 6)}} r) = some (eL L' {{(1 : Fin 6)}}> r) ∧
      gsStepMoveDir target_tm (eL L <{{(0 : Fin 6)}} r) = some Dir.right) ∧
    (∃ rd wr p, HalfUpdate specL L L' rd wr p ∧ rd ≤ 6 ∧ wr ≤ 6) ∧
    guardedStackBitLen specL L ≤ guardedStackBitLen specL L' := by
  cases L with
  | nil =>
    simp only [stepAZeroL, Option.some.injEq] at hs; subst hs
    refine ⟨rfl, fun r => ⟨?_, ?_⟩,
      ⟨0, 1, false, Or.inl ⟨[], [(.o, 0)], [], rfl, rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o], rfl⟩,
        by omega, by omega⟩,
      by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]⟩
    · change step target_tm (⟨some 0, ⟨0, default, r⟩⟩) = some (⟨some 1, ⟨r.head, ListBlank.cons (1 : Fin 2) default, r.tail⟩⟩)
      exact step_A0 default r
    · rfl
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o => simp [stepAZeroL] at hs
    | z =>
      simp only [stepAZeroL, Option.some.injEq] at hs; subst hs
      rcases validL_z_next hv with ⟨d₂, rest₂, rfl, _⟩
      have hv_rest : validL ((.o, d₂) :: rest₂) = true := validL_tail hv
      have hne_rest : ((.o, d₂) :: rest₂ : List (TokL × ℕ)) ≠ [] := by simp
      refine ⟨validL_pushOL 1 (validL_pushZL d hv_rest), fun r => ⟨?_, ?_⟩,
        half_L_z_to_o_z d _ hv, ?_⟩
      · have h0 : eL ((.z, d) :: (.o, d₂) :: rest₂) = c0 (eL (pushZL d ((.o, d₂) :: rest₂))) := by
          rw [eL_pushZL, eL_cons_z, pow_succ_list, lb_append_assoc]; rfl
        have h1 : eL (pushOL 1 (pushZL d ((.o, d₂) :: rest₂))) = c1 (eL (pushZL d ((.o, d₂) :: rest₂))) := by
          rw [eL_pushOL]; rfl
        rw [h0, h1]
        simp [c0, c1, step_A0, ListBlank.head_cons, ListBlank.tail_cons]
      · have h0 : (eL ((.z, d) :: (.o, d₂) :: rest₂)).head = 0 := eL_head_z d _
        simp [gsStepMoveDir_none, gsStepMoveDir_some, target_tm, h0]
      · rw [bitLenL_pushOL, bitLenL_pushZL_ne d hne_rest]
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z]; omega
    | w =>
      simp only [stepAZeroL, Option.some.injEq] at hs; subst hs
      have hv_peel := validL_peel_w hv
      refine ⟨validL_pushOL 4 hv_peel, fun r => ⟨?_, ?_⟩, ?_, ?_⟩
      · have h0 : eL ((.w, d) :: rest) = c0 (c1 (c1 (c1 (eL (peelL .w d rest))))) := by
          rw [← eL_peelL .w d rest]; rfl
        have h1 : eL (pushOL 4 (peelL .w d rest)) = c1 (c1 (c1 (c1 (eL (peelL .w d rest))))) := by
          rw [eL_pushOL]; rfl
        rw [h0, h1]
        simp [c0, c1, step_A0, ListBlank.head_cons, ListBlank.tail_cons]
      · have h0 : (eL ((.w, d) :: rest)).head = 0 := eL_head_w d rest
        simp [gsStepMoveDir_none, gsStepMoveDir_some, target_tm, h0]
      · rcases half_peelL .w d rest with ⟨rd1, p1, h1, hrd1⟩
        rcases half_pushOL_comp 4 h1 with ⟨rd2, wr2, p2, h2, hrd2, hwr2, _⟩
        rw [body_lenL_w] at hrd1
        exact ⟨rd2, wr2, p2, h2, by omega, by omega⟩
      · have hpeel := @bitLenL_peelL .w d rest
        rw [body_lenL_w] at hpeel
        rw [bitLenL_pushOL]; omega
-- ============================================================================

-- ============================================================================
-- Section 7: Macro-Step Soundness (`one_sided_word_stack_step_sound`)
-- ============================================================================

private abbrev StepSoundGoal (m : StackMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : SState) : Prop :=
  evalOneSidedValid guardSpec s' = true ∧
  ∃ n,
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight s'.mode)
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
      (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
      L s'.L R s'.R n ∧
    (modeIsRight m = true → modeIsRight s'.mode = false →
      GSFinalStepDir target_tm (evalStackCfg ⟨m, L, R⟩) n Dir.left) ∧
    (modeIsRight m = false → modeIsRight s'.mode = true →
      GSFinalStepDir target_tm (evalStackCfg ⟨m, L, R⟩) n Dir.right) ∧
    ((evalStackCfg ⟨m, L, R⟩) [target_tm]⊢^{n} evalStackCfg s')

-- Helper for repeated `pushOL`/`pushZL` chains on passive `L`
private theorem pushZL1_after_pushOL1_of_pushZL (L : List (TokL × ℕ)) :
    pushZL 1 (pushOL 1 (pushZL 1 L)) = (.z, 0) :: (.o, 0) :: pushZL 1 L := by
  rw [pushOL_after_pushZL 0 0 L]; rfl

private theorem pushOL1_after_pushZL1_pushOL1_pushZL (L : List (TokL × ℕ)) :
    pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 L))) = (.o, 0) :: (.z, 0) :: (.o, 0) :: pushZL 1 L := by
  rw [pushZL1_after_pushOL1_of_pushZL]; rfl


private theorem step_mCL_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : SState}
    (hv : evalOneSidedValid guardSpec ⟨.mCL, L, R⟩ = true)
    (hs : stepStack ⟨.mCL, L, R⟩ = some s') :
    StepSoundGoal .mCL L R s' := by
  rcases (evalValid_iff ⟨.mCL, L, R⟩).mp hv with ⟨_, hvL, hvR, _⟩
  cases L with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hs; subst hs
    have h1 : step target_tm (evalStackCfg ⟨.mCL, [], R⟩) =
        some (⟨some 3, ⟨0, default, ListBlank.cons (1 : Fin 2) (eR R)⟩⟩) := by
      change step target_tm (⟨some 2, ⟨0, default, eR R⟩⟩) = _
      exact step_C0 default (eR R)
    have h2 : step target_tm (⟨some 3, ⟨0, default, ListBlank.cons (1 : Fin 2) (eR R)⟩⟩) =
        some (evalStackCfg ⟨.mAR, [(.o, 0)], pushOR 1 R⟩) := by
      rw [step_D0]
      simp [evalStackCfg, eL_cons_o, eL_nil, eR_pushOR,
        pow_succ_list, pow_zero_list, ListBlank.head_cons, ListBlank.tail_cons]
    refine pack_sound_flip (m := .mCL) (m' := .mAR) (k := 2) (by omega) hv rfl
      rfl (validR_pushOR 1 hvR) (ms_add (ms_one h1) (ms_one h2))
      (⟨_, ms_one h1, rfl⟩) ?_
    have hj_step := mk_jblu_flipLR (cR' := 0) (k := 2) (by omega)
      (half_push1_nil specL (.o, 0) (recBitLenL_o 0))
      (half_pushOR_direct 1 R) (by omega) (by omega)
      (by intro h; cases h) (by intro h; cases h)
    exact hj_step
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      rcases sweep_C_ones d (eL rest) (eR R) with ⟨hms, hdir⟩
      have hms' : multiStep target_tm (evalStackCfg ⟨.mCL, (.o, d) :: rest, R⟩) (d + 1) =
          some (evalStackCfg ⟨.mCL, rest, pushOR (d + 1) R⟩) := by
        simpa [evalStackCfg, eL_cons_o, eR_pushOR] using hms
      have hdir' : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, (.o, d) :: rest, R⟩) (d + 1) Dir.left := by
        simpa [evalStackCfg, eL_cons_o] using hdir
      refine pack_sound_same (m := .mCL) (m' := .mCL) (k := d + 1) (by omega) rfl hv rfl
        (validL_tail hvL) (validR_pushOR (d + 1) hvR) hms' hdir' ?_
      have hj_step := mk_jblu_sameL (k := d + 1) (by omega)
        (half_drop1 specL (.o, d) rest (recBitLenL_o d))
        (half_pushOR_direct (d + 1) R) (by omega) (by omega)
        (Or.inr (by rw [bitLenR_pushOR]; omega)) (by intro h; cases h)
      exact hj_step
    | w =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hpeel_e : eL ((.w, d) :: rest) = ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL (peelL .w d rest))))) := by
        rw [← eL_peelL .w d rest]; rfl
      have h1 : step target_tm (evalStackCfg ⟨.mCL, (.w, d) :: rest, R⟩) =
          some (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL (peelL .w d rest))), ListBlank.cons (1 : Fin 2) (eR R)⟩⟩) := by
        simp only [evalStackCfg, hpeel_e, ListBlank.head_cons, ListBlank.tail_cons]
        rw [step_C0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
      have h2 : step target_tm (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL (peelL .w d rest))), ListBlank.cons (1 : Fin 2) (eR R)⟩⟩) =
          some (evalStackCfg ⟨.mDR, pushZL 1 (pushOL 2 (peelL .w d rest)), pushOR 1 R⟩) := by
        rw [step_D1]
        simp only [evalStackCfg, eL_pushZL, eL_pushOL, eR_pushOR,
          pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
          lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
      have hv_rem := validL_peel_w hvL
      -- Note `pushZL 1 (pushOL 2 rem)`: handle directly via cases on `d` and `rest`!
      have hlen_rem : guardedStackBitLen specL (peelL .w d rest) + 4 = guardedStackBitLen specL ((.w, d) :: rest) := by
        have hbl := @bitLenL_peelL .w d rest; rw [body_lenL_w] at hbl; exact hbl
      have hlen_L' : guardedStackBitLen specL (pushZL 1 (pushOL 2 (peelL .w d rest))) + 1 =
          guardedStackBitLen specL ((.w, d) :: rest) := by
        rw [bitLenL_pushZL_ne 1 (pushOL_ne_nil 1 _), bitLenL_pushOL]; omega
      have hhalfL : ∃ rdL wrL pL, HalfUpdate specL ((.w, d) :: rest) (pushZL 1 (pushOL 2 (peelL .w d rest))) rdL wrL pL ∧
          rdL ≤ 8 ∧ wrL ≤ 8 := by
        cases d with
        | succ d' =>
          refine ⟨4, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
            Or.inr ⟨[], [(.z, 0), (.o, 1)], .w, d' + 1, d', rest, rfl, ?_, by decide,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideL_eq, body_lenL_w]; omega,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o, strideL_eq, body_lenL_w]; omega, rfl⟩,
            by omega, by omega⟩
          simp [peelL, pushOL, pushZL]
        | zero =>
          cases rest with
          | nil =>
            exact ⟨4, 3, false, Or.inl ⟨[(.w, 0)], [(.z, 0), (.o, 1)], [], rfl, by simp [peelL, pushOL, pushZL],
              by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o], rfl⟩,
              by omega, by omega⟩
          | cons f₂ rest₂ =>
            rcases f₂ with ⟨t₂, d₂⟩
            cases t₂ with
            | z =>
              exact ⟨4, 3, false, Or.inl ⟨[(.w, 0)], [(.z, 0), (.o, 1)], (.z, d₂) :: rest₂, rfl, by simp [peelL, pushOL, pushZL],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w], by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o], rfl⟩,
                by omega, by omega⟩
            | w => exact (validL_ne_head hvL rfl).elim
            | o =>
              cases d₂ with
              | zero =>
                have hA := half_drop_head_cons specL (half_drop_head_cons specL (half_id specL rest₂) (.o, 0)) (.w, 0)
                rcases half_pushWL_comp 1 hA with ⟨rd', wr', p', hc, hrd, hwr, _⟩
                exact ⟨rd', wr', p', by simpa [peelL, pushOL, pushZL] using hc,
                  by simp [recBitLenL_w, recBitLenL_o] at hrd; omega, by omega⟩
              | succ d₂' =>
                refine ⟨5, 4, decide (d₂' < d₂' + 1 ∧ 2 ≤ d₂' + 1),
                  Or.inr ⟨[(.w, 0)], [(.w, 0)], .o, d₂' + 1, d₂', rest₂, rfl, ?_, by decide,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w, strideL_eq, body_lenL_o]; omega,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w, strideL_eq, body_lenL_o]; omega, rfl⟩,
                  by omega, by omega⟩
                simp [peelL, pushOL, pushZL, pushWL]
      rcases hhalfL with ⟨rdL, wrL, pL, hL_u, hrdL, hwrL⟩
      refine pack_sound_flip (m := .mCL) (m' := .mDR) (k := 2) (by omega) hv rfl
        (validL_pushZL 1 (validL_pushOL 2 hv_rem)) (validR_pushOR 1 hvR)
        (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
      have hj_step := mk_jblu_flipLR (cR' := 0) (k := 2) (by omega) hL_u (half_pushOR_direct 1 R)
        (by omega) (by omega) (by intro h; cases h)
        (fun _ => Or.inr (by rw [bitLenR_pushOR]; omega))
      exact hj_step
    | z =>
      cases d with
      | zero =>
        rcases validL_z_next hvL with ⟨d₂, rest₂, rfl, _⟩
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        have hpeel_e : eL ((.o, d₂) :: rest₂) = ListBlank.cons (1 : Fin 2) (eL (peelL .o d₂ rest₂)) := by
          rw [← eL_peelL .o d₂ rest₂]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mCL, (.z, 0) :: (.o, d₂) :: rest₂, R⟩) =
            some (⟨some 3, ⟨1, eL (peelL .o d₂ rest₂), ListBlank.cons (1 : Fin 2) (eR R)⟩⟩) := by
          simp only [evalStackCfg]
          rw [eL_cons_z, pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
            lb_append_cons, lb_append_nil, hpeel_e]
          simp only [ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_C0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 3, ⟨1, eL (peelL .o d₂ rest₂), ListBlank.cons (1 : Fin 2) (eR R)⟩⟩) =
            some (evalStackCfg ⟨.mDR, pushZL 1 (peelL .o d₂ rest₂), pushOR 1 R⟩) := by
          rw [step_D1]
          simp only [evalStackCfg, eL_pushZL, eR_pushOR,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
            lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
        have hv_rem := validL_peel_o (validL_tail hvL)
        -- Check `d₂` (validL gives d₂ < 2, so d₂ = 0 or d₂ = 1!):
        have hd₂_lt : d₂ < 2 := by
          rcases validL_z_next hvL with ⟨d₂', _, heq, hlt⟩
          cases heq; exact hlt rfl
        have hhalfL : ∃ rdL wrL pL, HalfUpdate specL ((.z, 0) :: (.o, d₂) :: rest₂)
            (pushZL 1 (peelL .o d₂ rest₂)) rdL wrL pL ∧ rdL ≤ 7 ∧ wrL ≤ 6 ∧
            (pL = true → peelL .o d₂ rest₂ ≠ []) := by
          match d₂ with
          | 0 =>
            rcases half_pushZL 1 rest₂ with ⟨rd1, wr1, p1, hc, hrd1, hwr1, hp1⟩
            have h2 := half_drop_head_cons specL (half_drop_head_cons specL hc (.o, 0)) (.z, 0)
            exact ⟨1 + (1 + rd1), wr1, p1, by simpa [peelL, recBitLenL_z, recBitLenL_o] using h2,
              by omega, by omega, fun h => (hp1 h).1⟩
          | 1 =>
            exact ⟨3, 2, false,
              Or.inl ⟨[(.z, 0), (.o, 1)], [(.z, 0), (.o, 0)], rest₂, rfl, by simp [peelL, pushZL],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o],
                by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o], rfl⟩,
              by omega, by omega, by intro h; cases h⟩
          | _ + 2 => omega
        rcases hhalfL with ⟨rdL, wrL, pL, hL_u, hrdL, hwrL, hpLne⟩
        refine pack_sound_flip (m := .mCL) (m' := .mDR) (k := 2) (by omega) hv rfl
          (validL_pushZL 1 hv_rem) (validR_pushOR 1 hvR)
          (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
        have hj_step := mk_jblu_flipLR (cR' := 0) (k := 2) (by omega) hL_u (half_pushOR_direct 1 R)
          (by omega) (by omega) (by intro h; cases h) (fun hp => Or.inr (by
            have hne := hpLne hp
            have hbl := @bitLenL_peelL .o d₂ rest₂; rw [body_lenL_o] at hbl
            rw [bitLenL_pushZL_ne 1 hne, bitLenR_pushOR]
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z] at hbl ⊢; omega))
        exact hj_step
      | succ d' =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        rcases validL_z_next hvL with ⟨d₂, rest₂, rfl, _⟩
        have hv_rest : validL ((.o, d₂) :: rest₂) = true := validL_tail hvL
        have hL_eq : eL ((.z, d' + 1) :: (.o, d₂) :: rest₂) = c0 (c0 (eL (pushZL d' ((.o, d₂) :: rest₂)))) := by
          rw [eL_pushZL, eL_cons_z, pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mCL, (.z, d' + 1) :: (.o, d₂) :: rest₂, R⟩) =
            some (⟨some 3, ⟨0, eL (pushZL d' ((.o, d₂) :: rest₂)), ListBlank.cons (1 : Fin 2) (eR R)⟩⟩) := by
          simp only [evalStackCfg, hL_eq, c0, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_C0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 3, ⟨0, eL (pushZL d' ((.o, d₂) :: rest₂)), ListBlank.cons (1 : Fin 2) (eR R)⟩⟩) =
            some (evalStackCfg ⟨.mAR, pushOL 1 (pushZL d' ((.o, d₂) :: rest₂)), pushOR 1 R⟩) := by
          rw [step_D0]
          simp only [evalStackCfg, eL_pushOL, eR_pushOR,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
            lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
        rcases half_L_z_dec2 d' _ hvL with ⟨rdL, wrL, pL, hL_u, hrdL, hwrL⟩
        refine pack_sound_flip (m := .mCL) (m' := .mAR) (k := 2) (by omega) hv rfl
          (validL_pushOL 1 (validL_pushZL d' hv_rest)) (validR_pushOR 1 hvR)
          (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
        have hj_step := mk_jblu_flipLR (cR' := 0) (k := 2) (by omega) hL_u (half_pushOR_direct 1 R)
          (by omega) (by omega) (by intro h; cases h) (fun _ => Or.inr (by
            rw [bitLenL_pushOL, bitLenL_pushZL_ne d' (by simp), bitLenR_pushOR]
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z]; omega))
        exact hj_step


private theorem step_mEL_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : SState}
    (hv : evalOneSidedValid guardSpec ⟨.mEL, L, R⟩ = true)
    (hs : stepStack ⟨.mEL, L, R⟩ = some s') :
    StepSoundGoal .mEL L R s' := by
  rcases (evalValid_iff ⟨.mEL, L, R⟩).mp hv with ⟨_, hvL, hvR, _⟩
  cases L with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hs; subst hs
    have h1 : step target_tm (evalStackCfg ⟨.mEL, [], R⟩) =
        some (⟨some 0, ⟨0, default, ListBlank.cons (0 : Fin 2) (eR R)⟩⟩) := by
      change step target_tm (⟨some 4, ⟨0, default, eR R⟩⟩) = _
      exact step_E0 default (eR R)
    have h2 : step target_tm (⟨some 0, ⟨0, default, ListBlank.cons (0 : Fin 2) (eR R)⟩⟩) =
        some (evalStackCfg ⟨.mBR0, [(.o, 0)], pushZR 1 R⟩) := by
      rw [step_A0]
      simp [evalStackCfg, eL_cons_o, eL_nil, eR_pushZR,
        pow_succ_list, pow_zero_list, ListBlank.head_cons, ListBlank.tail_cons]
    rcases half_pushZR 1 R with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, hpR⟩
    refine pack_sound_flip (m := .mEL) (m' := .mBR0) (k := 2) (by omega) hv
      (pushZR_one_headOkR R) rfl (validR_pushZR 1 hvR) (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
    have hj_step := mk_jblu_flipLR (cR' := 0) (k := 2) (by omega)
      (half_push1_nil specL (.o, 0) (recBitLenL_o 0))
      hR_u (by omega) (by omega)
      (fun h => by rw [bitLenR_pushZR_ne 1 (hpR h).1]; omega)
      (by intro h; cases h)
    exact hj_step
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | w =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      rcases sweep_E_w d (eL rest) (eR R) with ⟨hms, hdir⟩
      have hrr : (([0, 1, 0, 0] : List (Fin 2)) ^ (d + 1) +> eR R) =
          eR (pushW2R 1 (pushW4R d (pushZR 2 R))) := by
        rw [w0100_pow_eq d, eR_pushW2R, eR_pushW4R, eR_pushZR]
        simp only [lb_append_assoc]; rfl
      have hms' : multiStep target_tm (evalStackCfg ⟨.mEL, (.w, d) :: rest, R⟩) (4 * (d + 1)) =
          some (evalStackCfg ⟨.mEL, rest, pushW2R 1 (pushW4R d (pushZR 2 R))⟩) := by
        simpa [evalStackCfg, eL_cons_w, hrr] using hms
      have hdir' : GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, (.w, d) :: rest, R⟩) (4 * (d + 1)) Dir.left := by
        simpa [evalStackCfg, eL_cons_w] using hdir
      rcases half_pushZR 2 R with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, _⟩
      rcases half_pushW4R_comp d h1_u with ⟨rd2, wr2, p2, h2_u, hrd2, hwr2, _⟩
      rcases half_pushW2R_comp 1 h2_u with ⟨rd3, wr3, p3, h3_u, hrd3, hwr3, _⟩
      have hlen_R' : guardedStackBitLen specR R < guardedStackBitLen specR (pushW2R 1 (pushW4R d (pushZR 2 R))) := by
        rw [bitLenR_pushW2R, bitLenR_pushW4R]
        cases R with
        | nil => simp [pushZR, guardedStackBitLen_nil, guardedStackBitLen_cons]
        | cons _ _ => rw [bitLenR_pushZR_ne 2 (by simp)]; omega
      refine pack_sound_same (m := .mEL) (m' := .mEL) (k := 4 * (d + 1)) (by omega) rfl hv rfl
        (validL_tail hvL) (validR_pushW2R 1 (validR_pushW4R d (validR_pushZR 2 hvR)))
        hms' hdir' ?_
      have hj_step := mk_jblu_sameL (k := 4 * (d + 1)) (by omega)
        (half_drop1 specL (.w, d) rest (recBitLenL_w d))
        h3_u (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_R')) (fun _ => hlen_R')
      exact hj_step
    | o =>
      by_cases hodd : d % 2 = 1
      · have hbe : (d % 2 == 1) = true := by simp [hodd]
        simp only [stepStack, hbe, ↓reduceIte, Option.some.injEq] at hs; subst hs
        set q := d / 2
        have hd_eq : d + 1 = 2 * (q + 1) := by omega
        rcases sweep_E_11 (q + 1) (eL rest) (eR R) with ⟨hms, hdir⟩
        have hms' : multiStep target_tm (evalStackCfg ⟨.mEL, (.o, d) :: rest, R⟩) (d + 1) =
            some (evalStackCfg ⟨.mEL, rest, pushW2R (q + 1) R⟩) := by
          simpa [evalStackCfg, eL_cons_o, hd_eq, eR_pushW2R] using hms
        have hdir' : GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, (.o, d) :: rest, R⟩) (d + 1) Dir.left := by
          have := hdir (by omega)
          simpa [evalStackCfg, eL_cons_o, hd_eq] using this
        rcases half_pushW2R_comp (q + 1) (half_id specR R) with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, hpR⟩
        have hlen_R' : guardedStackBitLen specR R < guardedStackBitLen specR (pushW2R (q + 1) R) := by
          rw [bitLenR_pushW2R]; omega
        refine pack_sound_same (m := .mEL) (m' := .mEL) (k := d + 1) (by omega) rfl hv rfl
          (validL_tail hvL) (validR_pushW2R (q + 1) hvR) hms' hdir' ?_
        have hj_step := mk_jblu_sameL (k := d + 1) (by omega)
          (half_drop1 specL (.o, d) rest (recBitLenL_o d))
          hR_u (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_R')) (fun _ => hlen_R')
        exact hj_step
      · have hbe : (d % 2 == 1) = false := by simp [hodd]
        simp only [stepStack, hbe, Bool.false_eq_true, ↓reduceIte] at hs
        cases hstepA : stepAZeroL rest with
        | none => simp [hstepA] at hs
        | some L' =>
          rw [hstepA] at hs; simp only [Option.some.injEq] at hs; subst hs
          set q := d / 2
          have hd_eq : d + 1 = 2 * q + 1 := by omega
          have hpow : ([1] : List (Fin 2)) ^ (d + 1) = ([1] : List (Fin 2)) ^ (2 * q) ++ [1] := by
            rw [hd_eq, pow_add_list]; rfl
          rcases sweep_E_11 q (ListBlank.cons (1 : Fin 2) (eL rest)) (eR R) with ⟨hms1, _⟩
          have hms1' : multiStep target_tm (evalStackCfg ⟨.mEL, (.o, d) :: rest, R⟩) (2 * q) =
              some ((ListBlank.cons (1 : Fin 2) (eL rest)) <{{(4 : Fin 6)}} eR (pushW2R q R)) := by
            simp only [evalStackCfg, eL_cons_o, hpow, lb_append_assoc, eR_pushW2R]
            exact hms1
          have hstepE : step target_tm ((ListBlank.cons (1 : Fin 2) (eL rest)) <{{(4 : Fin 6)}} eR (pushW2R q R)) =
              some (eL rest <{{(0 : Fin 6)}} ListBlank.cons (1 : Fin 2) (eR (pushW2R q R))) := by
            simp [step_E1, ListBlank.head_cons, ListBlank.tail_cons]
          rcases stepAZeroL_props (validL_tail hvL) hstepA with ⟨hvL', hA_tm, ⟨rdA, wrA, pA, hA_u, hrdA, hwrA⟩, hlenA⟩
          rcases hA_tm (ListBlank.cons (1 : Fin 2) (eR (pushW2R q R))) with ⟨hA_step, hA_dir⟩
          have hprev : multiStep target_tm (evalStackCfg ⟨.mEL, (.o, d) :: rest, R⟩) (d + 1) =
              some (eL rest <{{(0 : Fin 6)}} ListBlank.cons (1 : Fin 2) (eR (pushW2R q R))) := by
            rw [hd_eq]; exact ms_add hms1' (ms_one hstepE)
          have hms_tot : multiStep target_tm (evalStackCfg ⟨.mEL, (.o, d) :: rest, R⟩) (d + 2) =
              some (evalStackCfg ⟨.mBR1, L', pushW2R q R⟩) := by
            have hm := ms_add hprev (ms_one hA_step)
            rwa [show (d + 1) + 1 = d + 2 by omega] at hm
          have hdir_tot : GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, (.o, d) :: rest, R⟩) (d + 2) Dir.right :=
            ⟨_, hprev, hA_dir⟩
          have hL_u := half_drop_head_cons specL hA_u (.o, d)
          rcases half_pushW2R_comp q (half_id specR R) with ⟨rdR1, wrR1, pR1, hR1, hrdR1, hwrR1, _⟩
          have hlen_R' : guardedStackBitLen specR R + 2 * q =
              guardedStackBitLen specR (pushW2R q R) := by
            rw [bitLenR_pushW2R]; omega
          refine pack_sound_flip (m := .mEL) (m' := .mBR1) (k := d + 2) (by omega) hv rfl
            hvL' (validR_pushW2R q hvR) hms_tot hdir_tot ?_
          have hj_step := mk_jblu_flipLR (cR' := 1) (k := d + 2) (by omega)
            hL_u hR1 (by simp [recBitLenL_o]; omega) (by omega)
            (fun _ => by omega)
            (fun _ => Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_o]; omega))
          exact hj_step
    | z =>
      have hRne : R ≠ [] := mEL_z_R_ne_nil hv
      cases d with
      | zero =>
        rcases validL_z_next hvL with ⟨d₂, rest₂, rfl, hlt⟩
        have hd₂ := hlt rfl
        match d₂ with
        | 0 =>
          simp only [stepStack, Option.some.injEq] at hs; subst hs
          have h1 : step target_tm (evalStackCfg ⟨.mEL, (.z, 0) :: (.o, 0) :: rest₂, R⟩) =
              some ((ListBlank.cons (1 : Fin 2) (eL rest₂)) <{{(0 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (eR R))) := by
            simp [evalStackCfg, eL_cons_z, eL_cons_o,
              pow_succ_list, pow_zero_list, step_E0, ListBlank.head_cons, ListBlank.tail_cons]
          have h2 : step target_tm ((ListBlank.cons (1 : Fin 2) (eL rest₂)) <{{(0 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (eR R))) =
              some (evalStackCfg ⟨.mEL, rest₂, pushZR 2 R⟩) := by
            simp only [evalStackCfg]
            rw [eR_pushZR]
            simp [step_A1, pow_succ_list, pow_zero_list, ListBlank.head_cons, ListBlank.tail_cons]
          rcases half_pushZR 2 R with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, _⟩
          have hlen_R' : guardedStackBitLen specR R < guardedStackBitLen specR (pushZR 2 R) := by
            rw [bitLenR_pushZR_ne 2 hRne]; omega
          refine pack_sound_same (m := .mEL) (m' := .mEL) (k := 2) (by omega) rfl hv rfl
            (validL_tail (validL_tail hvL)) (validR_pushZR 2 hvR)
            (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, by simp only [ListBlank.head_cons]; rfl⟩ ?_
          have hj_step := mk_jblu_sameL (k := 2) (by omega)
            (half_drop2 specL (.z, 0) (.o, 0) rest₂ (rd := 2) (by rw [recBitLenL_z, recBitLenL_o]))
            hR_u (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_R')) (fun _ => hlen_R')
          exact hj_step
        | 1 =>
          simp only [stepStack] at hs
          cases hstepA : stepAZeroL rest₂ with
          | none => simp [hstepA] at hs
          | some L' =>
            rw [hstepA] at hs; simp only [Option.some.injEq] at hs; subst hs
            have h1 : step target_tm (evalStackCfg ⟨.mEL, (.z, 0) :: (.o, 1) :: rest₂, R⟩) =
                some ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL rest₂))) <{{(0 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (eR R))) := by
              simp [evalStackCfg, eL_cons_z, eL_cons_o,
                pow_succ_list, pow_zero_list, step_E0, ListBlank.head_cons, ListBlank.tail_cons]
            have h2 : step target_tm ((ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL rest₂))) <{{(0 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (eR R))) =
                some ((ListBlank.cons (1 : Fin 2) (eL rest₂)) <{{(4 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (eR R)))) := by
              simp [step_A1, ListBlank.head_cons, ListBlank.tail_cons]
            have h3 : step target_tm ((ListBlank.cons (1 : Fin 2) (eL rest₂)) <{{(4 : Fin 6)}} (ListBlank.cons (0 : Fin 2) (ListBlank.cons (0 : Fin 2) (eR R)))) =
                some (eL rest₂ <{{(0 : Fin 6)}} ListBlank.cons (1 : Fin 2) (eR (pushZR 2 R))) := by
              rw [eR_pushZR]
              simp [step_E1, pow_succ_list, pow_zero_list, ListBlank.head_cons, ListBlank.tail_cons]
            rcases stepAZeroL_props (validL_tail (validL_tail hvL)) hstepA with
              ⟨hvL', hA_tm, ⟨rdA, wrA, pA, hA_u, hrdA, hwrA⟩, hlenA⟩
            rcases hA_tm (ListBlank.cons (1 : Fin 2) (eR (pushZR 2 R))) with ⟨hA_step, hA_dir⟩
            have h123 : multiStep target_tm (evalStackCfg ⟨.mEL, (.z, 0) :: (.o, 1) :: rest₂, R⟩) 3 =
                some (eL rest₂ <{{(0 : Fin 6)}} ListBlank.cons (1 : Fin 2) (eR (pushZR 2 R))) :=
              ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)
            have hL_u := half_drop_head_cons specL (half_drop_head_cons specL hA_u (.o, 1)) (.z, 0)
            rcases half_pushZR 2 R with ⟨rdR1, wrR1, pR1, hR1, hrdR1, hwrR1, _⟩
            have hlen_R' : guardedStackBitLen specR R + 2 = guardedStackBitLen specR (pushZR 2 R) := by
              rw [bitLenR_pushZR_ne 2 hRne]; omega
            refine pack_sound_flip (m := .mEL) (m' := .mBR1) (k := 4) (by omega) hv rfl
              hvL' (validR_pushZR 2 hvR)
              (ms_add h123 (ms_one hA_step)) ⟨_, h123, hA_dir⟩ ?_
            have hj_step := mk_jblu_flipLR (cR' := 1) (k := 4) (by omega) hL_u hR1
              (by simp [recBitLenL_z, recBitLenL_o]; omega) (by omega)
              (fun _ => by omega)
              (fun _ => Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z, recBitLenL_o]; omega))
            exact hj_step
        | _ + 2 => omega
      | succ d' =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        rcases validL_z_next hvL with ⟨d₂, rest₂, rfl, _⟩
        have hv_rest : validL ((.o, d₂) :: rest₂) = true := validL_tail hvL
        have hL_eq : eL ((.z, d' + 1) :: (.o, d₂) :: rest₂) = c0 (c0 (eL (pushZL d' ((.o, d₂) :: rest₂)))) := by
          rw [eL_pushZL, eL_cons_z, pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mEL, (.z, d' + 1) :: (.o, d₂) :: rest₂, R⟩) =
            some (⟨some 0, ⟨0, eL (pushZL d' ((.o, d₂) :: rest₂)), ListBlank.cons (0 : Fin 2) (eR R)⟩⟩) := by
          simp only [evalStackCfg, hL_eq, c0, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_E0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 0, ⟨0, eL (pushZL d' ((.o, d₂) :: rest₂)), ListBlank.cons (0 : Fin 2) (eR R)⟩⟩) =
            some (evalStackCfg ⟨.mBR0, pushOL 1 (pushZL d' ((.o, d₂) :: rest₂)), pushZR 1 R⟩) := by
          rw [step_A0]
          simp only [evalStackCfg, eL_pushOL, eR_pushZR,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
            lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
        rcases half_L_z_dec2 d' _ hvL with ⟨rdL, wrL, pL, hL_u, hrdL, hwrL⟩
        rcases half_pushZR 1 R with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, _⟩
        have hlen_R' : guardedStackBitLen specR R + 1 = guardedStackBitLen specR (pushZR 1 R) := by
          rw [bitLenR_pushZR_ne 1 hRne]; omega
        refine pack_sound_flip (m := .mEL) (m' := .mBR0) (k := 2) (by omega) hv
          (pushZR_one_headOkR R) (validL_pushOL 1 (validL_pushZL d' hv_rest)) (validR_pushZR 1 hvR)
          (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
        have hj_step := mk_jblu_flipLR (cR' := 0) (k := 2) (by omega) hL_u hR_u (by omega) (by omega)
          (fun _ => by omega)
          (fun _ => Or.inr (by
            rw [bitLenL_pushOL, bitLenL_pushZL_ne d' (by simp)]
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_z]; omega))
        exact hj_step


private theorem half_pushZR1_peel_w2 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rdR wrR pR, HalfUpdate specR ((.w2, d) :: rest) (pushZR 1 (peelR .w2 d rest)) rdR wrR pR ∧
      rdR ≤ 6 ∧ wrR ≤ 6 ∧ (pR = true → peelR .w2 d rest ≠ []) := by
  cases d with
  | zero =>
    rcases half_pushZR 1 rest with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, hp1⟩
    have h2 := half_drop_head_cons specR h1_u (.w2, 0)
    exact ⟨2 + rd1, wr1, p1, by simpa [peelR, recBitLenR_w2] using h2, by omega, by omega, fun h => (hp1 h).1⟩
  | succ d' =>
    cases d' with
    | zero =>
      have h1 := half_drop_head_cons specR (half_pushOR_direct 1 rest) (.w2, 1)
      have h2 := half_prepend_cons specR h1 (.z, 1)
      exact ⟨4, 3, false, by simpa [peelR, pushZR, recBitLenR_w2, recBitLenR_z] using h2,
        by omega, by omega, by intro h; cases h⟩
    | succ d'' =>
      have h1 : HalfUpdate specR ((.w2, d'' + 2) :: rest) ((.o, 0) :: (.w2, d'') :: rest)
          4 1 true :=
        Or.inr ⟨[], [(.o, 0)], .w2, d'' + 2, d'', rest, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w2]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_o, strideR_eq, body_lenR_w2]; omega,
          by rw [eq_comm, decide_eq_true_iff]; omega⟩
      have h2 := half_prepend_cons specR h1 (.z, 1)
      refine ⟨4, 3, true, ?_, by omega, by omega, fun _ => by simp [peelR]⟩
      have heq : pushZR 1 (peelR .w2 (d'' + 2) rest) = (.z, 1) :: (.o, 0) :: (.w2, d'') :: rest := rfl
      rw [heq]; simpa [recBitLenR_z] using h2

private theorem half_pushZR1_peel_o (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rdR wrR pR, HalfUpdate specR ((.o, d) :: rest) (pushZR 1 (peelR .o d rest)) rdR wrR pR ∧
      rdR ≤ 6 ∧ wrR ≤ 6 ∧ (pR = true → peelR .o d rest ≠ []) := by
  cases d with
  | zero =>
    rcases half_pushZR 1 rest with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, hp1⟩
    have h2 := half_drop_head_cons specR h1_u (.o, 0)
    exact ⟨1 + rd1, wr1, p1, by simpa [peelR, recBitLenR_o] using h2, by omega, by omega, fun h => (hp1 h).1⟩
  | succ d' =>
    cases d' with
    | zero =>
      have h1 := half_drop_head_cons specR (half_id specR rest) (.o, 1)
      rcases half_pushW2R_comp 1 h1 with ⟨rd', wr', p', hc, hrd, hwr, hp⟩
      exact ⟨rd', wr', p', by simpa [peelR, pushZR] using hc,
        by simp [recBitLenR_o] at hrd; omega, by omega, fun h => by have := hp h; cases this⟩
    | succ d'' =>
      refine ⟨2, 2, true,
        Or.inr ⟨[], [(.w2, 0)], .o, d'' + 2, d'', rest, rfl, by simp [peelR, pushZR, pushW2R], by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_o]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, strideR_eq, body_lenR_o]; omega,
          by rw [eq_comm, decide_eq_true_iff]; omega⟩,
        by omega, by omega, fun _ => by simp [peelR]⟩

private theorem step_mDR_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : SState}
    (hv : evalOneSidedValid guardSpec ⟨.mDR, L, R⟩ = true)
    (hs : stepStack ⟨.mDR, L, R⟩ = some s') :
    StepSoundGoal .mDR L R s' := by
  rcases (evalValid_iff ⟨.mDR, L, R⟩).mp hv with ⟨_, hvL, hvR, _⟩
  cases R with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hs; subst hs
    have h1 : step target_tm (evalStackCfg ⟨.mDR, L, []⟩) = some (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), default⟩⟩) := by
      change step target_tm (⟨some 3, ⟨0, eL L, default⟩⟩) = _; exact step_D0 (eL L) default
    have h2 : step target_tm (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), default⟩⟩) = some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), default⟩⟩) :=
      step_A0 (ListBlank.cons (1 : Fin 2) (eL L)) default
    have h3 : step target_tm (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), default⟩⟩) =
        some (evalStackCfg ⟨.mCL, pushOL 2 L, []⟩) := by
      rw [step_B0]
      simp [evalStackCfg, eL_pushOL, eR_nil, lb_zero_cons_default,
        pow_succ_list, pow_zero_list]
    have h12 : multiStep target_tm (evalStackCfg ⟨.mDR, L, []⟩) 2 =
        some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), default⟩⟩) := ms_add (ms_one h1) (ms_one h2)
    refine pack_sound_flip (m := .mDR) (m' := .mCL) (k := 3) (by omega) hv rfl
      (validL_pushOL 2 hvL) rfl (ms_add h12 (ms_one h3)) ⟨_, h12, rfl⟩ ?_
    have hj_step := mk_jblu_flipRL (cR := 0) (k := 3) (by omega) (half_pushOL_direct 2 L) (half_id specR [])
      (by omega) (by omega) (by intro h; cases h) (by intro h; cases h)
    exact hj_step
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      rcases sweep_D_ones d (eL L) (eR rest) with ⟨hms, hdir⟩
      have hms' : multiStep target_tm (evalStackCfg ⟨.mDR, L, (.o, d) :: rest⟩) (d + 1) =
          some (evalStackCfg ⟨.mDR, pushZL (d + 1) L, rest⟩) := by
        simpa [evalStackCfg, eR_cons_o, eL_pushZL] using hms
      have hdir' : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, L, (.o, d) :: rest⟩) (d + 1) Dir.right := by
        simpa [evalStackCfg, eR_cons_o] using hdir
      rcases half_pushZL (d + 1) L with ⟨rdL, wrL, pL, hL_u, hrdL, hwrL, hpL⟩
      have hmono : pushZL (d + 1) L = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL (pushZL (d + 1) L) := by
        cases L with
        | nil => left; rfl
        | cons _ _ => right; rw [bitLenL_pushZL_ne (d + 1) (by simp)]; omega
      refine pack_sound_same (m := .mDR) (m' := .mDR) (k := d + 1) (by omega) rfl hv rfl
        (validL_pushZL (d + 1) hvL) (validR_tail hvR) hms' hdir' ?_
      have hj_step := mk_jblu_sameR (cR := 0) (cR' := 0) (k := d + 1) (by omega) hL_u
        (half_drop1 specR (.o, d) rest (recBitLenR_o d))
        (by omega) (by omega) hmono (fun hp => by rw [bitLenL_pushZL_ne (d + 1) (hpL hp).1]; omega)
      exact hj_step
    | w2 =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hpeel_e : eR ((.w2, d) :: rest) = ListBlank.cons (0 : Fin 2) (ListBlank.cons 1 (eR (peelR .w2 d rest))) := by
        rw [← eR_peelR .w2 d rest]; rfl
      have h1 : step target_tm (evalStackCfg ⟨.mDR, L, (.w2, d) :: rest⟩) =
          some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), eR (peelR .w2 d rest)⟩⟩) := by
        simp only [evalStackCfg, hpeel_e, ListBlank.head_cons, ListBlank.tail_cons]
        rw [step_D0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
      have h2 : step target_tm (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), eR (peelR .w2 d rest)⟩⟩) =
          some (evalStackCfg ⟨.mEL, pushOL 1 L, pushZR 1 (peelR .w2 d rest)⟩) := by
        rw [step_A1]
        simp only [evalStackCfg, eL_pushOL, eR_pushZR,
          pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
          lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
      rcases half_pushZR1_peel_w2 d rest with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, hpRne⟩
      refine pack_sound_flip (m := .mDR) (m' := .mEL) (k := 2) (by omega) hv rfl
        (validL_pushOL 1 hvL) (validR_pushZR 1 (validR_peel_w2 hvR))
        (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
      have hj_step := mk_jblu_flipRL (cR := 0) (k := 2) (by omega) (half_pushOL_direct 1 L) hR_u
        (by omega) (by omega) (by intro h; cases h) (fun hp => Or.inr (by
          have hbl := @bitLenR_peelR .w2 d rest; rw [body_lenR_w2] at hbl
          rw [bitLenL_pushOL, bitLenR_pushZR_ne 1 (hpRne hp)]; omega))
      exact hj_step
    | w4 =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hpeel_e : eR ((.w4, d) :: rest) = ListBlank.cons (0 : Fin 2) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .w4 d rest))))) := by
        rw [← eR_peelR .w4 d rest]; rfl
      have h1 : step target_tm (evalStackCfg ⟨.mDR, L, (.w4, d) :: rest⟩) =
          some (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .w4 d rest)))⟩⟩) := by
        simp only [evalStackCfg, hpeel_e, ListBlank.head_cons, ListBlank.tail_cons]
        rw [step_D0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
      have h2 : step target_tm (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .w4 d rest)))⟩⟩) =
          some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 1 (eR (peelR .w4 d rest))⟩⟩) := by
        rw [step_A0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
      have h3 : step target_tm (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 1 (eR (peelR .w4 d rest))⟩⟩) =
          some (evalStackCfg ⟨.mCL, pushOL 2 L, pushW2R 1 (peelR .w4 d rest)⟩) := by
        rw [step_B0]
        simp only [evalStackCfg, eL_pushOL, eR_pushW2R,
          pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
          lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
      have h12 : multiStep target_tm (evalStackCfg ⟨.mDR, L, (.w4, d) :: rest⟩) 2 =
          some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 1 (eR (peelR .w4 d rest))⟩⟩) :=
        ms_add (ms_one h1) (ms_one h2)
      rcases half_peelR .w4 d rest with ⟨rd1, p1, h1_u, hrd1⟩
      rcases half_pushW2R_comp 1 h1_u with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, _⟩
      refine pack_sound_flip (m := .mDR) (m' := .mCL) (k := 3) (by omega) hv rfl
        (validL_pushOL 2 hvL) (validR_pushW2R 1 (validR_peel_w4 hvR))
        (ms_add h12 (ms_one h3)) ⟨_, h12, rfl⟩ ?_
      have hj_step := mk_jblu_flipRL (cR := 0) (k := 3) (by omega) (half_pushOL_direct 2 L) hR_u
        (by rw [body_lenR_w4] at hrd1; omega) (by omega) (by intro h; cases h) (fun _ => Or.inr (by
          have hbl := @bitLenR_peelR .w4 d rest; rw [body_lenR_w4] at hbl
          rw [bitLenL_pushOL, bitLenR_pushW2R]; omega))
      exact hj_step
    | z =>
      rcases validR_z_next hvR with ⟨hd0, hd2, d₂, rest₂, rfl⟩
      match d with
      | 0 => exact (hd0 rfl).elim
      | 2 => exact (hd2 rfl).elim
      | 1 =>
        cases d₂ with
        | succ _ => simp [stepStack] at hs
        | zero =>
          simp only [stepStack, Option.some.injEq] at hs; subst hs
          have h1 : step target_tm (evalStackCfg ⟨.mDR, L, (.z, 1) :: (.o, 0) :: rest₂⟩) =
              some (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons (1 : Fin 2) (eR rest₂)⟩⟩) := by
            simp only [evalStackCfg]
            rw [eR_cons_z, eR_cons_o]
            simp only [pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil,
              ListBlank.head_cons, ListBlank.tail_cons]
            rw [step_D0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
          have h2 : step target_tm (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons (1 : Fin 2) (eR rest₂)⟩⟩) =
              some (evalStackCfg ⟨.mBR1, pushOL 2 L, rest₂⟩) := by
            rw [step_A0]
            simp only [evalStackCfg, eL_pushOL, pow_succ_list, pow_zero_list,
              List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
          refine pack_sound_same (m := .mDR) (m' := .mBR1) (k := 2) (by omega) rfl hv rfl
            (validL_pushOL 2 hvL) (validR_tail (validR_tail hvR))
            (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
          have hj_step := mk_jblu_sameR (cR := 0) (cR' := 1) (k := 2) (by omega) (half_pushOL_direct 2 L)
            (half_drop2 specR (.z, 1) (.o, 0) rest₂ (rd := 3) (by rw [recBitLenR_z, recBitLenR_o]))
            (by omega) (by omega) (Or.inr (by rw [bitLenL_pushOL]; omega)) (by intro h; cases h)
          exact hj_step
      | d' + 3 =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        have hR_eq : eR ((.z, d' + 3) :: (.o, d₂) :: rest₂) =
            ListBlank.cons (0 : Fin 2) (ListBlank.cons 0 (eR (pushZR (d' + 2) ((.o, d₂) :: rest₂)))) := by
          rw [eR_pushZR, eR_cons_z, pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mDR, L, (.z, d' + 3) :: (.o, d₂) :: rest₂⟩) =
            some (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), eR (pushZR (d' + 2) ((.o, d₂) :: rest₂))⟩⟩) := by
          simp only [evalStackCfg, hR_eq, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_D0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), eR (pushZR (d' + 2) ((.o, d₂) :: rest₂))⟩⟩) =
            some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), (([0] : List (Fin 2)) ^ (d' + 1) +> eR ((.o, d₂) :: rest₂))⟩⟩) := by
          rw [step_A0, eR_pushZR]
          simp [pow_succ_list, ListBlank.head_cons, ListBlank.tail_cons]
        have h3 : step target_tm (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), (([0] : List (Fin 2)) ^ (d' + 1) +> eR ((.o, d₂) :: rest₂))⟩⟩) =
            some (evalStackCfg ⟨.mCL, pushOL 2 L, pushZR (d' + 2) ((.o, d₂) :: rest₂)⟩) := by
          rw [step_B0]
          simp only [evalStackCfg, eL_pushOL, eR_pushZR,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
            lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
        have h12 : multiStep target_tm (evalStackCfg ⟨.mDR, L, (.z, d' + 3) :: (.o, d₂) :: rest₂⟩) 2 =
            some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), (([0] : List (Fin 2)) ^ (d' + 1) +> eR ((.o, d₂) :: rest₂))⟩⟩) :=
          ms_add (ms_one h1) (ms_one h2)
        rcases half_R_z_dec (d' + 2) (d' + 3) ((.o, d₂) :: rest₂) (by omega) (by omega) hvR with
          ⟨rdR, wrR, pR, hR_u, hrdR, hwrR⟩
        refine pack_sound_flip (m := .mDR) (m' := .mCL) (k := 3) (by omega) hv rfl
          (validL_pushOL 2 hvL) (validR_pushZR (d' + 2) (validR_tail hvR))
          (ms_add h12 (ms_one h3)) ⟨_, h12, rfl⟩ ?_
        have hj_step := mk_jblu_flipRL (cR := 0) (k := 3) (by omega) (half_pushOL_direct 2 L) hR_u
          (by omega) (by omega) (by intro h; cases h) (fun _ => Or.inr (by
            rw [bitLenL_pushOL, bitLenR_pushZR_ne (d' + 2) (by simp)]
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]; omega))
        exact hj_step
-- `step_mBR0_sound, step_mBR1_sound`, `step_mAR_sound`, `one_sided_word_stack_step_sound`, `one_sided_word_stack_halt_sound`

private theorem step_mBR0_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : SState}
    (hv : evalOneSidedValid guardSpec ⟨.mBR0, L, R⟩ = true)
    (hs : stepStack ⟨.mBR0, L, R⟩ = some s') :
    StepSoundGoal .mBR0 L R s' := by
  rcases (evalValid_iff ⟨.mBR0, L, R⟩).mp hv with ⟨hhR, hvL, hvR, _⟩
  cases R with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hs; subst hs
    have h1 : step target_tm (evalStackCfg ⟨.mBR0, L, []⟩) = some (evalStackCfg ⟨.mCL, L, []⟩) := by
      change step target_tm (⟨some 1, ⟨0, eL L, default⟩⟩) =
        some (⟨some 2, ⟨(eL L).head, (eL L).tail, default⟩⟩)
      rw [step_B0, lb_zero_cons_default]
    refine pack_sound_flip (m := .mBR0) (m' := .mCL) (k := 1) (by omega) hv rfl hvL rfl
      (ms_one h1) ⟨_, rfl, rfl⟩ ?_
    have hj_step := mk_jblu_flipRL (cR := 0) (k := 1) (by omega) (half_id specL L) (half_id specR [])
      (by omega) (by omega) (by intro h; cases h) (by intro h; cases h)
    exact hj_step
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o => simp [headOkR] at hhR
    | z =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hhd : (eR ((.z, d) :: rest)).head = 0 := eR_head_z d rest
      have h1 : step target_tm (evalStackCfg ⟨.mBR0, L, (.z, d) :: rest⟩) =
          some (evalStackCfg ⟨.mCL, L, (.z, d) :: rest⟩) := by
        simp only [evalStackCfg, hhd]
        rw [step_B0, ← hhd, ListBlank.cons_head_tail]
      refine pack_sound_flip (m := .mBR0) (m' := .mCL) (k := 1) (by omega) hv rfl hvL hvR
        (ms_one h1) ⟨_, rfl, by simp only [evalStackCfg, hhd]; rfl⟩ ?_
      have hj_step := mk_jblu_flipRL (cR := 0) (k := 1) (by omega) (half_id specL L) (half_id specR ((.z, d) :: rest))
        (by omega) (by omega) (by intro h; cases h) (by intro h; cases h)
      exact hj_step
    | w2 =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hhd : (eR ((.w2, d) :: rest)).head = 0 := eR_head_w2 d rest
      have h1 : step target_tm (evalStackCfg ⟨.mBR0, L, (.w2, d) :: rest⟩) =
          some (evalStackCfg ⟨.mCL, L, (.w2, d) :: rest⟩) := by
        simp only [evalStackCfg, hhd]
        rw [step_B0, ← hhd, ListBlank.cons_head_tail]
      refine pack_sound_flip (m := .mBR0) (m' := .mCL) (k := 1) (by omega) hv rfl hvL hvR
        (ms_one h1) ⟨_, rfl, by simp only [evalStackCfg, hhd]; rfl⟩ ?_
      have hj_step := mk_jblu_flipRL (cR := 0) (k := 1) (by omega) (half_id specL L) (half_id specR ((.w2, d) :: rest))
        (by omega) (by omega) (by intro h; cases h) (by intro h; cases h)
      exact hj_step
    | w4 =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hhd : (eR ((.w4, d) :: rest)).head = 0 := eR_head_w4 d rest
      have h1 : step target_tm (evalStackCfg ⟨.mBR0, L, (.w4, d) :: rest⟩) =
          some (evalStackCfg ⟨.mCL, L, (.w4, d) :: rest⟩) := by
        simp only [evalStackCfg, hhd]
        rw [step_B0, ← hhd, ListBlank.cons_head_tail]
      refine pack_sound_flip (m := .mBR0) (m' := .mCL) (k := 1) (by omega) hv rfl hvL hvR
        (ms_one h1) ⟨_, rfl, by simp only [evalStackCfg, hhd]; rfl⟩ ?_
      have hj_step := mk_jblu_flipRL (cR := 0) (k := 1) (by omega) (half_id specL L) (half_id specR ((.w4, d) :: rest))
        (by omega) (by omega) (by intro h; cases h) (by intro h; cases h)
      exact hj_step

private theorem step_mBR1_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : SState}
    (hv : evalOneSidedValid guardSpec ⟨.mBR1, L, R⟩ = true)
    (hs : stepStack ⟨.mBR1, L, R⟩ = some s') :
    StepSoundGoal .mBR1 L R s' := by
  rcases (evalValid_iff ⟨.mBR1, L, R⟩).mp hv with ⟨_, hvL, hvR, _⟩
  have hLne : L ≠ [] := mBR1_L_ne_nil hv
  cases R with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hs; subst hs
    have h1 : step target_tm (evalStackCfg ⟨.mBR1, L, []⟩) =
        some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), default⟩⟩) := by
      simp only [evalStackCfg, eR_nil, ListBlank.head_cons, ListBlank.tail_cons]
      exact step_B1 (eL L) default
    have h2 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), default⟩⟩) =
        some (evalStackCfg ⟨.mDR, pushOL 1 (pushZL 1 L), []⟩) := by
      rw [step_F0]
      simp only [evalStackCfg, eL_pushOL, eL_pushZL, eR_nil,
        pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
    rcases half_pushZL 1 L with ⟨rdL1, wrL1, pL1, hL1, hrdL1, hwrL1, _⟩
    have hL_u : HalfUpdate specL L (pushOL 1 (pushZL 1 L)) rdL1 (1 + wrL1) pL1 := by
      rw [pushOL_after_pushZL 0 0 L]
      simpa [recBitLenL_o] using half_prepend_cons specL hL1 (.o, 0)
    have hlen_L : guardedStackBitLen specL L < guardedStackBitLen specL (pushOL 1 (pushZL 1 L)) := by
      rw [bitLenL_pushOL, bitLenL_pushZL_ne 1 hLne]; omega
    refine pack_sound_same (m := .mBR1) (m' := .mDR) (k := 2) (by omega) rfl hv rfl
      (validL_pushOL 1 (validL_pushZL 1 hvL)) rfl
      (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
    have hj_step := mk_jblu_sameR (cR := 1) (cR' := 0) (k := 2) (by omega) hL_u (half_id specR [])
      (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_L)) (fun _ => hlen_L)
    exact hj_step
  | cons f₂ rest₂ =>
    rcases f₂ with ⟨t₂, d₂⟩
    cases t₂ with
    | o => simp [stepStack] at hs
    | w4 =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      rcases sweep_B_w4 d₂ (eL L) (ListBlank.cons (1 : Fin 2) (eR rest₂)) with ⟨hms, hdir⟩
      have hR_in : ListBlank.cons (1 : Fin 2) (eR ((.w4, d₂) :: rest₂)) =
          (([1, 0, 0, 0] : List (Fin 2)) ^ (d₂ + 1) +> (ListBlank.cons (1 : Fin 2) (eR rest₂))) := by
        rw [eR_cons_w4]
        change [1] +> (([0, 0, 0, 1] : List (Fin 2)) ^ (d₂ + 1) +> eR rest₂) = _
        rw [← lb_append_assoc, w1000_pow_eq (d₂ + 1), lb_append_assoc]; rfl
      have hL_out : (([1, 1, 1, 0] : List (Fin 2)) ^ (d₂ + 1) +> eL L) =
          eL (pushOL 3 (pushWL d₂ (pushZL 1 L))) := by
        rw [w1110_pow_eq d₂, eL_pushOL, eL_pushWL, eL_pushZL]
        simp only [lb_append_assoc]; rfl
      have hms' : multiStep target_tm (evalStackCfg ⟨.mBR1, L, (.w4, d₂) :: rest₂⟩) (4 * (d₂ + 1)) =
          some (evalStackCfg ⟨.mBR1, pushOL 3 (pushWL d₂ (pushZL 1 L)), rest₂⟩) := by
        simpa [evalStackCfg, hR_in, hL_out] using hms
      have hdir' : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR1, L, (.w4, d₂) :: rest₂⟩) (4 * (d₂ + 1)) Dir.right := by
        simpa [evalStackCfg, hR_in] using hdir
      rcases half_pushZL 1 L with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, _⟩
      rcases half_pushWL_comp d₂ h1_u with ⟨rd2, wr2, p2, h2_u, hrd2, hwr2, _⟩
      rcases half_pushOL_comp 3 h2_u with ⟨rd3, wr3, p3, h3_u, hrd3, hwr3, _⟩
      have hlen_L : guardedStackBitLen specL L < guardedStackBitLen specL (pushOL 3 (pushWL d₂ (pushZL 1 L))) := by
        rw [bitLenL_pushOL, bitLenL_pushWL, bitLenL_pushZL_ne 1 hLne]; omega
      refine pack_sound_same (m := .mBR1) (m' := .mBR1) (k := 4 * (d₂ + 1)) (by omega) rfl hv rfl
        (validL_pushOL 3 (validL_pushWL d₂ (validL_pushZL 1 hvL)))
        (validR_tail hvR) hms' hdir' ?_
      have hj_step := mk_jblu_sameR (cR := 1) (cR' := 1) (k := 4 * (d₂ + 1)) (by omega) h3_u
        (half_drop1 specR (.w4, d₂) rest₂ (recBitLenR_w4 d₂))
        (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_L)) (fun _ => hlen_L)
      exact hj_step
    | w2 =>
      cases d₂ with
      | zero =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        have h1 : step target_tm (evalStackCfg ⟨.mBR1, L, (.w2, 0) :: rest₂⟩) =
            some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), ListBlank.cons (1 : Fin 2) (eR rest₂)⟩⟩) := by
          simp only [evalStackCfg, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_B1, eR_cons_w2, pow_succ_list, pow_zero_list]
          simp only [List.cons_append, List.nil_append, lb_append_cons, lb_append_nil,
            ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), ListBlank.cons (1 : Fin 2) (eR rest₂)⟩⟩) =
            some (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), eR rest₂⟩⟩) := by
          rw [step_F0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h3 : step target_tm (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), eR rest₂⟩⟩) =
            some (evalStackCfg ⟨.mDR, pushZL 1 (pushOL 1 (pushZL 1 L)), rest₂⟩) := by
          rw [step_D1]
          simp only [evalStackCfg, eL_pushZL, eL_pushOL,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
        have h12 : multiStep target_tm (evalStackCfg ⟨.mBR1, L, (.w2, 0) :: rest₂⟩) 2 =
            some (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), eR rest₂⟩⟩) :=
          ms_add (ms_one h1) (ms_one h2)
        rcases half_pushZL 1 L with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, _⟩
        have hL_u : HalfUpdate specL L (pushZL 1 (pushOL 1 (pushZL 1 L))) rd1 (2 + wr1) p1 := by
          rw [pushZL1_after_pushOL1_of_pushZL]
          have h := half_prepend_cons specL (half_prepend_cons specL h1_u (.o, 0)) (.z, 0)
          have hwr : guardedFrameBitLen specL (.z, 0) + (guardedFrameBitLen specL (.o, 0) + wr1) = 2 + wr1 := by
            rw [recBitLenL_z, recBitLenL_o]; omega
          rwa [hwr] at h
        have hlen_L : guardedStackBitLen specL L < guardedStackBitLen specL (pushZL 1 (pushOL 1 (pushZL 1 L))) := by
          rw [bitLenL_pushZL_ne 1 (pushOL_ne_nil 0 _), bitLenL_pushOL, bitLenL_pushZL_ne 1 hLne]; omega
        refine pack_sound_same (m := .mBR1) (m' := .mDR) (k := 3) (by omega) rfl hv rfl
          (validL_pushZL 1 (validL_pushOL 1 (validL_pushZL 1 hvL))) (validR_tail hvR)
          (ms_add h12 (ms_one h3)) ⟨_, h12, rfl⟩ ?_
        have hj_step := mk_jblu_sameR (cR := 1) (cR' := 0) (k := 3) (by omega) hL_u
          (half_drop1 specR (.w2, 0) rest₂ (recBitLenR_w2 0))
          (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_L)) (fun _ => hlen_L)
        exact hj_step
      | succ d₂' =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        set rem₂ := match d₂' with | 0 => rest₂ | d' + 1 => (.w2, d') :: rest₂
        have hR_peel : eR ((.w2, d₂' + 1) :: rest₂) =
            ListBlank.cons (0 : Fin 2) (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (eR rem₂)))) := by
          cases d₂' with
          | zero =>
            simp only [rem₂, eR_cons_w2, pow_succ_list, pow_zero_list,
              List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
          | succ d'' =>
            dsimp only [rem₂]
            rw [eR_cons_w2, eR_cons_w2]
            rw [pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mBR1, L, (.w2, d₂' + 1) :: rest₂⟩) =
            some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (eR rem₂)))⟩⟩) := by
          simp only [evalStackCfg, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_B1, hR_peel]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (eR rem₂)))⟩⟩) =
            some (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), ListBlank.cons 0 (ListBlank.cons 1 (eR rem₂))⟩⟩) := by
          rw [step_F0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h3 : step target_tm (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), ListBlank.cons 0 (ListBlank.cons 1 (eR rem₂))⟩⟩) =
            some (⟨some 3, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L))), ListBlank.cons 1 (eR rem₂)⟩⟩) := by
          rw [step_D1]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h4 : step target_tm (⟨some 3, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L))), ListBlank.cons 1 (eR rem₂)⟩⟩) =
            some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)))), eR rem₂⟩⟩) := by
          rw [step_D0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h5 : step target_tm (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)))), eR rem₂⟩⟩) =
            some (evalStackCfg ⟨.mEL, pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 L))), pushZR 1 rem₂⟩) := by
          rw [step_A1]
          simp only [evalStackCfg, eL_pushOL, eL_pushZL, eR_pushZR,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
        have h1234 : multiStep target_tm (evalStackCfg ⟨.mBR1, L, (.w2, d₂' + 1) :: rest₂⟩) 4 =
            some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)))), eR rem₂⟩⟩) :=
          ms_add (ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)) (ms_one h4)
        have hv_rem₂ : validR rem₂ = true := by
          cases d₂' with
          | zero => exact validR_tail hvR
          | succ _ => exact validR_peel_w2 (validR_peel_w2 hvR)
        rcases half_pushZL 1 L with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, _⟩
        have hL_u : HalfUpdate specL L (pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 L)))) rd1 (3 + wr1) p1 := by
          rw [pushOL1_after_pushZL1_pushOL1_pushZL]
          have h := half_prepend_cons specL (half_prepend_cons specL (half_prepend_cons specL h1_u (.o, 0)) (.z, 0)) (.o, 0)
          have hwr : guardedFrameBitLen specL (.o, 0) + (guardedFrameBitLen specL (.z, 0) + (guardedFrameBitLen specL (.o, 0) + wr1)) = 3 + wr1 := by
            rw [recBitLenL_z, recBitLenL_o]; omega
          rwa [hwr] at h
        have hlen_L : guardedStackBitLen specL L + 4 =
            guardedStackBitLen specL (pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 L)))) := by
          rw [bitLenL_pushOL, bitLenL_pushZL_ne 1 (pushOL_ne_nil 0 _), bitLenL_pushOL, bitLenL_pushZL_ne 1 hLne]; omega
        have hhalfR : ∃ rdR wrR pR, HalfUpdate specR ((.w2, d₂' + 1) :: rest₂) (pushZR 1 rem₂) rdR wrR pR ∧
            rdR ≤ 8 ∧ wrR ≤ 6 ∧ (pR = true → rem₂ ≠ []) := by
          cases d₂' with
          | zero =>
            rcases half_pushZR 1 rest₂ with ⟨rdR1, wrR1, pR1, hR1, hrdR1, hwrR1, hpR1⟩
            have hR2 := half_drop_head_cons specR hR1 (.w2, 1)
            exact ⟨4 + rdR1, wrR1, pR1, by simpa [rem₂, recBitLenR_w2] using hR2,
              by omega, by omega, fun h => (hpR1 h).1⟩
          | succ d'' =>
            cases d'' with
            | zero =>
              have hR1 := half_drop_head_cons specR (half_pushOR_direct 1 rest₂) (.w2, 2)
              have hR2 := half_prepend_cons specR hR1 (.z, 1)
              exact ⟨6, 3, false, by simpa [rem₂, pushZR, peelR, recBitLenR_w2, recBitLenR_z] using hR2,
                by omega, by omega, by intro h; cases h⟩
            | succ d''' =>
              have hR1 : HalfUpdate specR ((.w2, d''' + 3) :: rest₂)
                  ((.z, 1) :: (.o, 0) :: (.w2, d''') :: rest₂) 6 3 true :=
                Or.inr ⟨[], [(.z, 1), (.o, 0)], .w2, d''' + 3, d''', rest₂, rfl, rfl, by decide,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w2]; omega,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, recBitLenR_o, strideR_eq, body_lenR_w2]; omega,
                  by rw [eq_comm, decide_eq_true_iff]; omega⟩
              exact ⟨6, 3, true, by simpa [rem₂, pushZR, peelR, pushOR] using hR1,
                by omega, by omega, fun _ => by simp [rem₂]⟩
        rcases hhalfR with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, hpRne⟩
        refine pack_sound_flip (m := .mBR1) (m' := .mEL) (k := 5) (by omega) hv rfl
          (validL_pushOL 1 (validL_pushZL 1 (validL_pushOL 1 (validL_pushZL 1 hvL))))
          (validR_pushZR 1 hv_rem₂) (ms_add h1234 (ms_one h5)) ⟨_, h1234, rfl⟩ ?_
        have hj_step := mk_jblu_flipRL (cR := 1) (k := 5) (by omega) hL_u hR_u (by omega) (by omega)
          (fun _ => by omega) (fun hp => Or.inr (by
            rw [bitLenR_pushZR_ne 1 (hpRne hp)]
            have hbl_rem : guardedStackBitLen specR rem₂ + 4 =
                guardedStackBitLen specR ((.w2, d₂' + 1) :: rest₂) := by
              cases d₂' <;> simp only [rem₂, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2] <;> omega
            omega))
        exact hj_step
    | z =>
      rcases validR_z_next hvR with ⟨hd0, hd2, d₃, rest₃, rfl⟩
      match d₂ with
      | 0 => exact (hd0 rfl).elim
      | 2 => exact (hd2 rfl).elim
      | 1 =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        have hpeel_e : eR ((.o, d₃) :: rest₃) = ListBlank.cons (1 : Fin 2) (eR (peelR .o d₃ rest₃)) := by
          rw [← eR_peelR .o d₃ rest₃]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mBR1, L, (.z, 1) :: (.o, d₃) :: rest₃⟩) =
            some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .o d₃ rest₃)))⟩⟩) := by
          simp only [evalStackCfg, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_B1, eR_cons_z, hpeel_e]
          simp only [pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
            lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .o d₃ rest₃)))⟩⟩) =
            some (⟨some 3, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), ListBlank.cons 1 (eR (peelR .o d₃ rest₃))⟩⟩) := by
          rw [step_F0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h3 : step target_tm (⟨some 3, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), ListBlank.cons 1 (eR (peelR .o d₃ rest₃))⟩⟩) =
            some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L))), eR (peelR .o d₃ rest₃)⟩⟩) := by
          rw [step_D0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h4 : step target_tm (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L))), eR (peelR .o d₃ rest₃)⟩⟩) =
            some (evalStackCfg ⟨.mEL, pushOL 2 (pushZL 1 L), pushZR 1 (peelR .o d₃ rest₃)⟩) := by
          rw [step_A1]
          simp only [evalStackCfg, eL_pushOL, eL_pushZL, eR_pushZR,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
        have h123 : multiStep target_tm (evalStackCfg ⟨.mBR1, L, (.z, 1) :: (.o, d₃) :: rest₃⟩) 3 =
            some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L))), eR (peelR .o d₃ rest₃)⟩⟩) :=
          ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)
        rcases half_pushZL 1 L with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, _⟩
        have hL_u : HalfUpdate specL L (pushOL 2 (pushZL 1 L)) rd1 (2 + wr1) p1 := by
          rw [pushOL_after_pushZL 1 0 L]
          simpa [recBitLenL_o] using half_prepend_cons specL h1_u (.o, 1)
        have hlen_L : guardedStackBitLen specL L + 3 = guardedStackBitLen specL (pushOL 2 (pushZL 1 L)) := by
          rw [bitLenL_pushOL, bitLenL_pushZL_ne 1 hLne]; omega
        rcases half_pushZR1_peel_o d₃ rest₃ with ⟨rdR1, wrR1, pR, hR1, hrdR1, hwrR1, hpRne⟩
        have hR_u := half_drop_head_cons specR hR1 (.z, 1)
        refine pack_sound_flip (m := .mBR1) (m' := .mEL) (k := 4) (by omega) hv rfl
          (validL_pushOL 2 (validL_pushZL 1 hvL))
          (validR_pushZR 1 (validR_peel_o (validR_tail hvR)))
          (ms_add h123 (ms_one h4)) ⟨_, h123, rfl⟩ ?_
        have hj_step := mk_jblu_flipRL (cR := 1) (k := 4) (by omega) hL_u hR_u
          (by simp [recBitLenR_z]; omega) (by omega)
          (fun _ => by omega) (fun hp => Or.inr (by
            have hbl := @bitLenR_peelR .o d₃ rest₃; rw [body_lenR_o] at hbl
            rw [bitLenR_pushZR_ne 1 (hpRne hp)]
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z] at hbl ⊢; omega))
        exact hj_step
      | d₂' + 3 =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        have hR_z : eR ((.z, d₂' + 3) :: (.o, d₃) :: rest₃) =
            ListBlank.cons (0 : Fin 2) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
              ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))))) := by
          rw [eR_cons_z, pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc,
              pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mBR1, L, (.z, d₂' + 3) :: (.o, d₃) :: rest₃⟩) =
            some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
              ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))))⟩⟩) := by
          simp only [evalStackCfg, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_B1, hR_z]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
              ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))))⟩⟩) =
            some (⟨some 3, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), ListBlank.cons 0 (ListBlank.cons 0
              ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))))⟩⟩) := by
          rw [step_F0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h3 : step target_tm (⟨some 3, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)), ListBlank.cons 0 (ListBlank.cons 0
              ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))))⟩⟩) =
            some (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L))), ListBlank.cons 0
              ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))⟩⟩) := by
          rw [step_D0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h4 : step target_tm (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L))), ListBlank.cons 0
              ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))⟩⟩) =
            some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)))),
              (([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))⟩⟩) := by
          rw [step_A0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h5 : step target_tm (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)))),
              (([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))⟩⟩) =
            some (evalStackCfg ⟨.mCL, pushOL 3 (pushZL 1 L), pushZR (d₂' + 1) ((.o, d₃) :: rest₃)⟩) := by
          rw [step_B0]
          simp only [evalStackCfg, eL_pushOL, eL_pushZL, eR_pushZR,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
        have h1234 : multiStep target_tm (evalStackCfg ⟨.mBR1, L, (.z, d₂' + 3) :: (.o, d₃) :: rest₃⟩) 4 =
            some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (eL L)))),
              (([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))⟩⟩) :=
          ms_add (ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)) (ms_one h4)
        rcases half_pushZL 1 L with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, _⟩
        have hL_u : HalfUpdate specL L (pushOL 3 (pushZL 1 L)) rd1 (3 + wr1) p1 := by
          rw [pushOL_after_pushZL 2 0 L]
          simpa [recBitLenL_o] using half_prepend_cons specL h1_u (.o, 2)
        have hlen_L : guardedStackBitLen specL L + 4 = guardedStackBitLen specL (pushOL 3 (pushZL 1 L)) := by
          rw [bitLenL_pushOL, bitLenL_pushZL_ne 1 hLne]; omega
        rcases half_R_z_dec (d₂' + 1) (d₂' + 3) ((.o, d₃) :: rest₃) (by omega) (by omega) hvR with
          ⟨rdR1, wrR1, pR, hR_u, hrdR1, hwrR1⟩
        refine pack_sound_flip (m := .mBR1) (m' := .mCL) (k := 5) (by omega) hv rfl
          (validL_pushOL 3 (validL_pushZL 1 hvL))
          (validR_pushZR (d₂' + 1) (validR_tail hvR))
          (ms_add h1234 (ms_one h5)) ⟨_, h1234, rfl⟩ ?_
        have hj_step := mk_jblu_flipRL (cR := 1) (k := 5) (by omega) hL_u hR_u
          (by omega) (by omega)
          (fun _ => by omega) (fun _ => Or.inr (by
            rw [bitLenR_pushZR_ne (d₂' + 1) (by simp)]
            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]; omega))
        exact hj_step


private theorem step_mAR_sound {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : SState}
    (hv : evalOneSidedValid guardSpec ⟨.mAR, L, R⟩ = true)
    (hs : stepStack ⟨.mAR, L, R⟩ = some s') :
    StepSoundGoal .mAR L R s' := by
  rcases (evalValid_iff ⟨.mAR, L, R⟩).mp hv with ⟨_, hvL, hvR, _⟩
  cases R with
  | nil =>
    simp only [stepStack, Option.some.injEq] at hs; subst hs
    have h1 : step target_tm (evalStackCfg ⟨.mAR, L, []⟩) = some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), default⟩⟩) := by
      change step target_tm (⟨some 0, ⟨0, eL L, default⟩⟩) = _; exact step_A0 (eL L) default
    have h2 : step target_tm (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), default⟩⟩) =
        some (evalStackCfg ⟨.mCL, pushOL 1 L, []⟩) := by
      rw [step_B0, lb_zero_cons_default]
      simp [evalStackCfg, eL_pushOL, eR_nil,
        pow_succ_list, pow_zero_list]
    refine pack_sound_flip (m := .mAR) (m' := .mCL) (k := 2) (by omega) hv rfl
      (validL_pushOL 1 hvL) rfl (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
    have hj_step := mk_jblu_flipRL (cR := 0) (k := 2) (by omega) (half_pushOL_direct 1 L) (half_id specR [])
      (by omega) (by omega) (by intro h; cases h) (by intro h; cases h)
    exact hj_step
  | cons f rest =>
    rcases f with ⟨t, d⟩
    cases t with
    | o =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hpeel_e : eR ((.o, d) :: rest) = ListBlank.cons (1 : Fin 2) (eR (peelR .o d rest)) := by
        rw [← eR_peelR .o d rest]; rfl
      have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.o, d) :: rest⟩) =
          some (evalStackCfg ⟨.mEL, L, pushZR 1 (peelR .o d rest)⟩) := by
        simp only [evalStackCfg, hpeel_e, ListBlank.head_cons, ListBlank.tail_cons]
        rw [step_A1, eR_pushZR]
        simp [pow_succ_list, pow_zero_list]
      rcases half_pushZR1_peel_o d rest with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, hpRne⟩
      refine pack_sound_flip (m := .mAR) (m' := .mEL) (k := 1) (by omega) hv rfl
        hvL (validR_pushZR 1 (validR_peel_o hvR)) (ms_one h1)
        ⟨_, rfl, by simp only [evalStackCfg, hpeel_e, ListBlank.head_cons]; rfl⟩ ?_
      have hj_step := mk_jblu_flipRL (cR := 0) (k := 1) (by omega) (half_id specL L) hR_u
        (by omega) (by omega) (by intro h; cases h) (fun hp => Or.inr (by
          have hbl := @bitLenR_peelR .o d rest; rw [body_lenR_o] at hbl
          rw [bitLenR_pushZR_ne 1 (hpRne hp)]; omega))
      exact hj_step
    | z =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      rcases validR_z_next hvR with ⟨hd0, hd2, d₂, rest₂, rfl⟩
      have hd_pos : 1 ≤ d := by omega
      have hR_eq : eR ((.z, d) :: (.o, d₂) :: rest₂) =
          ListBlank.cons (0 : Fin 2) (ListBlank.cons 0 (([0] : List (Fin 2)) ^ (d - 1) +> eR ((.o, d₂) :: rest₂))) := by
        rw [eR_cons_z]
        have heq : d + 1 = 2 + (d - 1) := by omega
        rw [heq, pow_add_list, lb_append_assoc]; rfl
      have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.z, d) :: (.o, d₂) :: rest₂⟩) =
          some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), (([0] : List (Fin 2)) ^ (d - 1) +> eR ((.o, d₂) :: rest₂))⟩⟩) := by
        simp only [evalStackCfg, hR_eq, ListBlank.head_cons, ListBlank.tail_cons]
        rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
      have h2 : step target_tm (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), (([0] : List (Fin 2)) ^ (d - 1) +> eR ((.o, d₂) :: rest₂))⟩⟩) =
          some (evalStackCfg ⟨.mCL, pushOL 1 L, pushZR d ((.o, d₂) :: rest₂)⟩) := by
        rw [step_B0]
        simp only [evalStackCfg, eL_pushOL, eR_pushZR,
          pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
        have heq : d = (d - 1) + 1 := by omega
        have hpow : ([0] : List (Fin 2)) ^ d = [0] ++ ([0] : List (Fin 2)) ^ (d - 1) := by
          conv_lhs => rw [show d = 1 + (d - 1) by omega]
          rw [pow_add_list]; rfl
        rw [hpow, lb_append_assoc]; rfl
      rcases half_R_z_dec d d ((.o, d₂) :: rest₂) (Nat.le_refl _) (by omega) hvR with
        ⟨rdR, wrR, pR, hR_u, hrdR, hwrR⟩
      refine pack_sound_flip (m := .mAR) (m' := .mCL) (k := 2) (by omega) hv rfl
        (validL_pushOL 1 hvL) (validR_pushZR d (validR_tail hvR))
        (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
      have hj_step := mk_jblu_flipRL (cR := 0) (k := 2) (by omega) (half_pushOL_direct 1 L) hR_u
        (by omega) (by omega) (by intro h; cases h) (fun _ => Or.inr (by
          rw [bitLenL_pushOL, bitLenR_pushZR_ne d (by simp)]
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z]; omega))
      exact hj_step
    | w4 =>
      simp only [stepStack, Option.some.injEq] at hs; subst hs
      have hpeel_e : eR ((.w4, d) :: rest) =
          ListBlank.cons (0 : Fin 2) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .w4 d rest))))) := by
        rw [← eR_peelR .w4 d rest]; rfl
      have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.w4, d) :: rest⟩) =
          some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .w4 d rest)))⟩⟩) := by
        simp only [evalStackCfg, hpeel_e, ListBlank.head_cons, ListBlank.tail_cons]
        rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
      have h2 : step target_tm (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .w4 d rest)))⟩⟩) =
          some (evalStackCfg ⟨.mCL, pushOL 1 L, pushZR 2 (pushOR 1 (peelR .w4 d rest))⟩) := by
        rw [step_B0]
        simp only [evalStackCfg, eL_pushOL, eR_pushZR, eR_pushOR,
          pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
      have hhalfR : ∃ rdR wrR pR, HalfUpdate specR ((.w4, d) :: rest)
          (pushZR 2 (pushOR 1 (peelR .w4 d rest))) rdR wrR pR ∧ rdR ≤ 6 ∧ wrR ≤ 6 := by
        cases d with
        | zero =>
          have h1_u := half_drop_head_cons specR (half_pushOR_direct 1 rest) (.w4, 0)
          have h2_u : pushZR 2 (pushOR 1 (peelR .w4 0 rest)) = (.z, 1) :: pushOR 1 rest := by
            cases rest with
            | nil => rfl
            | cons f₂ _ => rcases f₂ with ⟨t₂, _⟩; cases t₂ <;> rfl
          rw [h2_u]
          have h3_u := half_prepend_cons specR h1_u (.z, 1)
          exact ⟨4, 3, false, by simpa [recBitLenR_w4, recBitLenR_z] using h3_u, by omega, by omega⟩
        | succ d' =>
          have heq : pushZR 2 (pushOR 1 (peelR .w4 (d' + 1) rest)) = (.z, 1) :: (.o, 0) :: (.w4, d') :: rest := rfl
          rw [heq]
          exact ⟨4, 3, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
            Or.inr ⟨[], [(.z, 1), (.o, 0)], .w4, d' + 1, d', rest, rfl, rfl, by decide,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w4]; omega,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, recBitLenR_o, strideR_eq, body_lenR_w4]; omega, rfl⟩,
            by omega, by omega⟩
      rcases hhalfR with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR⟩
      refine pack_sound_flip (m := .mAR) (m' := .mCL) (k := 2) (by omega) hv rfl
        (validL_pushOL 1 hvL) (validR_pushZR 2 (validR_pushOR 1 (validR_peel_w4 hvR)))
        (ms_add (ms_one h1) (ms_one h2)) ⟨_, ms_one h1, rfl⟩ ?_
      have hj_step := mk_jblu_flipRL (cR := 0) (k := 2) (by omega) (half_pushOL_direct 1 L) hR_u
        (by omega) (by omega) (by intro h; cases h) (fun _ => Or.inr (by
          have hbl := @bitLenR_peelR .w4 d rest; rw [body_lenR_w4] at hbl
          rw [bitLenL_pushOL, bitLenR_pushZR_ne 2 (pushOR_ne_nil 0 _), bitLenR_pushOR]; omega))
      exact hj_step
    | w2 =>
      -- All subcases of `mAR` on `(.w2, d)` share `L1 := pushZL 1 (pushOL 1 L)`!
      have hvL1 : validL (pushZL 1 (pushOL 1 L)) = true := validL_pushZL 1 (validL_pushOL 1 hvL)
      have hL1_len : guardedStackBitLen specL (pushZL 1 (pushOL 1 L)) = guardedStackBitLen specL L + 2 := by
        rw [bitLenL_pushZL_ne 1 (pushOL_ne_nil 0 L), bitLenL_pushOL]; omega
      rcases half_pushZL1_pushOL1 L with ⟨rdL1, wrL1, pL1, hL1_u, hrdL1, hwrL1, _⟩
      match d with
      | d' + 2 =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        set rem := match d' with | 0 => rest | d'' + 1 => (.w2, d'') :: rest
        have hR_peel : eR ((.w2, d' + 2) :: rest) =
            ListBlank.cons (0 : Fin 2) (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (eR rem)))))) := by
          cases d' with
          | zero => simp only [rem, eR_cons_w2, pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
          | succ d'' =>
            dsimp only [rem]
            rw [eR_cons_w2, eR_cons_w2]
            rw [pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.w2, d' + 2) :: rest⟩) =
            some (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (eR rem))))⟩⟩) := by
          simp only [evalStackCfg, hR_peel, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (eR rem))))⟩⟩) =
            some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (eR rem)))⟩⟩) := by
          rw [step_B1]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h3 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (eR rem)))⟩⟩) =
            some (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), ListBlank.cons 0 (ListBlank.cons 1 (eR rem))⟩⟩) := by
          rw [step_F0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h4 : step target_tm (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), ListBlank.cons 0 (ListBlank.cons 1 (eR rem))⟩⟩) =
            some (⟨some 3, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)))), ListBlank.cons 1 (eR rem)⟩⟩) := by
          rw [step_D1]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h5 : step target_tm (⟨some 3, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)))), ListBlank.cons 1 (eR rem)⟩⟩) =
            some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))))), eR rem⟩⟩) := by
          rw [step_D0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h6 : step target_tm (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))))), eR rem⟩⟩) =
            some (evalStackCfg ⟨.mEL, pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 L)))), pushZR 1 rem⟩) := by
          rw [step_A1]
          simp only [evalStackCfg, eL_pushOL, eL_pushZL, eR_pushZR,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
        have h1to5 : multiStep target_tm (evalStackCfg ⟨.mAR, L, (.w2, d' + 2) :: rest⟩) 5 =
            some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))))), eR rem⟩⟩) :=
          ms_add (ms_add (ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)) (ms_one h4)) (ms_one h5)
        have hv_rem : validR rem = true := by
          cases d' with
          | zero => exact validR_tail hvR
          | succ _ => exact validR_peel_w2 (validR_peel_w2 (validR_peel_w2 hvR))
        have hL_u : HalfUpdate specL L (pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 L))))) rdL1 (3 + wrL1) pL1 := by
          rw [pushOL1_after_pushZL1_pushOL1_pushZL]
          have h := half_prepend_cons specL (half_prepend_cons specL (half_prepend_cons specL hL1_u (.o, 0)) (.z, 0)) (.o, 0)
          have hwr : guardedFrameBitLen specL (.o, 0) + (guardedFrameBitLen specL (.z, 0) + (guardedFrameBitLen specL (.o, 0) + wrL1)) = 3 + wrL1 := by
            rw [recBitLenL_z, recBitLenL_o]; omega
          rwa [hwr] at h
        have hlen_L : guardedStackBitLen specL L + 5 =
            guardedStackBitLen specL (pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 L))))) := by
          rw [bitLenL_pushOL, bitLenL_pushZL_ne 1 (pushOL_ne_nil 0 _), bitLenL_pushOL, hL1_len]; omega
        have hhalfR : ∃ rdR wrR pR, HalfUpdate specR ((.w2, d' + 2) :: rest) (pushZR 1 rem) rdR wrR pR ∧
            rdR ≤ 10 ∧ wrR ≤ 6 ∧ (pR = true → rem ≠ []) := by
          cases d' with
          | zero =>
            rcases half_pushZR 1 rest with ⟨rdR1, wrR1, pR1, hR1, hrdR1, hwrR1, hpR1⟩
            have hR2 := half_drop_head_cons specR hR1 (.w2, 2)
            exact ⟨6 + rdR1, wrR1, pR1, by simpa [rem, recBitLenR_w2] using hR2,
              by omega, by omega, fun h => (hpR1 h).1⟩
          | succ d'' =>
            cases d'' with
            | zero =>
              have hR1 := half_drop_head_cons specR (half_pushOR_direct 1 rest) (.w2, 3)
              have hR2 := half_prepend_cons specR hR1 (.z, 1)
              exact ⟨8, 3, false, by simpa [rem, pushZR, peelR, recBitLenR_w2, recBitLenR_z] using hR2,
                by omega, by omega, by intro h; cases h⟩
            | succ d''' =>
              have hR1 : HalfUpdate specR ((.w2, d''' + 4) :: rest)
                  ((.z, 1) :: (.o, 0) :: (.w2, d''') :: rest) 8 3 true :=
                Or.inr ⟨[], [(.z, 1), (.o, 0)], .w2, d''' + 4, d''', rest, rfl, rfl, by decide,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, strideR_eq, body_lenR_w2]; omega,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_z, recBitLenR_o, strideR_eq, body_lenR_w2]; omega,
                  by rw [eq_comm, decide_eq_true_iff]; omega⟩
              exact ⟨8, 3, true, by simpa [rem, pushZR, peelR, pushOR] using hR1,
                by omega, by omega, fun _ => by simp [rem]⟩
        rcases hhalfR with ⟨rdR, wrR, pR, hR_u, hrdR, hwrR, hpRne⟩
        refine pack_sound_flip (m := .mAR) (m' := .mEL) (k := 6) (by omega) hv rfl
          (validL_pushOL 1 (validL_pushZL 1 (validL_pushOL 1 hvL1)))
          (validR_pushZR 1 hv_rem) (ms_add h1to5 (ms_one h6)) ⟨_, h1to5, rfl⟩ ?_
        have hj_step := mk_jblu_flipRL (cR := 0) (k := 6) (by omega) hL_u hR_u (by omega) (by omega)
          (fun _ => by omega) (fun hp => Or.inr (by
            rw [bitLenR_pushZR_ne 1 (hpRne hp)]
            have hbl_rem : guardedStackBitLen specR rem + 6 = guardedStackBitLen specR ((.w2, d' + 2) :: rest) := by
              cases d' <;> simp only [rem, guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2] <;> omega
            omega))
        exact hj_step
      | 1 =>
        simp only [stepStack, Option.some.injEq] at hs; subst hs
        have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.w2, 1) :: rest⟩) =
            some (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (eR rest))⟩⟩) := by
          simp only [evalStackCfg, eR_cons_w2,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        have h2 : step target_tm (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 1 (eR rest))⟩⟩) =
            some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 1 (eR rest)⟩⟩) := by
          rw [step_B1]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h3 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 1 (eR rest)⟩⟩) =
            some (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), eR rest⟩⟩) := by
          rw [step_F0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
        have h4 : step target_tm (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), eR rest⟩⟩) =
            some (evalStackCfg ⟨.mDR, pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 L))), rest⟩) := by
          rw [step_D1]
          simp only [evalStackCfg, eL_pushZL, eL_pushOL,
            pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
        have h123 : multiStep target_tm (evalStackCfg ⟨.mAR, L, (.w2, 1) :: rest⟩) 3 =
            some (⟨some 3, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), eR rest⟩⟩) :=
          ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)
        have hL_u : HalfUpdate specL L (pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 L)))) rdL1 (2 + wrL1) pL1 := by
          rw [pushZL1_after_pushOL1_of_pushZL]
          have h := half_prepend_cons specL (half_prepend_cons specL hL1_u (.o, 0)) (.z, 0)
          have hwr : guardedFrameBitLen specL (.z, 0) + (guardedFrameBitLen specL (.o, 0) + wrL1) = 2 + wrL1 := by
            rw [recBitLenL_z, recBitLenL_o]; omega
          rwa [hwr] at h
        have hlen_L : guardedStackBitLen specL L <
            guardedStackBitLen specL (pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 L)))) := by
          rw [bitLenL_pushZL_ne 1 (pushOL_ne_nil 0 _), bitLenL_pushOL, hL1_len]; omega
        refine pack_sound_same (m := .mAR) (m' := .mDR) (k := 4) (by omega) rfl hv rfl
          (validL_pushZL 1 (validL_pushOL 1 hvL1)) (validR_tail hvR)
          (ms_add h123 (ms_one h4)) ⟨_, h123, rfl⟩ ?_
        have hj_step := mk_jblu_sameR (cR := 0) (cR' := 0) (k := 4) (by omega) hL_u
          (half_drop1 specR (.w2, 1) rest (recBitLenR_w2 1))
          (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_L)) (fun _ => hlen_L)
        exact hj_step
      | 0 =>
        cases rest with
        | nil =>
          simp only [stepStack, Option.some.injEq] at hs; subst hs
          have h1 : step target_tm (evalStackCfg ⟨.mAR, L, [(.w2, 0)]⟩) =
              some (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), default⟩⟩) := by
            simp only [evalStackCfg, eR_cons_w2, eR_nil,
              pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
            rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
          have h2 : step target_tm (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), default⟩⟩) =
              some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), default⟩⟩) := by
            exact step_B1 (ListBlank.cons (1 : Fin 2) (eL L)) default
          have h3 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), default⟩⟩) =
              some (evalStackCfg ⟨.mDR, pushOL 1 (pushZL 1 (pushOL 1 L)), []⟩) := by
            rw [step_F0]
            simp only [evalStackCfg, eL_pushOL, eL_pushZL, eR_nil,
              pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
          have h12 : multiStep target_tm (evalStackCfg ⟨.mAR, L, [(.w2, 0)]⟩) 2 =
              some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), default⟩⟩) := ms_add (ms_one h1) (ms_one h2)
          have hL_u : HalfUpdate specL L (pushOL 1 (pushZL 1 (pushOL 1 L))) rdL1 (1 + wrL1) pL1 := by
            rw [pushOL_after_pushZL 0 0]
            simpa [recBitLenL_o] using half_prepend_cons specL hL1_u (.o, 0)
          have hlen_L : guardedStackBitLen specL L <
              guardedStackBitLen specL (pushOL 1 (pushZL 1 (pushOL 1 L))) := by
            rw [bitLenL_pushOL, hL1_len]; omega
          refine pack_sound_same (m := .mAR) (m' := .mDR) (k := 3) (by omega) rfl hv rfl
            (validL_pushOL 1 hvL1) rfl (ms_add h12 (ms_one h3)) ⟨_, h12, rfl⟩ ?_
          have hj_step := mk_jblu_sameR (cR := 0) (cR' := 0) (k := 3) (by omega) hL_u
            (half_drop1 specR (.w2, 0) [] (recBitLenR_w2 0))
            (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_L)) (fun _ => hlen_L)
          exact hj_step
        | cons f₂ rest₂ =>
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₂ with
          | o => simp [stepStack] at hs
          | w2 => exact (validR_ne_head hvR rfl).elim
          | w4 =>
            simp only [stepStack, Option.some.injEq] at hs; subst hs
            have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.w2, 0) :: (.w4, d₂) :: rest₂⟩) =
                some (evalStackCfg ⟨.mBR1, pushOL 1 L, (.w4, d₂) :: rest₂⟩) := by
              simp only [evalStackCfg, eL_pushOL, eR_cons_w2,
                pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
              rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
            rcases sweep_B_w4 d₂ (eL (pushOL 1 L)) (ListBlank.cons (1 : Fin 2) (eR rest₂)) with ⟨hms2, hdir2⟩
            have hR_in : ListBlank.cons (1 : Fin 2) (eR ((.w4, d₂) :: rest₂)) =
                (([1, 0, 0, 0] : List (Fin 2)) ^ (d₂ + 1) +> (ListBlank.cons (1 : Fin 2) (eR rest₂))) := by
              rw [eR_cons_w4]
              change [1] +> (([0, 0, 0, 1] : List (Fin 2)) ^ (d₂ + 1) +> eR rest₂) = _
              rw [← lb_append_assoc, w1000_pow_eq (d₂ + 1), lb_append_assoc]; rfl
            have hL_out : (([1, 1, 1, 0] : List (Fin 2)) ^ (d₂ + 1) +> eL (pushOL 1 L)) =
                eL (pushOL 3 (pushWL d₂ (pushZL 1 (pushOL 1 L)))) := by
              rw [w1110_pow_eq d₂, eL_pushOL 3, eL_pushWL, eL_pushZL]
              simp only [lb_append_assoc]; rfl
            have hms2' : multiStep target_tm (evalStackCfg ⟨.mBR1, pushOL 1 L, (.w4, d₂) :: rest₂⟩) (4 * (d₂ + 1)) =
                some (evalStackCfg ⟨.mBR1, pushOL 3 (pushWL d₂ (pushZL 1 (pushOL 1 L))), rest₂⟩) := by
              simpa [evalStackCfg, hR_in, hL_out] using hms2
            have hdir2' : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR1, pushOL 1 L, (.w4, d₂) :: rest₂⟩) (4 * (d₂ + 1)) Dir.right := by
              simpa [evalStackCfg, hR_in] using hdir2
            have hk_eq : 4 * d₂ + 5 = 1 + 4 * (d₂ + 1) := by omega
            have hms_tot : multiStep target_tm (evalStackCfg ⟨.mAR, L, (.w2, 0) :: (.w4, d₂) :: rest₂⟩) (4 * d₂ + 5) =
                some (evalStackCfg ⟨.mBR1, pushOL 3 (pushWL d₂ (pushZL 1 (pushOL 1 L))), rest₂⟩) := by
              rw [hk_eq]; exact ms_add (ms_one h1) hms2'
            have hdir_tot : GSFinalStepDir target_tm (evalStackCfg ⟨.mAR, L, (.w2, 0) :: (.w4, d₂) :: rest₂⟩) (4 * d₂ + 5) Dir.right := by
              rw [hk_eq]; exact finalDir_add (by omega) (ms_one h1) hdir2'
            rcases half_pushWL_comp d₂ hL1_u with ⟨rd2, wr2, p2, h2_u, hrd2, hwr2, _⟩
            rcases half_pushOL_comp 3 h2_u with ⟨rd3, wr3, p3, h3_u, hrd3, hwr3, _⟩
            have hlen_L : guardedStackBitLen specL L <
                guardedStackBitLen specL (pushOL 3 (pushWL d₂ (pushZL 1 (pushOL 1 L)))) := by
              rw [bitLenL_pushOL, bitLenL_pushWL, hL1_len]; omega
            refine pack_sound_same (m := .mAR) (m' := .mBR1) (k := 4 * d₂ + 5) (by omega) rfl hv rfl
              (validL_pushOL 3 (validL_pushWL d₂ hvL1))
              (validR_tail (validR_tail hvR)) hms_tot hdir_tot ?_
            have hj_step := mk_jblu_sameR (cR := 0) (cR' := 1) (k := 4 * d₂ + 5) (by omega) h3_u
              (half_drop2 specR (.w2, 0) (.w4, d₂) rest₂ (rd := 2 * (0 + 1) + 4 * (d₂ + 1)) (by rw [recBitLenR_w2, recBitLenR_w4]))
              (by omega) (by omega) (Or.inr (Nat.le_of_lt hlen_L)) (fun _ => hlen_L)
            exact hj_step
          | z =>
            rcases validR_z_next (validR_tail hvR) with ⟨hd0, hd2, d₃, rest₃, rfl⟩
            match d₂ with
            | 0 => exact (hd0 rfl).elim
            | 2 => exact (hd2 rfl).elim
            | 1 =>
              simp only [stepStack, Option.some.injEq] at hs; subst hs
              have hpeel_e : eR ((.o, d₃) :: rest₃) = ListBlank.cons (1 : Fin 2) (eR (peelR .o d₃ rest₃)) := by
                rw [← eR_peelR .o d₃ rest₃]; rfl
              have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.w2, 0) :: (.z, 1) :: (.o, d₃) :: rest₃⟩) =
                  some (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .o d₃ rest₃))))⟩⟩) := by
                simp only [evalStackCfg]
                rw [eR_cons_w2, eR_cons_z, hpeel_e]
                simp only [pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
                  lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
                rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
              have h2 : step target_tm (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .o d₃ rest₃))))⟩⟩) =
                  some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .o d₃ rest₃)))⟩⟩) := by
                rw [step_B1]; simp [ListBlank.head_cons, ListBlank.tail_cons]
              have h3 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 0 (ListBlank.cons 1 (eR (peelR .o d₃ rest₃)))⟩⟩) =
                  some (⟨some 3, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), ListBlank.cons 1 (eR (peelR .o d₃ rest₃))⟩⟩) := by
                rw [step_F0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
              have h4 : step target_tm (⟨some 3, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), ListBlank.cons 1 (eR (peelR .o d₃ rest₃))⟩⟩) =
                  some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)))), eR (peelR .o d₃ rest₃)⟩⟩) := by
                rw [step_D0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
              have h5 : step target_tm (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)))), eR (peelR .o d₃ rest₃)⟩⟩) =
                  some (evalStackCfg ⟨.mEL, pushOL 2 (pushZL 1 (pushOL 1 L)), pushZR 1 (peelR .o d₃ rest₃)⟩) := by
                rw [step_A1]
                simp only [evalStackCfg, eL_pushOL, eL_pushZL, eR_pushZR,
                  pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
              have h1234 : multiStep target_tm (evalStackCfg ⟨.mAR, L, (.w2, 0) :: (.z, 1) :: (.o, d₃) :: rest₃⟩) 4 =
                  some (⟨some 0, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)))), eR (peelR .o d₃ rest₃)⟩⟩) :=
                ms_add (ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)) (ms_one h4)
              have hL_u : HalfUpdate specL L (pushOL 2 (pushZL 1 (pushOL 1 L))) rdL1 (2 + wrL1) pL1 := by
                rw [pushOL_after_pushZL 1 0]
                simpa [recBitLenL_o] using half_prepend_cons specL hL1_u (.o, 1)
              have hlen_L : guardedStackBitLen specL L + 4 = guardedStackBitLen specL (pushOL 2 (pushZL 1 (pushOL 1 L))) := by
                rw [bitLenL_pushOL, hL1_len]; omega
              rcases half_pushZR1_peel_o d₃ rest₃ with ⟨rdR1, wrR1, pR, hR1, hrdR1, hwrR1, hpRne⟩
              have hR_u := half_drop_head_cons specR (half_drop_head_cons specR hR1 (.z, 1)) (.w2, 0)
              refine pack_sound_flip (m := .mAR) (m' := .mEL) (k := 5) (by omega) hv rfl
                (validL_pushOL 2 hvL1) (validR_pushZR 1 (validR_peel_o (validR_tail (validR_tail hvR))))
                (ms_add h1234 (ms_one h5)) ⟨_, h1234, rfl⟩ ?_
              have hj_step := mk_jblu_flipRL (cR := 0) (k := 5) (by omega) hL_u hR_u
                (by simp [recBitLenR_w2, recBitLenR_z]; omega) (by omega)
                (fun _ => by omega) (fun hp => Or.inr (by
                  have hbl := @bitLenR_peelR .o d₃ rest₃; rw [body_lenR_o] at hbl
                  rw [bitLenR_pushZR_ne 1 (hpRne hp)]
                  simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, recBitLenR_z] at hbl ⊢; omega))
              exact hj_step
            | d₂' + 3 =>
              simp only [stepStack, Option.some.injEq] at hs; subst hs
              have hR_z : eR ((.z, d₂' + 3) :: (.o, d₃) :: rest₃) =
                  ListBlank.cons (0 : Fin 2) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))))) := by
                rw [eR_cons_z, pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc,
                    pow_succ_list, lb_append_assoc, pow_succ_list, lb_append_assoc]; rfl
              have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.w2, 0) :: (.z, d₂' + 3) :: (.o, d₃) :: rest₃⟩) =
                  some (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))))))⟩⟩) := by
                simp only [evalStackCfg]
                rw [eR_cons_w2, hR_z]
                simp only [pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
                  lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
                rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
              have h2 : step target_tm (⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))))))⟩⟩) =
                  some (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))))⟩⟩) := by
                rw [step_B1]; simp [ListBlank.head_cons, ListBlank.tail_cons]
              have h3 : step target_tm (⟨some 5, ⟨0, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))))⟩⟩) =
                  some (⟨some 3, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), ListBlank.cons 0 (ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))))⟩⟩) := by
                rw [step_F0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
              have h4 : step target_tm (⟨some 3, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), ListBlank.cons 0 (ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))))⟩⟩) =
                  some (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)))), ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))⟩⟩) := by
                rw [step_D0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
              have h5 : step target_tm (⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)))), ListBlank.cons 0
                    ((([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃)))⟩⟩) =
                  some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))))),
                    (([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))⟩⟩) := by
                rw [step_A0]; simp [ListBlank.head_cons, ListBlank.tail_cons]
              have h6 : step target_tm (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))))),
                    (([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))⟩⟩) =
                  some (evalStackCfg ⟨.mCL, pushOL 3 (pushZL 1 (pushOL 1 L)), pushZR (d₂' + 1) ((.o, d₃) :: rest₃)⟩) := by
                rw [step_B0]
                simp only [evalStackCfg, eL_pushOL, eL_pushZL, eR_pushZR,
                  pow_succ_list, pow_zero_list, List.cons_append, List.nil_append, lb_append_cons, lb_append_nil]
              have h1to5 : multiStep target_tm (evalStackCfg ⟨.mAR, L, (.w2, 0) :: (.z, d₂' + 3) :: (.o, d₃) :: rest₃⟩) 5 =
                  some (⟨some 1, ⟨0, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))))),
                    (([0] : List (Fin 2)) ^ d₂' +> eR ((.o, d₃) :: rest₃))⟩⟩) :=
                ms_add (ms_add (ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)) (ms_one h4)) (ms_one h5)
              have hL_u : HalfUpdate specL L (pushOL 3 (pushZL 1 (pushOL 1 L))) rdL1 (3 + wrL1) pL1 := by
                rw [pushOL_after_pushZL 2 0]
                simpa [recBitLenL_o] using half_prepend_cons specL hL1_u (.o, 2)
              have hlen_L : guardedStackBitLen specL L + 5 = guardedStackBitLen specL (pushOL 3 (pushZL 1 (pushOL 1 L))) := by
                rw [bitLenL_pushOL, hL1_len]; omega
              rcases half_R_z_dec (d₂' + 1) (d₂' + 3) ((.o, d₃) :: rest₃) (by omega) (by omega) (validR_tail hvR) with
                ⟨rdR1, wrR1, pR, hR1, hrdR1, hwrR1⟩
              have hR_u := half_drop_head_cons specR hR1 (.w2, 0)
              refine pack_sound_flip (m := .mAR) (m' := .mCL) (k := 6) (by omega) hv rfl
                (validL_pushOL 3 hvL1) (validR_pushZR (d₂' + 1) (validR_tail (validR_tail hvR)))
                (ms_add h1to5 (ms_one h6)) ⟨_, h1to5, rfl⟩ ?_
              have hj_step := mk_jblu_flipRL (cR := 0) (k := 6) (by omega) hL_u hR_u
                (by simp [recBitLenR_w2]; omega) (by omega)
                (fun _ => by omega) (fun _ => Or.inr (by
                  rw [bitLenR_pushZR_ne (d₂' + 1) (by simp)]
                  simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenR_w2, recBitLenR_z]; omega))
              exact hj_step

/-- Required canonical sound simulation theorem (`comparator_bin` Check `8i`). -/

theorem one_sided_word_stack_step_sound :
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' →
      evalOneSidedValid guardSpec s' = true ∧ ∃ n,
        UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
          (gsEffCushionLen specL (modePfxL s.mode) s.L)
          (gsEffCushionLen specR (modePfxR s.mode) s.R)
          (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
          (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
          s.L s'.L s.R s'.R n ∧
        (modeIsRight s.mode = true → modeIsRight s'.mode = false →
          GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧
        (modeIsRight s.mode = false → modeIsRight s'.mode = true →
          GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧
        ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') := by
  rintro ⟨m, L, R⟩ s' hv hs
  cases m with
  | mCL => exact step_mCL_sound hv hs
  | mEL => exact step_mEL_sound hv hs
  | mDR => exact step_mDR_sound hv hs
  | mBR0 => exact step_mBR0_sound hv hs
  | mBR1 => exact step_mBR1_sound hv hs
  | mAR => exact step_mAR_sound hv hs

/-- Exact bounded halting exit-gate soundness (`n_h ∈ {1, 2, 3} ≤ 64`!). -/
private theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  rintro ⟨m, L, R⟩ hv hnone
  rcases (evalValid_iff ⟨m, L, R⟩).mp hv with ⟨hhR, hvL, hvR, _⟩
  cases m with
  | mCL =>
    cases L with
    | nil => simp [stepStack] at hnone
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o | w => simp [stepStack] at hnone
      | z =>
        cases d with
        | succ _ => simp [stepStack] at hnone
        | zero =>
          rcases validL_z_next hvL with ⟨d₂, rest₂, rfl, _⟩
          simp [stepStack] at hnone
  | mEL =>
    cases L with
    | nil => simp [stepStack] at hnone
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | w => simp [stepStack] at hnone
      | o =>
        rcases Nat.mod_two_eq_zero_or_one d with heven | hodd
        · have hbe : (d % 2 == 1) = false := by simp [heven]
          simp only [stepStack, hbe, Bool.false_eq_true, ↓reduceIte] at hnone
          cases rest with
          | nil => simp [stepAZeroL] at hnone
          | cons f₂ _ =>
            rcases f₂ with ⟨t₂, _⟩
            cases t₂ with
            | z | w => simp [stepAZeroL] at hnone
            | o => exact (validL_ne_head hvL rfl).elim
        · have hbe : (d % 2 == 1) = true := by simp [hodd]
          simp [stepStack, hbe] at hnone
      | z =>
        cases d with
        | succ _ => simp [stepStack] at hnone
        | zero =>
          rcases validL_z_next hvL with ⟨d₂, rest₂, rfl, hlt⟩
          have hd₂ := hlt rfl
          match d₂ with
          | 0 => simp [stepStack] at hnone
          | 1 =>
            simp only [stepStack] at hnone
            cases rest₂ with
            | nil => simp [stepAZeroL] at hnone
            | cons f₃ _ =>
              rcases f₃ with ⟨t₃, _⟩
              cases t₃ with
              | z | w => simp [stepAZeroL] at hnone
              | o => exact (validL_ne_head (validL_tail hvL) rfl).elim
          | _ + 2 => omega
  | mDR =>
    cases R with
    | nil => simp [stepStack] at hnone
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o | w2 | w4 => simp [stepStack] at hnone
      | z =>
        rcases validR_z_next hvR with ⟨hd0, hd2, d₂, rest₂, rfl⟩
        match d with
        | 0 => exact (hd0 rfl).elim
        | 2 => exact (hd2 rfl).elim
        | _ + 3 => simp [stepStack] at hnone
        | 1 =>
          cases d₂ with
          | zero => simp [stepStack] at hnone
          | succ d₂' =>
            refine ⟨3, ⟨some 5, ⟨1, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), (([1] : List (Fin 2)) ^ d₂' +> eR rest₂)⟩⟩, by omega, ?_, step_F1_halt _ _⟩
            have h1 : step target_tm (evalStackCfg ⟨.mDR, L, (.z, 1) :: (.o, d₂' + 1) :: rest₂⟩) =
                some ⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (([1] : List (Fin 2)) ^ d₂' +> eR rest₂))⟩⟩ := by
              simp only [evalStackCfg]
              rw [eR_cons_z, eR_cons_o]
              simp only [pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
                lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
              rw [step_D0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
            have h2 : step target_tm ⟨some 0, ⟨0, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (([1] : List (Fin 2)) ^ d₂' +> eR rest₂))⟩⟩ =
                some ⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons (1 : Fin 2) (([1] : List (Fin 2)) ^ d₂' +> eR rest₂)⟩⟩ := by
              rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
            have h3 : step target_tm ⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), ListBlank.cons (1 : Fin 2) (([1] : List (Fin 2)) ^ d₂' +> eR rest₂)⟩⟩ =
                some ⟨some 5, ⟨1, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L))), (([1] : List (Fin 2)) ^ d₂' +> eR rest₂)⟩⟩ := by
              rw [step_B1]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
            exact ms_add (ms_add (ms_one h1) (ms_one h2)) (ms_one h3)
  | mBR0 =>
    cases R with
    | nil => simp [stepStack] at hnone
    | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | z | w2 | w4 => simp [stepStack] at hnone
      | o => simp [headOkR] at hhR
  | mBR1 =>
    cases R with
    | nil => simp [stepStack] at hnone
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | w4 => simp [stepStack] at hnone
      | w2 => cases d <;> simp [stepStack] at hnone
      | z =>
        rcases validR_z_next hvR with ⟨hd0, hd2, _, _, rfl⟩
        match d with
        | 0 => exact (hd0 rfl).elim
        | 2 => exact (hd2 rfl).elim
        | 1 => simp [stepStack] at hnone
        | _ + 3 => simp [stepStack] at hnone
      | o =>
        refine ⟨1, ⟨some 5, ⟨1, ListBlank.cons (0 : Fin 2) (eL L), eR (peelR .o d rest)⟩⟩,
          by omega, ?_, step_F1_halt _ _⟩
        have hpeel_e : eR ((.o, d) :: rest) = ListBlank.cons (1 : Fin 2) (eR (peelR .o d rest)) := by
          rw [← eR_peelR .o d rest]; rfl
        have h1 : step target_tm (evalStackCfg ⟨.mBR1, L, (.o, d) :: rest⟩) =
            some ⟨some 5, ⟨1, ListBlank.cons (0 : Fin 2) (eL L), eR (peelR .o d rest)⟩⟩ := by
          simp only [evalStackCfg, ListBlank.head_cons, ListBlank.tail_cons]
          rw [step_B1, hpeel_e]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
        exact ms_one h1
  | mAR =>
    cases R with
    | nil => simp [stepStack] at hnone
    | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o | z | w4 => simp [stepStack] at hnone
      | w2 =>
        match d with
        | _ + 2 => simp [stepStack] at hnone
        | 1 => simp [stepStack] at hnone
        | 0 =>
          cases rest with
          | nil => simp [stepStack] at hnone
          | cons f₂ rest₂ =>
            rcases f₂ with ⟨t₂, d₂⟩
            cases t₂ with
            | w2 => exact (validR_ne_head hvR rfl).elim
            | w4 => simp [stepStack] at hnone
            | o =>
              have hpeel_e : eR ((.o, d₂) :: rest₂) = ListBlank.cons (1 : Fin 2) (eR (peelR .o d₂ rest₂)) := by
                rw [← eR_peelR .o d₂ rest₂]; rfl
              refine ⟨2, ⟨some 5, ⟨1, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), eR (peelR .o d₂ rest₂)⟩⟩,
                by omega, ?_, step_F1_halt _ _⟩
              have h1 : step target_tm (evalStackCfg ⟨.mAR, L, (.w2, 0) :: (.o, d₂) :: rest₂⟩) =
                  some ⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons (1 : Fin 2) (eR (peelR .o d₂ rest₂))⟩⟩ := by
                simp only [evalStackCfg]
                rw [eR_cons_w2, hpeel_e]
                simp only [pow_succ_list, pow_zero_list, List.cons_append, List.nil_append,
                  lb_append_cons, lb_append_nil, ListBlank.head_cons, ListBlank.tail_cons]
                rw [step_A0]; simp only [ListBlank.head_cons, ListBlank.tail_cons]
              have h2 : step target_tm ⟨some 1, ⟨1, ListBlank.cons (1 : Fin 2) (eL L), ListBlank.cons (1 : Fin 2) (eR (peelR .o d₂ rest₂))⟩⟩ =
                  some ⟨some 5, ⟨1, ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) (eL L)), eR (peelR .o d₂ rest₂)⟩⟩ := by
                rw [step_B1]; simp [ListBlank.head_cons, ListBlank.tail_cons]
              exact ms_add (ms_one h1) (ms_one h2)
            | z =>
              rcases validR_z_next (validR_tail hvR) with ⟨hd0, hd2, _, _, rfl⟩
              match d₂ with
              | 0 => exact (hd0 rfl).elim
              | 2 => exact (hd2 rfl).elim
              | 1 => simp [stepStack] at hnone
              | _ + 3 => simp [stepStack] at hnone


-- ============================================================================
-- Section 8: Audit Properties, Blank-Tape Orbit Witnesses & Unbounded Families
-- ============================================================================

private theorem specL_word_inj : Function.Injective specL.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem specR_word_inj : Function.Injective specR.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mAR, .mBR0, .mBR1, .mCL, .mDR, .mEL], by decide, by decide, by decide, fun m => ?_⟩
  cases m <;> decide

private theorem audit_toks :
    ∃ (toksL : List TokL) (toksR : List TokR),
      toksL.Nodup ∧ toksR.Nodup ∧
      1 ≤ toksL.length ∧ toksL.length ≤ 5 ∧
      1 ≤ toksR.length ∧ toksR.length ≤ 5 ∧
      2 ≤ toksL.length + toksR.length ∧
      (∀ t : TokL, t ∈ toksL ∧ 1 ≤ (specL.word t).length ∧ (specL.word t).length ≤ 8 ∧
        1 ≤ specL.offset t ∧ specL.stride t ≤ 8 ∧ specL.offset t ≤ 2 ∧
        (specL.stride t = 0 → specL.offset t = 1) ∧
        ((specL.word t).length = 1 → 1 ≤ specL.stride t) ∧
        (2 ≤ (specL.word t).length →
          ∃ a ∈ specL.word t, ∃ b ∈ specL.word t, a ≠ b)) ∧
      (∀ t : TokR, t ∈ toksR ∧ 1 ≤ (specR.word t).length ∧ (specR.word t).length ≤ 8 ∧
        1 ≤ specR.offset t ∧ specR.stride t ≤ 8 ∧ specR.offset t ≤ 2 ∧
        (specR.stride t = 0 → specR.offset t = 1) ∧
        ((specR.word t).length = 1 → 1 ≤ specR.stride t) ∧
        (2 ≤ (specR.word t).length →
          ∃ a ∈ specR.word t, ∃ b ∈ specR.word t, a ≠ b)) := by
  refine ⟨[.z, .o, .w], [.z, .o, .w2, .w4],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | z => refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | o => refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | w => refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
  · intro t
    cases t with
    | z => refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | o => refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | w2 => refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | w4 => refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩

private theorem audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mAR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBR0 => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBR1 => exact ⟨1, [], [1], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mCL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mDR => exact ⟨3, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mEL => exact ⟨4, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true → (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨5, fun s _ h => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m <;> simp [evalStackCfg] at h

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ :=
  ⟨1, by decide, ms_one (step_A0 default default)⟩

private theorem s₀_valid : evalOneSidedValid guardSpec s₀ = true := rfl

-- Unbounded valid stack depth family: `repOW (D + 1)` in mode `mDR` with `R = []`
private def repOW : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.o, 0) :: (.w, 0) :: repOW k

private theorem repOW_len (k : ℕ) : (repOW k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [repOW, ih]; omega

private theorem repOW_valid : ∀ k : ℕ, validL (repOW k) = true
  | 0 => rfl
  | 1 => rfl
  | k' + 2 => repOW_valid (k' + 1)

private def sDepth (D : ℕ) : SState := ⟨.mDR, repOW (D + 1), []⟩

private theorem audit_unbounded_depth :
    ∃ s_depth : ℕ → SState,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨sDepth, fun D => ⟨?_, ?_⟩⟩
  · refine (evalValid_iff (sDepth D)).mpr ⟨rfl, repOW_valid (D + 1), rfl, ?_⟩
    rw [dfaR_eval_eq]
    have hL4 : l4Blank (eL (repOW (D + 1))) = 13 := by
      have heq : eL (repOW (D + 1)) =
          ListBlank.cons (1 : Fin 2) (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1
            (ListBlank.cons 1 (eL (repOW D)))))) := by
        simp only [repOW]
        rw [eL_cons_o, eL_cons_w, pow_succ_list, pow_zero_list, pow_succ_list, pow_zero_list]
        rfl
      simp only [l4Blank, heq,
        ListBlank.nth_zero, ListBlank.nth_succ, ListBlank.head_cons, ListBlank.tail_cons]
      rfl
    have hR0 : evalBlankR (eR []) = 0 := rfl
    dsimp only [sDepth]
    change hasRawAcc 9 (l4Blank (eL (repOW (D + 1)))) (evalBlankR (eR [])) = true
    rw [hL4, hR0]; rfl
  · simp [sDepth, repOW_len]; omega

-- Parametric unbounded single-step bit-sweep family: `sSweep D = ⟨.mEL, [(.w, D)], [(.w2, 0)]⟩`
private def sSweep (D : ℕ) : SState := ⟨.mEL, [(.w, D)], [(.w2, 0)]⟩

private theorem sSweep_valid (D : ℕ) : evalOneSidedValid guardSpec (sSweep D) = true := by
  refine (evalValid_iff (sSweep D)).mpr ⟨rfl, rfl, rfl, ?_⟩
  rw [dfaR_eval_eq]
  have hL4 : l4Blank (eL [(.w, D)]) = 14 := by
    have heq : eL [(.w, D)] =
        ListBlank.cons (0 : Fin 2) (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1
          (([0, 1, 1, 1] : List (Fin 2)) ^ D +> default)))) := by
      rw [eL_cons_w, pow_succ_list, lb_append_assoc]; rfl
    simp only [l4Blank, heq,
      ListBlank.nth_zero, ListBlank.nth_succ, ListBlank.head_cons, ListBlank.tail_cons]
    rfl
  dsimp only [sSweep]
  change hasRawAcc 4 (l4Blank (eL [(.w, D)])) (evalBlankR (eR [(.w2, 0)])) = true
  have hR : evalBlankR (eR [(.w2, 0)]) = 2 := by
    rw [eR_cons_w2, pow_succ_list, pow_zero_list]
    change evalBlankR (ListBlank.cons (0 : Fin 2) (ListBlank.cons (1 : Fin 2) default)) = 2
    rw [evalBlankR_cons, evalBlankR_cons]; rfl
  rw [hL4, hR]; rfl

private theorem audit_unbounded_sweep :
    ∃ s_sweep : ℕ → SState,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_sweep D) = true ∧
        ∃ s' n,
          stepStack (s_sweep D) = some s' ∧
          D + 1 ≤ n ∧
          UnifiedJBLU specL specR (modeIsRight (s_sweep D).mode) (modeIsRight s'.mode)
            (gsEffCushionLen specL (modePfxL (s_sweep D).mode) (s_sweep D).L)
            (gsEffCushionLen specR (modePfxR (s_sweep D).mode) (s_sweep D).R)
            (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
            (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
            (s_sweep D).L s'.L (s_sweep D).R s'.R n ∧
          (modeIsRight (s_sweep D).mode = true → modeIsRight s'.mode = false →
            GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.left) ∧
          (modeIsRight (s_sweep D).mode = false → modeIsRight s'.mode = true →
            GSFinalStepDir target_tm (evalStackCfg (s_sweep D)) n Dir.right) ∧
          ((evalStackCfg (s_sweep D)) [target_tm]⊢^{n} evalStackCfg s') ∧
          ((∃ u pfx rest,
              (s_sweep D).L = u ++ rest ∧ s'.L = pfx ++ rest ∧
              D + guardedStackBitLen specL pfx ≤ guardedStackBitLen specL u) ∨
           (∃ u pfx rest,
              (s_sweep D).R = u ++ rest ∧ s'.R = pfx ++ rest ∧
              D + guardedStackBitLen specR pfx ≤ guardedStackBitLen specR u)) := by
  refine ⟨sSweep, fun D => ?_⟩
  set R' := pushW2R 1 (pushW4R D (pushZR 2 [(.w2, 0)]))
  set s' : SState := ⟨.mEL, [], R'⟩
  have hval := sSweep_valid D
  have hsw := (sweep_E_w D default (eR [(.w2, 0)])).1
  have hrr : (([0, 1, 0, 0] : List (Fin 2)) ^ (D + 1) +> eR [(.w2, 0)]) = eR R' := by
    rw [w0100_pow_eq D, eR_pushW2R, eR_pushW4R, eR_pushZR]
    simp only [lb_append_assoc]; rfl
  have hms : (evalStackCfg (sSweep D)) [target_tm]⊢^{4 * (D + 1)} evalStackCfg s' := by
    simpa [evalStackCfg, sSweep, s', eL_cons_w, eL_nil, hrr] using hsw
  rcases half_pushZR 2 [(.w2, 0)] with ⟨rd1, wr1, p1, h1_u, hrd1, hwr1, _⟩
  rcases half_pushW4R_comp D h1_u with ⟨rd2, wr2, p2, h2_u, hrd2, hwr2, _⟩
  rcases half_pushW2R_comp 1 h2_u with ⟨rd3, wr3, p3, h3_u, hrd3, hwr3, _⟩
  have hlenR : guardedStackBitLen specR [(.w2, 0)] < guardedStackBitLen specR R' := by
    change _ < guardedStackBitLen specR (pushW2R 1 (pushW4R D (pushZR 2 [(.w2, 0)])))
    rw [bitLenR_pushW2R, bitLenR_pushW4R, bitLenR_pushZR_ne 2 (by simp)]; omega
  have hjblu : UnifiedJBLU specL specR false false 0 0 0 0
      [(.w, D)] [] [(.w2, 0)] R' (4 * (D + 1)) :=
    mk_jblu_sameL (k := 4 * (D + 1)) (by omega)
      (half_drop1 specL (.w, D) [] (recBitLenL_w D)) h3_u
      (by omega) (by omega) (Or.inr (Nat.le_of_lt hlenR)) (fun _ => hlenR)
  refine ⟨hval, s', 4 * (D + 1), rfl, by omega, ?_, ?_, ?_, hms, Or.inl ?_⟩
  · change UnifiedJBLU specL specR false false
      (gsEffCushionLen specL (modePfxL .mEL) [(.w, D)])
      (gsEffCushionLen specR (modePfxR .mEL) [(.w2, 0)])
      (gsEffCushionLen specL (modePfxL .mEL) [])
      (gsEffCushionLen specR (modePfxR .mEL) R')
      [(.w, D)] [] [(.w2, 0)] R' (4 * (D + 1))
    rw [effCushionL_eq .mEL _, effCushionR_eq .mEL _, effCushionL_eq .mEL _, effCushionR_eq .mEL _]
    exact hjblu
  · intro h _; cases h
  · intro _ h; cases h
  · exact ⟨[(.w, D)], [], [], rfl, rfl, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, recBitLenL_w]; omega⟩

-- Modular blank-tape orbit chaining helper
private theorem iterGuardedStack_chain (f : SState → Option SState) :
    ∀ (a b : ℕ) (s s₁ s₂ : SState),
      iterGuardedStack f a s = some s₁ →
      iterGuardedStack f b s₁ = some s₂ →
      iterGuardedStack f (a + b) s = some s₂
  | 0, b, s, s₁, s₂, h1, h2 => by
    simp only [GuardedStack.iterGuardedStack_zero, GuardedStack.iterGuardedStack_succ, Option.some.injEq] at h1
    subst h1; rw [Nat.zero_add]; exact h2
  | a + 1, b, s, s₁, s₂, h1, h2 => by
    simp only [GuardedStack.iterGuardedStack_zero, GuardedStack.iterGuardedStack_succ] at h1
    cases hst : f s with
    | none => simp only [hst] at h1; cases h1
    | some s' =>
      simp only [hst] at h1
      rw [show (a + 1) + b = (a + b) + 1 by omega]
      simp only [GuardedStack.iterGuardedStack_zero, GuardedStack.iterGuardedStack_succ, hst]
      exact iterGuardedStack_chain f a b s' s₁ s₂ h1 h2

-- Chained blank-tape orbit snapshots from `s₀` (≤ 16 macro-steps per `rfl` chunk!)
private def s_1 : SState :=
  ⟨.mCL, [(.o, 0)], []⟩
private def s_2 : SState :=
  ⟨.mCL, [], [(.o, 0)]⟩
private def s_3 : SState :=
  ⟨.mAR, [(.o, 0)], [(.o, 1)]⟩
private def s_4 : SState :=
  ⟨.mEL, [(.o, 0)], [(.w2, 0)]⟩
private def s_5 : SState :=
  ⟨.mBR1, [(.o, 0)], [(.w2, 0)]⟩
private def s_6 : SState :=
  ⟨.mDR, [(.z, 0), (.o, 0), (.z, 0), (.o, 0)], []⟩
private def s_17 : SState :=
  ⟨.mDR, [(.z, 1), (.o, 0), (.z, 0), (.o, 0), (.z, 1), (.o, 0)], []⟩
private def s_27 : SState :=
  ⟨.mAR, [(.o, 0)], [(.o, 2), (.z, 3), (.o, 0), (.w2, 0), (.o, 0)]⟩
private def s_37 : SState :=
  ⟨.mEL, [], [(.w4, 0), (.w2, 0), (.o, 0), (.z, 1), (.o, 0), (.w2, 0), (.o, 0)]⟩
private def s_50 : SState :=
  ⟨.mDR, [(.z, 0), (.o, 0), (.z, 0), (.o, 1), (.z, 4), (.o, 0)], [(.o, 0), (.z, 1), (.o, 0), (.w2, 0), (.o, 0)]⟩
private def s_63 : SState :=
  ⟨.mDR, [(.z, 1), (.o, 0), (.w, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 1), (.z, 4), (.o, 0)], []⟩
private def s_76 : SState :=
  ⟨.mDR, [(.z, 8), (.o, 0)], [(.z, 3), (.o, 0), (.w4, 0), (.w2, 0), (.o, 0)]⟩
private def s_88 : SState :=
  ⟨.mCL, [(.o, 1), (.z, 1), (.o, 0), (.w, 0), (.z, 0), (.o, 1), (.z, 1), (.o, 0), (.z, 0), (.o, 0), (.z, 5), (.o, 0)], []⟩
private def s_103 : SState :=
  ⟨.mEL, [(.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 5), (.o, 0)], [(.w2, 0), (.w4, 1), (.w2, 0), (.o, 0)]⟩
private def s_118 : SState :=
  ⟨.mCL, [(.o, 1), (.z, 4), (.o, 0), (.z, 0), (.o, 0)], [(.z, 3), (.o, 0), (.w4, 1), (.w2, 0), (.o, 0)]⟩
private def s_134 : SState :=
  ⟨.mDR, [], [(.o, 2), (.z, 3), (.o, 0), (.w2, 0), (.o, 0), (.z, 1), (.o, 0), (.w4, 1), (.w2, 0), (.o, 0)]⟩
private def s_148 : SState :=
  ⟨.mDR, [(.z, 0), (.o, 0), (.w, 1), (.z, 0), (.o, 1), (.z, 1), (.o, 0), (.z, 0), (.o, 1), (.z, 1), (.o, 0), (.z, 0), (.o, 0)], [(.o, 0)]⟩
private def s_162 : SState :=
  ⟨.mAR, [(.o, 1), (.w, 2), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 1), (.z, 1), (.o, 0), (.z, 0), (.o, 0)], [(.o, 2)]⟩
private def s_176 : SState :=
  ⟨.mEL, [(.o, 0), (.z, 3), (.o, 0), (.z, 0), (.o, 0)], [(.w2, 0), (.o, 0), (.z, 1), (.o, 0), (.w4, 2), (.w2, 0), (.o, 0)]⟩
private def s_190 : SState :=
  ⟨.mBR1, [(.o, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 2), (.o, 0), (.z, 0), (.o, 0)], [(.w4, 3), (.w2, 0), (.o, 0)]⟩
private def s_198 : SState :=
  ⟨.mEL, [(.w, 3), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 2), (.o, 0), (.z, 0), (.o, 0)], [(.w2, 1), (.o, 0)]⟩
private def s_191 : SState :=
  ⟨.mBR1, [(.o, 2), (.w, 2), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 2), (.o, 0), (.z, 0), (.o, 0)], [(.w2, 0), (.o, 0)]⟩
private def s_199 : SState :=
  ⟨.mEL, [(.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 2), (.o, 0), (.z, 0), (.o, 0)], [(.w2, 0), (.w4, 3), (.w2, 0), (.o, 0)]⟩

private theorem orb_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := rfl
private theorem orb_1_2 : iterGuardedStack stepStack 1 s_1 = some s_2 := rfl
private theorem orb_2_3 : iterGuardedStack stepStack 1 s_2 = some s_3 := rfl
private theorem orb_3_4 : iterGuardedStack stepStack 1 s_3 = some s_4 := rfl
private theorem orb_4_5 : iterGuardedStack stepStack 1 s_4 = some s_5 := rfl
private theorem orb_5_6 : iterGuardedStack stepStack 1 s_5 = some s_6 := rfl
private theorem orb_6_17 : iterGuardedStack stepStack 11 s_6 = some s_17 := rfl
private theorem orb_17_27 : iterGuardedStack stepStack 10 s_17 = some s_27 := rfl
private theorem orb_27_37 : iterGuardedStack stepStack 10 s_27 = some s_37 := rfl
private theorem orb_37_50 : iterGuardedStack stepStack 13 s_37 = some s_50 := rfl
private theorem orb_50_63 : iterGuardedStack stepStack 13 s_50 = some s_63 := rfl
private theorem orb_63_76 : iterGuardedStack stepStack 13 s_63 = some s_76 := rfl
private theorem orb_76_88 : iterGuardedStack stepStack 12 s_76 = some s_88 := rfl
private theorem orb_88_103 : iterGuardedStack stepStack 15 s_88 = some s_103 := rfl
private theorem orb_103_118 : iterGuardedStack stepStack 15 s_103 = some s_118 := rfl
private theorem orb_118_134 : iterGuardedStack stepStack 16 s_118 = some s_134 := rfl
private theorem orb_134_148 : iterGuardedStack stepStack 14 s_134 = some s_148 := rfl
private theorem orb_148_162 : iterGuardedStack stepStack 14 s_148 = some s_162 := rfl
private theorem orb_162_176 : iterGuardedStack stepStack 14 s_162 = some s_176 := rfl
private theorem orb_176_190 : iterGuardedStack stepStack 14 s_176 = some s_190 := rfl
private theorem orb_190_198 : iterGuardedStack stepStack 8 s_190 = some s_198 := rfl

private theorem orb_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := orb_0_1
private theorem orb_2 : iterGuardedStack stepStack 2 s₀ = some s_2 :=
  iterGuardedStack_chain stepStack 1 1 s₀ s_1 s_2 orb_1 orb_1_2
private theorem orb_3 : iterGuardedStack stepStack 3 s₀ = some s_3 :=
  iterGuardedStack_chain stepStack 2 1 s₀ s_2 s_3 orb_2 orb_2_3
private theorem orb_4 : iterGuardedStack stepStack 4 s₀ = some s_4 :=
  iterGuardedStack_chain stepStack 3 1 s₀ s_3 s_4 orb_3 orb_3_4
private theorem orb_5 : iterGuardedStack stepStack 5 s₀ = some s_5 :=
  iterGuardedStack_chain stepStack 4 1 s₀ s_4 s_5 orb_4 orb_4_5
private theorem orb_6 : iterGuardedStack stepStack 6 s₀ = some s_6 :=
  iterGuardedStack_chain stepStack 5 1 s₀ s_5 s_6 orb_5 orb_5_6
private theorem orb_17 : iterGuardedStack stepStack 17 s₀ = some s_17 :=
  iterGuardedStack_chain stepStack 6 11 s₀ s_6 s_17 orb_6 orb_6_17
private theorem orb_27 : iterGuardedStack stepStack 27 s₀ = some s_27 :=
  iterGuardedStack_chain stepStack 17 10 s₀ s_17 s_27 orb_17 orb_17_27
private theorem orb_37 : iterGuardedStack stepStack 37 s₀ = some s_37 :=
  iterGuardedStack_chain stepStack 27 10 s₀ s_27 s_37 orb_27 orb_27_37
private theorem orb_50 : iterGuardedStack stepStack 50 s₀ = some s_50 :=
  iterGuardedStack_chain stepStack 37 13 s₀ s_37 s_50 orb_37 orb_37_50
private theorem orb_63 : iterGuardedStack stepStack 63 s₀ = some s_63 :=
  iterGuardedStack_chain stepStack 50 13 s₀ s_50 s_63 orb_50 orb_50_63
private theorem orb_76 : iterGuardedStack stepStack 76 s₀ = some s_76 :=
  iterGuardedStack_chain stepStack 63 13 s₀ s_63 s_76 orb_63 orb_63_76
private theorem orb_88 : iterGuardedStack stepStack 88 s₀ = some s_88 :=
  iterGuardedStack_chain stepStack 76 12 s₀ s_76 s_88 orb_76 orb_76_88
private theorem orb_103 : iterGuardedStack stepStack 103 s₀ = some s_103 :=
  iterGuardedStack_chain stepStack 88 15 s₀ s_88 s_103 orb_88 orb_88_103
private theorem orb_118 : iterGuardedStack stepStack 118 s₀ = some s_118 :=
  iterGuardedStack_chain stepStack 103 15 s₀ s_103 s_118 orb_103 orb_103_118
private theorem orb_134 : iterGuardedStack stepStack 134 s₀ = some s_134 :=
  iterGuardedStack_chain stepStack 118 16 s₀ s_118 s_134 orb_118 orb_118_134
private theorem orb_148 : iterGuardedStack stepStack 148 s₀ = some s_148 :=
  iterGuardedStack_chain stepStack 134 14 s₀ s_134 s_148 orb_134 orb_134_148
private theorem orb_162 : iterGuardedStack stepStack 162 s₀ = some s_162 :=
  iterGuardedStack_chain stepStack 148 14 s₀ s_148 s_162 orb_148 orb_148_162
private theorem orb_176 : iterGuardedStack stepStack 176 s₀ = some s_176 :=
  iterGuardedStack_chain stepStack 162 14 s₀ s_162 s_176 orb_162 orb_162_176
private theorem orb_190 : iterGuardedStack stepStack 190 s₀ = some s_190 :=
  iterGuardedStack_chain stepStack 176 14 s₀ s_176 s_190 orb_176 orb_176_190
private theorem orb_198 : iterGuardedStack stepStack 198 s₀ = some s_198 :=
  iterGuardedStack_chain stepStack 190 8 s₀ s_190 s_198 orb_190 orb_190_198

private theorem orb_190_step : stepStack s_190 = some s_191 := rfl
private theorem orb_198_step : stepStack s_198 = some s_199 := rfl

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : SState),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨27, 88, s_27, s_88, by decide, by decide, by decide, orb_27, orb_88,
    by decide, by decide, by decide⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : SState),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.R.length ∧
       12 ≤ guardedStackBitLen specR s_nd1.R ∧
       guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) :=
  ⟨37, 134, s_37, s_134, by decide, by decide, by decide, orb_37, orb_134,
    by decide, by decide, by decide⟩

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : SState),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.w, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨198, s_198, s_199, by decide, orb_198, orb_198_step,
    3, [(.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 0), (.o, 0), (.z, 2), (.o, 0), (.z, 0), (.o, 0)], rfl, by decide, ⟨(.w, 3), rfl⟩⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : SState),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.w4, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨190, s_190, s_191, by decide, orb_190, orb_190_step,
    3, [(.w2, 0), (.o, 0)], rfl, by decide, ⟨(.w4, 3), rfl⟩⟩

private theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : SState),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mBR0 => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mCL => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mAR => exact ⟨3, s_3, by decide, orb_3, rfl⟩
  | mEL => exact ⟨4, s_4, by decide, orb_4, rfl⟩
  | mBR1 => exact ⟨5, s_5, by decide, orb_5, rfl⟩
  | mDR => exact ⟨6, s_6, by decide, orb_6, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 22, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .w, .w4,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    right_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_L ((evalValid_iff s).mp hv).2.1⟩,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_R ((evalValid_iff s).mp hv).2.2.1⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    audit_unbounded_depth,
    audit_unbounded_sweep,
    s₀, s₀_valid, by decide,
    init_reaches_one_sided_word_stack_system,
    orbit_growth_witness,
    orbit_nd_growth_witness,
    orbit_word_sweep_L_witness,
    orbit_word_sweep_R_witness,
    orbit_modes_visited⟩

end BusyBeaver.M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH
