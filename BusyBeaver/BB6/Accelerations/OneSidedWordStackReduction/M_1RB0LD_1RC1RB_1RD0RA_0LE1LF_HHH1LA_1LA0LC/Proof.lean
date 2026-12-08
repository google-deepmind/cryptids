/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC.PriorGuarded

/-!
# Busy Beaver Machine `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 3, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 0, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 4, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 0 => none
  | 4, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- (Strictly isolated from `target_tm`, TM semantics, `ListBlank`, and `Classical.*`
--  for structural isolation.)
-- ============================================================================

/-- Four nullary control modes of Machine
    (`1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC`), eliminating 2 raw TM states
    (`B = 1` and `D = 3`):
    - `mSEP`: state `A = 0`, facing right (`pfxL = [0]`, `pfxR = [0]`)
    - `mC`:   state `C = 2`, facing right (`pfxL = [1]`, `pfxR = []`)
    - `mE1`:  state `E = 4`, facing left  (`pfxL = [1]`, `pfxR = [0]`)
    - `mF1`:  state `F = 5`, facing left  (`pfxL = [0]`, `pfxR = [1, 0]`) -/
inductive StackMode
  | mSEP
  | mC
  | mE1
  | mF1
  deriving DecidableEq, Repr

/-- Left stack token tags (all `stride = 1, offset = 1`, zero `stride = 0` tokens):
    - `L0`:  `[0] ^ (d + 1)` (cannot be bottom, cannot precede `L0`)
    - `L1`:  `[1] ^ (d + 1)` (cannot precede `L1` or `L30`, and `L1(2)` cannot precede `L0`)
    - `L30`: `[1, 1, 1, 0] ^ (d + 1)` (phase-aligned left sweep word; cannot be bottom,
      cannot precede `L30`) -/
inductive TokL
  | L0
  | L1
  | L30
  deriving DecidableEq, Repr

/-- Right stack token tags (`NoFactor [1, 1, 1]`):
    - `R0`:  `[0] ^ (d + 1)` (`stride = 1`, cannot be bottom, cannot precede `R0`)
    - `R1`:  `[1, 0]` (`stride = 0, d = 0`, cannot precede `R1`)
    - `R11`: `[1, 0, 1, 0] ^ (d + 1)` (`stride = 1`, cannot precede `R1` or `R11`)
    - `R2`:  `[1, 1, 0] ^ (d + 1)` (`stride = 1`, cannot precede `R2`) -/
inductive TokR
  | R0
  | R1
  | R11
  | R2
  deriving DecidableEq, Repr

/-- Local 2/3-frame sliding-window check on `L` (banning identical adjacent tokens,
    `L1 :: L30`, and `L1(2) :: L0`, via bounded multiplicity tag `min d 4`). -/
def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L0, _), (.L0, _), _ => false
  | (.L1, _), (.L1, _), _ => false
  | (.L1, _), (.L30, _), _ => false
  | (.L1, (c, _)), (.L0, _), _ => c.val != 2
  | (.L30, _), (.L30, _), _ => false
  | _, _, _ => true

/-- Bottom-anchor check on `L`: only `L1` ends in `1` (trailing `0` of `L0` and `L30`
    would be absorbed by `default`). -/
def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.L1, _) => true
  | _ => false

/-- Local 2/3-frame sliding-window check on `R` (banning adjacent identical tokens,
    `R11 :: R1`, and enforcing `d = 0` on zero-stride `R1`). -/
def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R0, _), (.R0, _), _ => false
  | (.R1, (c, _)), (.R0, _), _ => c.val == 0
  | (.R1, _), (.R1, _), _ => false
  | (.R1, (c, _)), (.R11, _), _ => c.val == 0
  | (.R1, (c, _)), (.R2, _), _ => c.val == 0
  | (.R11, _), (.R1, _), _ => false
  | (.R11, _), (.R11, _), _ => false
  | (.R2, _), (.R2, _), _ => false
  | _, _, _ => true

/-- Bottom-anchor check on `R`: bans trailing blank `R0`, requires `d = 0` on bottom `R1`. -/
def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.R0, _) => false
  | (.R1, (c, _)) => c.val == 0
  | (.R11, _) => true
  | (.R2, _) => true

/-- Trivial 1-state (`ndDfaStates = 0`) right-side DFA (all constraints are strictly local!). -/
def trivialDfaR : OneSidedWordStackDfa StackMode TokR TokL 0 where
  topDown := true
  seed := fun _ _ _ => ⟨0, Nat.zero_lt_one⟩
  step := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  acc := fun _ _ => true

/-- Canonical data-driven one-sided guard (`Option B`, `ndDfaStates = 0`, right side nowhere-dense). -/
def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 0 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .rightSide trivialDfaR

-- Pure computable decrement/push primitives for `stepStack` (ZERO `guardSpec` reference!)

def decL0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L0, d) :: rest

def decR0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R0, d) :: rest

def decR2 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R2, d) :: rest

def pushL0_one : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | L => (.L0, 0) :: L

def pushL30 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | 1, [] => [(.L1, 2)]
  | m + 2, [] => [(.L30, m), (.L1, 2)]
  | m + 1, (.L30, d) :: rest => (.L30, d + m + 1) :: rest
  | m + 1, L => (.L30, m) :: L

def pushL1_1 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, 0)]
  | (.L1, 1) :: (.L0, 0) :: rest => pushL30 1 rest
  | (.L1, 1) :: (.L0, e + 1) :: rest => (.L30, 0) :: (.L0, e) :: rest
  | (.L1, d) :: rest => (.L1, d + 1) :: rest
  | (.L0, d) :: rest => (.L1, 0) :: (.L0, d) :: rest
  | (.L30, 0) :: rest => (.L1, 3) :: pushL0_one rest
  | (.L30, d + 1) :: rest => (.L1, 3) :: (.L0, 0) :: (.L30, d) :: rest

def pushL1_2 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, 1)]
  | (.L1, 0) :: (.L0, 0) :: rest => pushL30 1 rest
  | (.L1, 0) :: (.L0, e + 1) :: rest => (.L30, 0) :: (.L0, e) :: rest
  | (.L1, d) :: rest => (.L1, d + 2) :: rest
  | (.L0, d) :: rest => (.L1, 1) :: (.L0, d) :: rest
  | (.L30, 0) :: rest => (.L1, 4) :: pushL0_one rest
  | (.L30, d + 1) :: rest => (.L1, 4) :: (.L0, 0) :: (.L30, d) :: rest

def pushL1_3 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, 2)]
  | (.L1, d) :: rest => (.L1, d + 3) :: rest
  | (.L0, 0) :: rest => pushL30 1 rest
  | (.L0, e + 1) :: rest => (.L30, 0) :: (.L0, e) :: rest
  | (.L30, 0) :: rest => (.L1, 5) :: pushL0_one rest
  | (.L30, d + 1) :: rest => (.L1, 5) :: (.L0, 0) :: (.L30, d) :: rest

def pushL_10 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match L with
  | [] => [(.L1, 0)]
  | (.L0, d) :: rest => (.L1, 0) :: (.L0, d + 1) :: rest
  | L => (.L1, 0) :: (.L0, 0) :: L

def pushL_110 (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match L with
  | [] => [(.L1, 1)]
  | (.L0, d) :: rest => (.L1, 1) :: (.L0, d + 1) :: rest
  | L => (.L1, 1) :: (.L0, 0) :: L

def pushR0_one : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | R => (.R0, 0) :: R

def pushR0_two : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 2) :: rest
  | R => (.R0, 1) :: R

def pushR11_body (m : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R11, d) :: rest => (.R11, d + m + 1) :: rest
  | R => (.R11, m) :: R

def pushR11 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | m + 1, (.R1, _) :: rest => (.R1, 0) :: pushR11_body m rest
  | m + 1, R => pushR11_body m R

def pushR1 : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R1, _) :: rest => pushR11_body 0 rest
  | R => (.R1, 0) :: R

def pushR2 : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R2, d) :: rest => (.R2, d + 1) :: rest
  | R => (.R2, 0) :: R

/-- Pure symbolic transition from `mC`. -/
def stepMC (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GuardedStackState StackMode TokL TokR)
  | [] => some ⟨.mE1, pushL1_1 L, []⟩
  | (.R0, 0) :: rest => some ⟨.mSEP, L, rest⟩
  | (.R0, d + 1) :: rest => some ⟨.mE1, pushL1_1 L, decR0 d rest⟩
  | (.R1, _) :: rest => some ⟨.mSEP, pushL1_1 L, rest⟩
  | (.R11, d) :: rest => some ⟨.mSEP, pushL30 d (pushL1_1 L), pushR1 rest⟩
  | (.R2, d) :: rest => some ⟨.mE1, L, pushR0_two (decR2 d rest)⟩

/-- Pure symbolic transition from `mSEP`. -/
def stepMSEP (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GuardedStackState StackMode TokL TokR)
  | [] => some ⟨.mE1, pushL_110 L, []⟩
  | (.R11, d) :: rest => some ⟨.mSEP, pushL30 (d + 1) L, rest⟩
  | (.R1, _) :: rest => some ⟨.mC, pushL_110 L, rest⟩
  | (.R2, 0) :: rest => some ⟨.mC, pushL30 1 L, rest⟩
  | (.R2, d + 1) :: rest => some ⟨.mE1, pushL30 1 L, pushR0_two (decR2 d rest)⟩
  | (.R0, 0) :: (.R1, _) :: rest2 => some ⟨.mSEP, pushL_110 L, rest2⟩
  | (.R0, 0) :: (.R11, d2) :: rest2 =>
      some ⟨.mSEP, pushL30 d2 (pushL_110 L), pushR1 rest2⟩
  | (.R0, 0) :: (.R2, d2) :: rest2 =>
      some ⟨.mE1, pushL_10 L, pushR0_two (decR2 d2 rest2)⟩
  | (.R0, 1) :: rest => some ⟨.mSEP, pushL_10 L, rest⟩
  | (.R0, d + 2) :: rest => some ⟨.mE1, pushL_110 L, decR0 d rest⟩
  | _ => none

/-- Shared continuation after `(.L1, 0) :: (.L0, 0) :: rest2` hits `1` in `mE1` (`nR = pushR0_one (pushR1 R)`)
    or `mF1` (`nR = pushR0_one (pushR2 R)`). -/
def stepTailL1_0 (nR : List (TokR × ℕ)) :
    List (TokL × ℕ) → Option (GuardedStackState StackMode TokL TokR)
  | (.L1, 0) :: rest3 => some ⟨.mE1, rest3, nR⟩
  | (.L1, 1) :: rest3 => some ⟨.mE1, (.L1, 0) :: rest3, nR⟩
  | (.L1, 2) :: [] => some ⟨.mF1, [], pushR1 nR⟩
  | (.L1, 3) :: [] => some ⟨.mE1, [], pushR11 1 nR⟩
  | (.L1, 3) :: (.L0, 0) :: rest4 => some ⟨.mE1, rest4, pushR11 1 nR⟩
  | (.L1, 3) :: (.L0, 1) :: rest4 => some ⟨.mE1, (.L0, 0) :: rest4, pushR11 1 nR⟩
  | (.L1, 3) :: (.L0, e + 2) :: rest4 =>
      some ⟨.mC, (.L1, 1) :: (.L0, e) :: rest4, pushR11 1 nR⟩
  | (.L1, 4) :: rest3 => some ⟨.mSEP, rest3, pushR11 1 nR⟩
  | (.L1, 5) :: rest3 => some ⟨.mSEP, (.L1, 0) :: rest3, pushR11 1 nR⟩
  | (.L1, 6) :: rest3 => some ⟨.mSEP, (.L1, 1) :: rest3, pushR11 1 nR⟩
  | (.L1, 7) :: rest3 => some ⟨.mSEP, pushL1_3 rest3, pushR11 1 nR⟩
  | (.L1, k + 8) :: rest3 => some ⟨.mSEP, (.L1, k + 3) :: rest3, pushR11 1 nR⟩
  | (.L30, 0) :: rest3 => some ⟨.mF1, rest3, pushR1 nR⟩
  | (.L30, d3 + 1) :: rest3 =>
      some ⟨.mE1, rest3, pushR11 d3 (pushR1 (pushR2 (pushR1 nR)))⟩
  | _ => none

/-- Pure symbolic transition from `mE1`. -/
def stepME1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [] => some ⟨.mC, [(.L1, 1)], R⟩
  | (.L0, d) :: rest => some ⟨.mC, pushL1_2 (decL0 d rest), R⟩
  | (.L30, d) :: rest => some ⟨.mE1, rest, pushR11 (d + 1) R⟩
  | (.L1, 0) :: (.L0, 0) :: rest2 => stepTailL1_0 (pushR0_one (pushR1 R)) rest2
  | (.L1, 0) :: _ => none
  | (.L1, 1) :: [] => some ⟨.mF1, [], pushR1 R⟩
  | (.L1, 1) :: (.L0, 0) :: rest2 => some ⟨.mF1, rest2, pushR1 R⟩
  | (.L1, 1) :: (.L0, 1) :: rest2 => some ⟨.mF1, (.L0, 0) :: rest2, pushR1 R⟩
  | (.L1, 1) :: (.L0, d2 + 2) :: rest2 =>
      some ⟨.mC, pushL1_3 ((.L0, d2) :: rest2), pushR1 R⟩
  | (.L1, 1) :: _ => none
  | (.L1, 2) :: [] => some ⟨.mE1, [], pushR11 1 R⟩
  | (.L1, 2) :: _ => none
  | (.L1, 3) :: rest => some ⟨.mSEP, rest, pushR11 1 R⟩
  | (.L1, 4) :: rest => some ⟨.mSEP, (.L1, 0) :: rest, pushR11 1 R⟩
  | (.L1, 5) :: rest => some ⟨.mSEP, (.L1, 1) :: rest, pushR11 1 R⟩
  | (.L1, 6) :: rest => some ⟨.mSEP, pushL1_3 rest, pushR11 1 R⟩
  | (.L1, k + 7) :: rest => some ⟨.mSEP, (.L1, k + 3) :: rest, pushR11 1 R⟩

/-- Pure symbolic transition from `mF1`. -/
def stepMF1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [] => some ⟨.mC, [(.L1, 2)], R⟩
  | (.L0, d) :: rest => some ⟨.mC, pushL1_3 (decL0 d rest), R⟩
  | (.L30, d) :: rest => some ⟨.mE1, rest, pushR11 d (pushR1 (pushR2 R))⟩
  | (.L1, 0) :: (.L0, 0) :: rest2 => stepTailL1_0 (pushR0_one (pushR2 R)) rest2
  | (.L1, 0) :: _ => none
  | (.L1, 1) :: [] => some ⟨.mF1, [], pushR2 R⟩
  | (.L1, 1) :: (.L0, 0) :: rest2 => some ⟨.mF1, rest2, pushR2 R⟩
  | (.L1, 1) :: (.L0, 1) :: rest2 => some ⟨.mF1, (.L0, 0) :: rest2, pushR2 R⟩
  | (.L1, 1) :: (.L0, d2 + 2) :: rest2 =>
      some ⟨.mC, pushL1_3 ((.L0, d2) :: rest2), pushR2 R⟩
  | (.L1, 1) :: _ => none
  | (.L1, 2) :: [] => some ⟨.mE1, [], pushR1 (pushR2 R)⟩
  | (.L1, 2) :: _ => none
  | (.L1, 3) :: rest => some ⟨.mSEP, rest, pushR1 (pushR2 R)⟩
  | (.L1, 4) :: rest => some ⟨.mSEP, (.L1, 0) :: rest, pushR1 (pushR2 R)⟩
  | (.L1, 5) :: rest => some ⟨.mSEP, (.L1, 1) :: rest, pushR1 (pushR2 R)⟩
  | (.L1, 6) :: rest => some ⟨.mSEP, pushL1_3 rest, pushR1 (pushR2 R)⟩
  | (.L1, k + 7) :: rest => some ⟨.mSEP, (.L1, k + 3) :: rest, pushR1 (pushR2 R)⟩

/-- Pure computable partial macro-transition function for the `4`-mode word-stack system. -/
def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mSEP => stepMSEP s.L s.R
  | .mC => stepMC s.L s.R
  | .mE1 => stepME1 s.L s.R
  | .mF1 => stepMF1 s.L s.R

/-- Blank-tape entry state `s₀` (reached from `init []` in `4` raw TM steps). -/
def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mE1, [(.L1, 1)], []⟩

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .L30 => [1, 1, 1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0 => [0]
    | .R1 => [1, 0]
    | .R11 => [1, 0, 1, 0]
    | .R2 => [1, 1, 0]
  stride
    | .R0 => 1
    | .R1 => 0
    | .R11 => 1
    | .R2 => 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mSEP => true
  | .mC => true
  | .mE1 => false
  | .mF1 => false

def modePfxL : StackMode → List (Fin 2)
  | .mSEP => [0]
  | .mC => [1]
  | .mE1 => [1]
  | .mF1 => [0]

def modePfxR : StackMode → List (Fin 2)
  | .mSEP => [0]
  | .mC => []
  | .mE1 => [0]
  | .mF1 => [1, 0]

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mSEP => (modePfxL .mSEP +> l) {{0}}> (modePfxR .mSEP +> r)
  | .mC => (modePfxL .mC +> l) {{2}}> (modePfxR .mC +> r)
  | .mE1 => (modePfxL .mE1 +> l) <{{4}} (modePfxR .mE1 +> r)
  | .mF1 => (modePfxL .mF1 +> l) <{{5}} (modePfxR .mF1 +> r)

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Recursive Structural Validity Mirrors & Algebraic Tape Helpers
-- ============================================================================

private theorem target_tm_eq_grd : target_tm = PriorGuarded.target_tm :=
  by funext q a; rcases q with ⟨_ | _ | _ | _ | _ | _, _⟩ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L1, _)] => true
  | [(.L0, _)] => false
  | [(.L30, _)] => false
  | (.L0, _) :: (t₂, d₂) :: rest =>
      (match t₂ with | .L0 => false | _ => true) && validL ((t₂, d₂) :: rest)
  | (.L1, d₁) :: (t₂, d₂) :: rest =>
      (match t₂ with | .L1 => false | .L30 => false | .L0 => d₁ != 2) &&
        validL ((t₂, d₂) :: rest)
  | (.L30, _) :: (t₂, d₂) :: rest =>
      (match t₂ with | .L30 => false | _ => true) && validL ((t₂, d₂) :: rest)

def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, d)] => d == 0
  | [(.R11, _)] => true
  | [(.R2, _)] => true
  | (.R0, _) :: (t₂, d₂) :: rest =>
      (match t₂ with | .R0 => false | _ => true) && validR ((t₂, d₂) :: rest)
  | (.R1, d₁) :: (t₂, d₂) :: rest =>
      (d₁ == 0) && (match t₂ with | .R1 => false | _ => true) &&
        validR ((t₂, d₂) :: rest)
  | (.R11, _) :: (t₂, d₂) :: rest =>
      (match t₂ with | .R1 => false | .R11 => false | _ => true) &&
        validR ((t₂, d₂) :: rest)
  | (.R2, _) :: (t₂, d₂) :: rest =>
      (match t₂ with | .R2 => false | _ => true) && validR ((t₂, d₂) :: rest)

private theorem min4_bne_two (d : ℕ) : (min d 4 != 2) = (d != 2) := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 =>
      have hm : min (k + 4) 4 = 4 := Nat.min_eq_right (by omega)
      rw [hm]
      simp only [bne]; simp

private theorem min4_beq_zero (d : ℕ) : (min d 4 == 0) = (d == 0) := by
  cases d with
  | zero => rfl
  | succ k =>
      have h1 : min (k + 1) 4 ≠ 0 := by omega
      simp [h1]

private theorem winOkL_eq (t₁ t₂ : TokL) (d₁ d₂ : ℕ)
    (opt : Option (TokL × WordStackCountTag)) :
    winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt =
      match t₁, t₂ with
      | .L0, .L0 => false
      | .L1, .L1 => false
      | .L1, .L30 => false
      | .L1, .L0 => d₁ != 2
      | .L30, .L30 => false
      | _, _ => true := by
  cases t₁ <;> cases t₂ <;> first | rfl | exact min4_bne_two d₁

private theorem winOkR_eq (t₁ t₂ : TokR) (d₁ d₂ : ℕ)
    (opt : Option (TokR × WordStackCountTag)) :
    winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt =
      match t₁, t₂ with
      | .R0, .R0 => false
      | .R1, .R0 => d₁ == 0
      | .R1, .R1 => false
      | .R1, .R11 => d₁ == 0
      | .R1, .R2 => d₁ == 0
      | .R11, .R1 => false
      | .R11, .R11 => false
      | .R2, .R2 => false
      | _, _ => true := by
  cases t₁ <;> cases t₂ <;> first | rfl | exact min4_beq_zero d₁

private theorem checkL_eq_validL : ∀ L : List (TokL × ℕ),
    (checkWordStackWindows winOkL L && checkWordStackTail tailOkL L) = validL L
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      simp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, winOkL_eq]
      cases t₁ <;> cases t₂ <;> simp [tailOkL, validL]
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkL_eq_validL ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkL_eq]
      cases t₁ <;> cases t₂ <;> simp [validL]

private theorem checkR_eq_validR : ∀ R : List (TokR × ℕ),
    (checkWordStackWindows winOkR R && checkWordStackTail tailOkR R) = validR R
  | [] => rfl
  | [(t, d)] => by
      cases t with
      | R0 => rfl
      | R1 =>
          change (true && (min d 4 == 0)) = (d == 0)
          rw [Bool.true_and]
          exact min4_beq_zero d
      | R11 => rfl
      | R2 => rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      simp only [checkWordStackWindows, checkWordStackTail_nil, checkWordStackTail_singleton, checkWordStackTail_cons_cons, winOkR_eq]
      cases t₁ <;> cases t₂ <;> simp [tailOkR, validR, tagWordStackCount, min4_beq_zero]
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkR_eq_validR ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkR_eq]
      cases t₁ <;> cases t₂ <;> simp [validR]

private theorem evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = (validL s.L && validR s.R) := by
  have hL := checkL_eq_validL s.L
  have hR := checkR_eq_validR s.R
  have hdfa : evalOneSidedDfa trivialDfaR s.mode s.R s.L = true := by
    simp [evalOneSidedDfa, trivialDfaR]
  change (true && true && checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R && checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R && evalOneSidedDfa trivialDfaR s.mode s.R s.L) =
    (validL s.L && validR s.R)
  rw [hdfa, ← hL, ← hR]
  cases checkWordStackWindows winOkL s.L <;>
    cases checkWordStackWindows winOkR s.R <;>
    cases checkWordStackTail tailOkL s.L <;>
    cases checkWordStackTail tailOkR s.R <;> rfl

private theorem evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ validL s.L = true ∧ validR s.R = true := by
  rw [evalOneSidedValid_eq, Bool.and_eq_true]

private theorem validL_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (hv : validL (f :: rest) = true) : validL rest = true := by
  cases rest with
  | nil => rfl
  | cons g rest' =>
      rcases f with ⟨t₁, _⟩
      rcases g with ⟨t₂, _⟩
      cases t₁ <;> cases t₂ <;> simp only [validL, Bool.true_and, Bool.false_and] at hv
      · exact (Bool.false_ne_true hv).elim
      · exact hv
      · exact hv
      · exact (Bool.and_eq_true _ _ |>.mp hv).2
      · exact (Bool.false_ne_true hv).elim
      · exact (Bool.false_ne_true hv).elim
      · exact hv
      · exact hv
      · exact (Bool.false_ne_true hv).elim

private theorem validR_tail {f : TokR × ℕ} {rest : List (TokR × ℕ)}
    (hv : validR (f :: rest) = true) : validR rest = true := by
  cases rest with
  | nil => rfl
  | cons g rest' =>
      rcases f with ⟨t₁, _⟩
      rcases g with ⟨t₂, _⟩
      cases t₁ <;> cases t₂ <;>
        simp only [validR, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false] at hv
      · exact (Bool.false_ne_true hv).elim
      · exact hv
      · exact hv
      · exact hv
      · exact (Bool.and_eq_true _ _ |>.mp hv).2
      · exact (Bool.false_ne_true hv).elim
      · exact (Bool.and_eq_true _ _ |>.mp hv).2
      · exact (Bool.and_eq_true _ _ |>.mp hv).2
      · exact hv
      · exact (Bool.false_ne_true hv).elim
      · exact (Bool.false_ne_true hv).elim
      · exact hv
      · exact hv
      · exact hv
      · exact hv
      · exact (Bool.false_ne_true hv).elim

private theorem validL_decL0 {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L0, d) :: rest) = true) : validL (decL0 d rest) = true := by
  cases d with
  | zero => exact validL_tail hv
  | succ d' =>
      cases rest with
      | nil => simp [validL] at hv
      | cons g rest' => exact hv

private theorem validR_decR2 {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validR ((.R2, d) :: rest) = true) : validR (decR2 d rest) = true := by
  cases d with
  | zero => exact validR_tail hv
  | succ d' =>
      cases rest with
      | nil => rfl
      | cons g rest' => exact hv

private theorem validR_R1_zero {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validR ((.R1, d) :: rest) = true) : d = 0 := by
  cases rest with
  | nil => simpa [validR] using hv
  | cons g rest' =>
      rcases g with ⟨t₂, d₂⟩
      cases t₂ <;> simp [validR, Bool.and_eq_true] at hv
      all_goals exact hv.1

private theorem validL_L1_2_nil {rest : List (TokL × ℕ)}
    (hv : validL ((.L1, 2) :: rest) = true) : rest = [] := by
  cases rest with
  | nil => rfl
  | cons g rest' =>
      rcases g with ⟨t₂, d₂⟩
      cases t₂ <;> simp [validL] at hv

-- Tape / ListBlank / list-power algebraic helpers
private theorem list_pow_zero (w : List (Fin 2)) : w ^ 0 = [] := rfl
private theorem list_pow_one (w : List (Fin 2)) : w ^ 1 = w := List.append_nil w
private theorem list_pow_succ_left (w : List (Fin 2)) (n : ℕ) :
    w ^ (n + 1) = w ++ w ^ n := rfl

private theorem list_pow_add (w : List (Fin 2)) (a b : ℕ) :
    w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ a ih => simp [Nat.succ_add, list_pow_succ_left, ih, List.append_assoc]

private theorem list_pow_succ_right (w : List (Fin 2)) (n : ℕ) :
    w ^ (n + 1) = w ^ n ++ w := by
  have h := list_pow_add w n 1
  simpa [list_pow_one] using h

private theorem len_list_pow (w : List (Fin 2)) (n : ℕ) :
    (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero]
  | succ n ih => simp only [list_pow_succ_left, List.length_append, ih, Nat.succ_mul]; omega

private theorem append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ListBlank.append, ih]

private theorem zero_cons_default_lb :
    (0 : Fin 2) >> (default : ListBlank (Fin 2)) = (default : ListBlank (Fin 2)) := by
  ext n; cases n <;> rfl

private theorem cons_inj_lb {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ := by
  have h1 : (a >> t₁).head = (b >> t₂).head := congrArg ListBlank.head h
  have h2 : (a >> t₁).tail = (b >> t₂).tail := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private theorem default_head_eq : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail_eq : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem encL_nil : encGuardedHalf specL [] = (default : ListBlank (Fin 2)) := rfl
private theorem encR_nil : encGuardedHalf specR [] = (default : ListBlank (Fin 2)) := rfl

private theorem encL_L0 (d : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: L) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL L := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]

private theorem encL_L1 (d : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: L) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL L := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]

private theorem encL_L30 (d : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L30, d) :: L) =
      (([1, 1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL L := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specL]

private theorem encR_R0 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: R) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR R := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]

private theorem encR_R1 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: R) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R := by
  simp only [encGuardedHalf_nil, encGuardedHalf_cons, specR, Nat.zero_mul, Nat.zero_add]; rfl

private theorem encR_R11 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R11, d) :: R) =
      (([1, 0, 1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR R := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]

private theorem encR_R2 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R2, d) :: R) =
      (([1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR R := by
  simp [encGuardedHalf_nil, encGuardedHalf_cons, specR]

private theorem lb_pow_0_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_1_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_1110_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_1010_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0, 1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 0, 1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_110_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 0] : List (Fin 2)) ^ d) +> t) := rfl

private theorem pow1010_comm_10 (m : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0, 1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> (0 : Fin 2) >> t) =
      (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ m) +> t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [lb_pow_1010_succ, ih, lb_pow_1010_succ]

private theorem encL_decL0 (d : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: L) =
      (0 : Fin 2) >> encGuardedHalf specL (decL0 d L) := by
  cases d with
  | zero => rw [encL_L0]; rfl
  | succ d' => dsimp only [decL0]; rw [encL_L0, encL_L0, lb_pow_0_succ]

private theorem encR_decR0 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: R) =
      (0 : Fin 2) >> encGuardedHalf specR (decR0 d R) := by
  cases d with
  | zero => rw [encR_R0]; rfl
  | succ d' => dsimp only [decR0]; rw [encR_R0, encR_R0, lb_pow_0_succ]

private theorem encR_decR2 (d : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R2, d) :: R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR2 d R) := by
  cases d with
  | zero => rw [encR_R2]; rfl
  | succ d' => dsimp only [decR2]; rw [encR_R2, encR_R2, lb_pow_110_succ]

-- Bit-length & effective-cushion simp helpers
private theorem fblL_L0 (d : ℕ) : guardedFrameBitLen specL (.L0, d) = d + 1 := by
  simp [guardedFrameBitLen, specL]
private theorem fblL_L1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  simp [guardedFrameBitLen, specL]
private theorem fblL_L30 (d : ℕ) : guardedFrameBitLen specL (.L30, d) = 4 * (d + 1) := by
  simp [guardedFrameBitLen, specL]

private theorem fblR_R0 (d : ℕ) : guardedFrameBitLen specR (.R0, d) = d + 1 := by
  simp [guardedFrameBitLen, specR]
private theorem fblR_R1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = 2 := by
  simp [guardedFrameBitLen, specR]
private theorem fblR_R11 (d : ℕ) : guardedFrameBitLen specR (.R11, d) = 4 * (d + 1) := by
  simp [guardedFrameBitLen, specR]
private theorem fblR_R2 (d : ℕ) : guardedFrameBitLen specR (.R2, d) = 3 * (d + 1) := by
  simp [guardedFrameBitLen, specR]

private theorem sbl_append {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) :
    guardedStackBitLen spec (u ++ v) = guardedStackBitLen spec u + guardedStackBitLen spec v := by
  induction u with
  | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | cons f u' ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih, Nat.add_assoc]

private theorem effCL_mSEP (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL .mSEP) L = if L = [] then 0 else 1 := by
  cases L <;> simp [gsEffCushionLen, specL, modePfxL, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]
private theorem effCL_mC (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL .mC) L = 1 := by
  cases L <;> rfl
private theorem effCL_mE1 (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL .mE1) L = 1 := by
  cases L <;> rfl
private theorem effCL_mF1 (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL .mF1) L = if L = [] then 0 else 1 := by
  cases L <;> simp [gsEffCushionLen, specL, modePfxL, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]

private theorem effCR_mSEP (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR .mSEP) R = if R = [] then 0 else 1 := by
  cases R <;> simp [gsEffCushionLen, specR, modePfxR, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]
private theorem effCR_mC (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR .mC) R = 0 := by
  cases R <;> rfl
private theorem effCR_mE1 (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR .mE1) R = if R = [] then 0 else 1 := by
  cases R <;> simp [gsEffCushionLen, specR, modePfxR, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]
private theorem effCR_mF1 (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR .mF1) R = if R = [] then 1 else 2 := by
  cases R <;> simp [gsEffCushionLen, specR, modePfxR, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]

private theorem effR_le_one_of_zero (R : List (TokR × ℕ)) :
    gsEffCushionLen specR [0] R ≤ 1 := by
  cases R <;> simp [gsEffCushionLen, specR, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]
private theorem effR_le_two_of_10 (R : List (TokR × ℕ)) :
    gsEffCushionLen specR [1, 0] R ≤ 2 := by
  cases R <;> simp [gsEffCushionLen, specR, gsDropTrailingZeros_nil, gsDropTrailingZeros_cons]
private theorem effCR_mE1_le (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR .mE1) R ≤ 1 := effR_le_one_of_zero R
private theorem effCR_mF1_le (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR .mF1) R ≤ 2 := effR_le_two_of_10 R

private theorem blL_decL0 (d : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (decL0 d L) = guardedStackBitLen specL L + d := by
  cases d with
  | zero => simp [decL0]
  | succ d' => simp [decL0, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0]; omega

private theorem eval_mSEP (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalStackCfg ⟨.mSEP, L, R⟩ =
      ⟨some 0, ⟨0, (0 : Fin 2) >> encGuardedHalf specL L, encGuardedHalf specR R⟩⟩ := by
  simp only [evalStackCfg, modePfxL, modePfxR, ListBlank.append,
    ListBlank.head_cons, ListBlank.tail_cons]
private theorem eval_mC (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalStackCfg ⟨.mC, L, R⟩ =
      ((1 : Fin 2) >> encGuardedHalf specL L) {{2}}> encGuardedHalf specR R := rfl
private theorem eval_mE1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalStackCfg ⟨.mE1, L, R⟩ =
      ((1 : Fin 2) >> encGuardedHalf specL L) <{{4}} ((0 : Fin 2) >> encGuardedHalf specR R) := rfl
private theorem eval_mF1 (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalStackCfg ⟨.mF1, L, R⟩ =
      ((0 : Fin 2) >> encGuardedHalf specL L) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R) := rfl

private theorem ne_nil_of_pushR11_body (m : ℕ) (R : List (TokR × ℕ)) : pushR11_body m R ≠ [] := by
  cases R with
  | nil => exact List.cons_ne_nil _ _
  | cons r _ =>
      rcases r with ⟨t, _⟩
      cases t <;> exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushR1 (R : List (TokR × ℕ)) : pushR1 R ≠ [] := by
  cases R with
  | nil => exact List.cons_ne_nil _ _
  | cons r rest =>
      rcases r with ⟨t, _⟩
      cases t with
      | R1 => exact ne_nil_of_pushR11_body 0 rest
      | R0 | R11 | R2 => exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushR2 (R : List (TokR × ℕ)) : pushR2 R ≠ [] := by
  cases R with
  | nil => exact List.cons_ne_nil _ _
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushR11_succ (m : ℕ) (R : List (TokR × ℕ)) : pushR11 (m + 1) R ≠ [] := by
  cases R with
  | nil => exact List.cons_ne_nil _ _
  | cons r _ =>
      rcases r with ⟨t, _⟩
      cases t with
      | R1 => exact List.cons_ne_nil _ _
      | R0 => exact List.cons_ne_nil _ _
      | R11 => exact List.cons_ne_nil _ _
      | R2 => exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushR0_one {R : List (TokR × ℕ)} (h : R ≠ []) : pushR0_one R ≠ [] := by
  cases R with
  | nil => exact absurd rfl h
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushL30_succ (m : ℕ) (L : List (TokL × ℕ)) : pushL30 (m + 1) L ≠ [] := by
  cases L with
  | nil => cases m <;> exact List.cons_ne_nil _ _
  | cons r _ => rcases r with ⟨t, _⟩; cases t <;> cases m <;> exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushL1_1 (L : List (TokL × ℕ)) : pushL1_1 L ≠ [] := by
  cases L with
  | nil => exact List.cons_ne_nil _ _
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => exact List.cons_ne_nil _ _
      | L30 => cases d <;> exact List.cons_ne_nil _ _
      | L1 =>
          match d with
          | 1 =>
              cases rest with
              | nil => exact List.cons_ne_nil _ _
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      cases e with
                      | zero => exact ne_nil_of_pushL30_succ 0 rest2
                      | succ _ => exact List.cons_ne_nil _ _
                  | L1 | L30 => exact List.cons_ne_nil _ _
          | 0 => exact List.cons_ne_nil _ _
          | _ + 2 => exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushL1_3 (L : List (TokL × ℕ)) : pushL1_3 L ≠ [] := by
  cases L with
  | nil => exact List.cons_ne_nil _ _
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact List.cons_ne_nil _ _
      | L30 => cases d <;> exact List.cons_ne_nil _ _
      | L0 =>
          cases d with
          | zero => exact ne_nil_of_pushL30_succ 0 rest
          | succ _ => exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushL_10 (L : List (TokL × ℕ)) : pushL_10 L ≠ [] := by
  cases L with
  | nil => exact List.cons_ne_nil _ _
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> exact List.cons_ne_nil _ _

private theorem ne_nil_of_pushL_110 (L : List (TokL × ℕ)) : pushL_110 L ≠ [] := by
  cases L with
  | nil => exact List.cons_ne_nil _ _
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> exact List.cons_ne_nil _ _

private theorem effL_zero_of_ne_nil {L : List (TokL × ℕ)} (h : L ≠ []) :
    gsEffCushionLen specL [0] L = 1 := by
  cases L with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

-- ============================================================================
-- Section 4: Push Primitives — Validity, Tape Encoding, Bit Length, `HalfUpdate`
-- ============================================================================

-- Helper constructors for `HalfUpdate`
private theorem halfUpdate_refl {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (xs : List (Tok × ℕ)) : HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem halfUpdate_caseA {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    HalfUpdate spec (u ++ rest) (v ++ rest)
      (guardedStackBitLen spec u) (guardedStackBitLen spec v) false :=
  Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩

private theorem halfUpdate_caseB {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (hst : 1 ≤ spec.stride t) :
    HalfUpdate spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest)
      (guardedStackBitLen spec u + (d - d') * spec.stride t * (spec.word t).length)
      (guardedStackBitLen spec v + (d' - d) * spec.stride t * (spec.word t).length)
      (decide (d' < d ∧ 2 ≤ d)) :=
  Or.inr ⟨u, v, t, d, d', rest, rfl, rfl, hst, rfl, rfl, rfl⟩

-- `pushL0_one`
private theorem validL_pushL0_one {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL0_one L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          cases rest with
          | nil => simp [validL] at hv
          | cons g rest2 => simpa [pushL0_one, validL] using hv
      | L1 => simpa [pushL0_one, validL] using hv
      | L30 => simpa [pushL0_one, validL] using hv

private theorem encL_pushL0_one (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL0_one L) = (0 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil => exact zero_cons_default_lb.symm
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          change encGuardedHalf specL ((.L0, d + 1) :: rest) = _
          rw [encL_L0, encL_L0, lb_pow_0_succ]
      | L1 =>
          change encGuardedHalf specL ((.L0, 0) :: (.L1, d) :: rest) = _
          rw [encL_L0]; rfl
      | L30 =>
          change encGuardedHalf specL ((.L0, 0) :: (.L30, d) :: rest) = _
          rw [encL_L0]; rfl

-- `pushL30`
private theorem validL_pushL30 (m : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL30 m L) = true := by
  match m with
  | 0 => exact hv
  | 1 =>
      cases L with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 => simpa [pushL30, validL] using hv
          | L1 => simpa [pushL30, validL] using hv
          | L30 =>
              cases rest with
              | nil => simp [validL] at hv
              | cons _ _ => simpa [pushL30, validL] using hv
  | k + 2 =>
      cases L with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 => simpa [pushL30, validL] using hv
          | L1 => simpa [pushL30, validL] using hv
          | L30 =>
              cases rest with
              | nil => simp [validL] at hv
              | cons _ _ => simpa [pushL30, validL] using hv

private theorem encL_pushL30_nil (m : ℕ) :
    encGuardedHalf specL (pushL30 m []) =
      (([1, 1, 1, 0] : List (Fin 2)) ^ m) +> (default : ListBlank (Fin 2)) := by
  match m with
  | 0 => rfl
  | 1 =>
      change (([1] : List (Fin 2)) ^ 3) +> default =
        (([1, 1, 1, 0] : List (Fin 2)) ^ 1) +> default
      simp only [list_pow_one]
      change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default
      rw [zero_cons_default_lb]
  | k + 2 =>
      dsimp only [pushL30]
      rw [encL_L30, encL_L1, encL_nil]
      have htail : (([1] : List (Fin 2)) ^ 3) +> (default : ListBlank (Fin 2)) =
          ([1, 1, 1, 0] : List (Fin 2)) +> default := by
        change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default =
          (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default
        rw [zero_cons_default_lb]
      rw [htail, ← append_assoc_lb, ← list_pow_succ_right]

private theorem encL_pushL30 (m : ℕ) (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL30 m L) =
      (([1, 1, 1, 0] : List (Fin 2)) ^ m) +> encGuardedHalf specL L := by
  cases m with
  | zero => rfl
  | succ m' =>
      cases L with
      | nil => exact encL_pushL30_nil (m' + 1)
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L30 =>
              have hp : pushL30 (m' + 1) ((.L30, d) :: rest) =
                  (.L30, d + m' + 1) :: rest := by
                cases m' <;> rfl
              rw [hp, encL_L30, encL_L30, ← append_assoc_lb, ← list_pow_add,
                show d + m' + 1 + 1 = m' + 1 + (d + 1) by omega]
          | L0 =>
              have hp : pushL30 (m' + 1) ((.L0, d) :: rest) =
                  (.L30, m') :: (.L0, d) :: rest := by
                cases m' <;> rfl
              rw [hp, encL_L30]
          | L1 =>
              have hp : pushL30 (m' + 1) ((.L1, d) :: rest) =
                  (.L30, m') :: (.L1, d) :: rest := by
                cases m' <;> rfl
              rw [hp, encL_L30]

private theorem blL_pushL30 (m : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL30 m L) =
      if L = [] then (if m = 0 then 0 else 4 * m - 1)
      else guardedStackBitLen specL L + 4 * m := by
  cases m with
  | zero => cases L <;> simp [pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons]
  | succ m' =>
      cases L with
      | nil =>
          cases m' with
          | zero => simp [pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
          | succ k => simp [pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          have hne : ((t, d) :: rest = []) = False := by simp
          cases t with
          | L30 =>
              have hp : pushL30 (m' + 1) ((.L30, d) :: rest) =
                  (.L30, d + m' + 1) :: rest := by cases m' <;> rfl
              rw [hp]
              simp only [hne, ↓reduceIte, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30]
              omega
          | L0 =>
              have hp : pushL30 (m' + 1) ((.L0, d) :: rest) =
                  (.L30, m') :: (.L0, d) :: rest := by cases m' <;> rfl
              rw [hp]
              simp only [hne, ↓reduceIte, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L0]
              omega
          | L1 =>
              have hp : pushL30 (m' + 1) ((.L1, d) :: rest) =
                  (.L30, m') :: (.L1, d) :: rest := by cases m' <;> rfl
              rw [hp]
              simp only [hne, ↓reduceIte, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1]
              omega

private theorem hu_pushL30 (m : ℕ) (L : List (TokL × ℕ)) :
    ∃ wr, HalfUpdate specL L (pushL30 m L) 0 wr false ∧ wr ≤ 4 * m := by
  cases m with
  | zero => exact ⟨0, halfUpdate_refl specL L, by omega⟩
  | succ m' =>
      cases L with
      | nil =>
          refine ⟨guardedStackBitLen specL (pushL30 (m' + 1) []),
            by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons] using halfUpdate_caseA specL [] (pushL30 (m' + 1) []) [], ?_⟩
          rw [blL_pushL30]; simp
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L30 =>
              have hp : pushL30 (m' + 1) ((.L30, d) :: rest) =
                  (.L30, d + m' + 1) :: rest := by cases m' <;> rfl
              rw [hp]
              refine ⟨4 * (m' + 1), ?_, le_refl _⟩
              have h := halfUpdate_caseB specL [] [] rest .L30 d (d + m' + 1) (by decide)
              have hpeel : decide (d + m' + 1 < d ∧ 2 ≤ d) = false := by
                simp only [decide_eq_false_iff_not]; omega
              have hsub1 : (d - (d + m' + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                rw [Nat.sub_eq_zero_of_le (by omega)]; simp
              have hsub2 : (d + m' + 1 - d) * specL.stride .L30 * (specL.word .L30).length = 4 * (m' + 1) := by
                simp [specL]; omega
              rw [hpeel, hsub1, hsub2] at h; simpa [guardedStackBitLen_nil, guardedStackBitLen_cons] using h
          | L0 =>
              have hp : pushL30 (m' + 1) ((.L0, d) :: rest) =
                  (.L30, m') :: (.L0, d) :: rest := by cases m' <;> rfl
              rw [hp]
              refine ⟨4 * (m' + 1), ?_, le_refl _⟩
              have h := halfUpdate_caseA specL [] [(.L30, m')] ((.L0, d) :: rest)
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30] using h
          | L1 =>
              have hp : pushL30 (m' + 1) ((.L1, d) :: rest) =
                  (.L30, m') :: (.L1, d) :: rest := by cases m' <;> rfl
              rw [hp]
              refine ⟨4 * (m' + 1), ?_, le_refl _⟩
              have h := halfUpdate_caseA specL [] [(.L30, m')] ((.L1, d) :: rest)
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30] using h

-- `pushL_10` and `pushL_110`
private theorem validL_pushL_10 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL_10 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          cases rest with
          | nil => simp [validL] at hv
          | cons g rest2 => simpa [pushL_10, validL] using hv
      | L1 => simpa [pushL_10, validL] using hv
      | L30 => simpa [pushL_10, validL] using hv

private theorem validL_pushL_110 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL_110 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          cases rest with
          | nil => simp [validL] at hv
          | cons g rest2 => simpa [pushL_110, validL] using hv
      | L1 => simpa [pushL_110, validL] using hv
      | L30 => simpa [pushL_110, validL] using hv

private theorem encL_pushL_10 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL_10 L) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil =>
      change (1 : Fin 2) >> default = (1 : Fin 2) >> (0 : Fin 2) >> default
      rw [zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          change encGuardedHalf specL ((.L1, 0) :: (.L0, d + 1) :: rest) = _
          rw [encL_L1, encL_L0, encL_L0, lb_pow_0_succ]; rfl
      | L1 =>
          change encGuardedHalf specL ((.L1, 0) :: (.L0, 0) :: (.L1, d) :: rest) = _
          rw [encL_L1, encL_L0]; rfl
      | L30 =>
          change encGuardedHalf specL ((.L1, 0) :: (.L0, 0) :: (.L30, d) :: rest) = _
          rw [encL_L1, encL_L0]; rfl

private theorem encL_pushL_110 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL_110 L) =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil =>
      change (1 : Fin 2) >> (1 : Fin 2) >> default =
        (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default
      rw [zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          change encGuardedHalf specL ((.L1, 1) :: (.L0, d + 1) :: rest) = _
          rw [encL_L1, encL_L0, encL_L0, lb_pow_0_succ]; rfl
      | L1 =>
          change encGuardedHalf specL ((.L1, 1) :: (.L0, 0) :: (.L1, d) :: rest) = _
          rw [encL_L1, encL_L0]; rfl
      | L30 =>
          change encGuardedHalf specL ((.L1, 1) :: (.L0, 0) :: (.L30, d) :: rest) = _
          rw [encL_L1, encL_L0]; rfl

private theorem blL_pushL_10 (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL_10 L) =
      if L = [] then 1 else guardedStackBitLen specL L + 2 := by
  cases L with
  | nil => simp [pushL_10, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushL_10, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblL_L1, fblL_L30] <;> omega

private theorem blL_pushL_110 (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL_110 L) =
      if L = [] then 2 else guardedStackBitLen specL L + 3 := by
  cases L with
  | nil => simp [pushL_110, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushL_110, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblL_L1, fblL_L30] <;> omega

private theorem hu_pushL_10 (L : List (TokL × ℕ)) :
    ∃ wr, HalfUpdate specL L (pushL_10 L) 0 wr false ∧ wr ≤ 2 := by
  cases L with
  | nil =>
      exact ⟨1, halfUpdate_caseA specL [] [(.L1, 0)] [], by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨2, ?_, le_refl 2⟩
          have h := halfUpdate_caseB specL [] [(.L1, 0)] rest .L0 d (d + 1) (by decide)
          have hpeel : decide (d + 1 < d ∧ 2 ≤ d) = false := by
            simp only [decide_eq_false_iff_not]; omega
          rw [hpeel] at h; simpa [pushL_10, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
      | L1 =>
          refine ⟨2, ?_, le_refl 2⟩
          have h := halfUpdate_caseA specL [] [(.L1, 0), (.L0, 0)] ((.L1, d) :: rest)
          simpa [pushL_10, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using h
      | L30 =>
          refine ⟨2, ?_, le_refl 2⟩
          have h := halfUpdate_caseA specL [] [(.L1, 0), (.L0, 0)] ((.L30, d) :: rest)
          simpa [pushL_10, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using h

private theorem hu_pushL_110 (L : List (TokL × ℕ)) :
    ∃ wr, HalfUpdate specL L (pushL_110 L) 0 wr false ∧ wr ≤ 3 := by
  cases L with
  | nil =>
      exact ⟨2, halfUpdate_caseA specL [] [(.L1, 1)] [], by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨3, ?_, le_refl 3⟩
          have h := halfUpdate_caseB specL [] [(.L1, 1)] rest .L0 d (d + 1) (by decide)
          have hpeel : decide (d + 1 < d ∧ 2 ≤ d) = false := by
            simp only [decide_eq_false_iff_not]; omega
          rw [hpeel] at h; simpa [pushL_110, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
      | L1 =>
          refine ⟨3, ?_, le_refl 3⟩
          have h := halfUpdate_caseA specL [] [(.L1, 1), (.L0, 0)] ((.L1, d) :: rest)
          simpa [pushL_110, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using h
      | L30 =>
          refine ⟨3, ?_, le_refl 3⟩
          have h := halfUpdate_caseA specL [] [(.L1, 1), (.L0, 0)] ((.L30, d) :: rest)
          simpa [pushL_110, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using h

private theorem hu_pushL30_on_110 (m : ℕ) (L : List (TokL × ℕ)) :
    ∃ wr, HalfUpdate specL L (pushL30 m (pushL_110 L)) 0 wr false ∧ wr ≤ 4 * m + 3 := by
  cases m with
  | zero =>
      rcases hu_pushL_110 L with ⟨wr, hhu, hle⟩
      exact ⟨wr, hhu, by omega⟩
  | succ m' =>
      cases L with
      | nil =>
          have hp : pushL30 (m' + 1) (pushL_110 []) = [(.L30, m'), (.L1, 1)] := by
            cases m' <;> rfl
          rw [hp]
          refine ⟨4 * (m' + 1) + 2, ?_, by omega⟩
          have h := halfUpdate_caseA specL [] [(.L30, m'), (.L1, 1)] []
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1] using h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 =>
              have hp : pushL30 (m' + 1) (pushL_110 ((.L0, d) :: rest)) =
                  [(.L30, m'), (.L1, 1)] ++ (.L0, d + 1) :: rest := by
                cases m' <;> rfl
              rw [hp]
              refine ⟨4 * (m' + 1) + 3, ?_, by omega⟩
              have h := halfUpdate_caseB specL [] [(.L30, m'), (.L1, 1)] rest .L0 d (d + 1) (by decide)
              have hpeel : decide (d + 1 < d ∧ 2 ≤ d) = false := by
                simp only [decide_eq_false_iff_not]; omega
              rw [hpeel] at h; simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, Nat.add_assoc] using h
          | L1 =>
              have hp : pushL30 (m' + 1) (pushL_110 ((.L1, d) :: rest)) =
                  [(.L30, m'), (.L1, 1), (.L0, 0)] ++ (.L1, d) :: rest := by
                cases m' <;> rfl
              rw [hp]
              refine ⟨4 * (m' + 1) + 3, ?_, by omega⟩
              have h := halfUpdate_caseA specL [] [(.L30, m'), (.L1, 1), (.L0, 0)] ((.L1, d) :: rest)
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1, fblL_L0, Nat.add_assoc] using h
          | L30 =>
              have hp : pushL30 (m' + 1) (pushL_110 ((.L30, d) :: rest)) =
                  [(.L30, m'), (.L1, 1), (.L0, 0)] ++ (.L30, d) :: rest := by
                cases m' <;> rfl
              rw [hp]
              refine ⟨4 * (m' + 1) + 3, ?_, by omega⟩
              have h := halfUpdate_caseA specL [] [(.L30, m'), (.L1, 1), (.L0, 0)] ((.L30, d) :: rest)
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1, fblL_L0, Nat.add_assoc] using h

-- `pushL1_1`, `pushL1_2`, `pushL1_3`
private theorem validL_pushL1_1 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL1_1 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => simpa [pushL1_1, validL] using hv
      | L30 =>
          cases d with
          | zero =>
              have ht := validL_pushL0_one (validL_tail hv)
              cases rest with
              | nil => simp [validL] at hv
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 <;> simpa [pushL1_1, pushL0_one, validL] using ht
          | succ d' =>
              have hv' : validL ((.L30, d') :: rest) = true := by
                cases rest with
                | nil => simp [validL] at hv
                | cons _ _ => exact hv
              simpa [pushL1_1, validL] using hv'
      | L1 =>
          match d with
          | 0 =>
              cases rest with
              | nil => rfl
              | cons g rest2 =>
                  rcases g with ⟨t2, _⟩
                  cases t2 <;> simp [pushL1_1, validL] at hv ⊢
                  exact hv
          | 1 =>
              cases rest with
              | nil => rfl
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      cases e with
                      | zero => exact validL_pushL30 1 (validL_tail (validL_tail hv))
                      | succ e' =>
                          have hrest2 : validL ((.L0, e') :: rest2) = true := by
                            have ht := validL_tail hv
                            cases rest2 with
                            | nil => simp [validL] at ht
                            | cons _ _ => exact ht
                          simpa [pushL1_1, validL] using hrest2
                  | L1 => simp [validL] at hv
                  | L30 => simp [validL] at hv
          | k + 2 =>
              cases rest with
              | nil => rfl
              | cons g rest2 =>
                  rcases g with ⟨t2, _⟩
                  cases t2 with
                  | L0 =>
                      have ht := validL_tail hv
                      change ((k + 3 != 2) && validL _) = true
                      have hne : (k + 3 != 2) = true := by
                        simp only [bne_iff_ne, ne_eq]; omega
                      rw [hne, Bool.true_and]; exact ht
                  | L1 => simp [validL] at hv
                  | L30 => simp [validL] at hv

private theorem encL_pushL1_1 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL1_1 L) = (1 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => dsimp only [pushL1_1]; rw [encL_L1]; rfl
      | L30 =>
          cases d with
          | zero =>
              change encGuardedHalf specL ((.L1, 3) :: pushL0_one rest) = _
              rw [encL_L1, encL_pushL0_one, encL_L30]; rfl
          | succ d' =>
              change encGuardedHalf specL ((.L1, 3) :: (.L0, 0) :: (.L30, d') :: rest) = _
              rw [encL_L1, encL_L0, encL_L30, encL_L30, lb_pow_1110_succ]; rfl
      | L1 =>
          match d with
          | 0 =>
              change encGuardedHalf specL ((.L1, 1) :: rest) = _
              rw [encL_L1, encL_L1, lb_pow_1_succ]
          | 1 =>
              cases rest with
              | nil => have hp : pushL1_1 [(.L1, 1)] = [(.L1, 2)] := rfl; rw [hp, encL_L1, encL_L1, lb_pow_1_succ]
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      cases e with
                      | zero =>
                          change encGuardedHalf specL (pushL30 1 rest2) = _
                          rw [encL_pushL30, encL_L1, encL_L0]; rfl
                      | succ e' =>
                          change encGuardedHalf specL ((.L30, 0) :: (.L0, e') :: rest2) = _
                          rw [encL_L30, encL_L0, encL_L1, encL_L0, lb_pow_0_succ]; rfl
                  | L1 =>
                      change encGuardedHalf specL ((.L1, 2) :: (.L1, e) :: rest2) = _
                      rw [encL_L1 2, encL_L1 1, lb_pow_1_succ]
                  | L30 =>
                      change encGuardedHalf specL ((.L1, 2) :: (.L30, e) :: rest2) = _
                      rw [encL_L1, encL_L1, lb_pow_1_succ]
          | k + 2 =>
              change encGuardedHalf specL ((.L1, k + 3) :: rest) = _
              rw [encL_L1, encL_L1, lb_pow_1_succ]

private theorem blL_pushL1_1 {L : List (TokL × ℕ)} (hv : validL L = true) :
    guardedStackBitLen specL (pushL1_1 L) = guardedStackBitLen specL L + 1 := by
  cases L with
  | nil => simp [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => simp [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega
      | L30 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp [validL] at hv
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 <;> simp [pushL1_1, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons,
                    fblL_L0, fblL_L1, fblL_L30] <;> omega
          | succ d' =>
              simp [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30]; omega
      | L1 =>
          match d with
          | 0 => simp [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega
          | 1 =>
              cases rest with
              | nil => simp [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      cases e with
                      | zero =>
                          cases rest2 with
                          | nil =>
                              have ht := validL_tail hv
                              simp [validL] at ht
                          | cons h rest3 =>
                              change guardedStackBitLen specL (pushL30 1 (h :: rest3)) = _
                              rw [blL_pushL30]
                              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega
                      | succ e' =>
                          simp [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1, fblL_L0]; omega
                  | L1 => simp [validL] at hv
                  | L30 => simp [validL] at hv
          | k + 2 =>
              simp [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega

private theorem hu_pushL1_1 {L : List (TokL × ℕ)} (hv : validL L = true) :
    ∃ rd wr pL, HalfUpdate specL L (pushL1_1 L) rd wr pL ∧ rd ≤ 4 ∧ wr ≤ 5 := by
  cases L with
  | nil =>
      exact ⟨0, 1, false, halfUpdate_caseA specL [] [(.L1, 0)] [], by omega, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          exact ⟨0, 1, false, halfUpdate_caseA specL [] [(.L1, 0)] ((.L0, d) :: rest),
            by omega, by omega⟩
      | L30 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp [validL] at hv
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      refine ⟨4, 5, false, ?_, le_refl 4, le_refl 5⟩
                      have h := halfUpdate_caseB specL [(.L30, 0)] [(.L1, 3)] rest2 .L0 e (e + 1) (by decide)
                      have hpeel : decide (e + 1 < e ∧ 2 ≤ e) = false := by
                        simp only [decide_eq_false_iff_not]; omega
                      rw [hpeel] at h; simpa [pushL1_1, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
                  | L1 =>
                      refine ⟨4, 5, false, ?_, le_refl 4, le_refl 5⟩
                      have h := halfUpdate_caseA specL [(.L30, 0)] [(.L1, 3), (.L0, 0)] ((.L1, e) :: rest2)
                      simpa [pushL1_1, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1, fblL_L0] using h
                  | L30 => simp [validL] at hv
          | succ d' =>
              refine ⟨4, 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, le_refl 4, le_refl 5⟩
              have h := halfUpdate_caseB specL [] [(.L1, 3), (.L0, 0)] rest .L30 (d' + 1) d' (by decide)
              have hs1 : (d' + 1 - d') * specL.stride .L30 * (specL.word .L30).length = 4 := by
                simp [specL]
              have hs2 : (d' - (d' + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                simp [specL]
              rw [hs1, hs2] at h
              simpa [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using h
      | L1 =>
          match d with
          | 0 =>
              refine ⟨0, 1, false, ?_, by omega, by omega⟩
              have h := halfUpdate_caseB specL [] [] rest .L1 0 1 (by decide)
              simpa [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, specL] using h
          | 1 =>
              cases rest with
              | nil =>
                  refine ⟨0, 1, false, ?_, by omega, by omega⟩
                  have h := halfUpdate_caseB specL [] [] [] .L1 1 2 (by decide)
                  simpa [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, specL] using h
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      cases e with
                      | zero =>
                          cases rest2 with
                          | nil =>
                              have ht := validL_tail hv; simp [validL] at ht
                          | cons h3 rest3 =>
                              rcases h3 with ⟨t3, d3⟩
                              cases t3 with
                              | L30 =>
                                  refine ⟨3, 4, false, ?_, by omega, by omega⟩
                                  have h := halfUpdate_caseB specL [(.L1, 1), (.L0, 0)] [] rest3 .L30 d3 (d3 + 1) (by decide)
                                  have hpeel : decide (d3 + 1 < d3 ∧ 2 ≤ d3) = false := by
                                    simp only [decide_eq_false_iff_not]; omega
                                  have hs1 : (d3 - (d3 + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                                    simp [specL]
                                  have hs2 : (d3 + 1 - d3) * specL.stride .L30 * (specL.word .L30).length = 4 := by
                                    simp [specL]
                                  rw [hpeel, hs1, hs2] at h
                                  simpa [pushL1_1, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using h
                              | L0 =>
                                  have ht := validL_tail hv; simp [validL] at ht
                              | L1 =>
                                  refine ⟨3, 4, false, ?_, by omega, by omega⟩
                                  have h := halfUpdate_caseA specL [(.L1, 1), (.L0, 0)] [(.L30, 0)] ((.L1, d3) :: rest3)
                                  simpa [pushL1_1, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30] using h
                      | succ e' =>
                          refine ⟨3, 4, decide (e' < e' + 1 ∧ 2 ≤ e' + 1), ?_, by omega, by omega⟩
                          have h := halfUpdate_caseB specL [(.L1, 1)] [(.L30, 0)] rest2 .L0 (e' + 1) e' (by decide)
                          have hs1 : (e' + 1 - e') * specL.stride .L0 * (specL.word .L0).length = 1 := by
                            simp [specL]
                          have hs2 : (e' - (e' + 1)) * specL.stride .L0 * (specL.word .L0).length = 0 := by
                            simp [specL]
                          rw [hs1, hs2] at h
                          simpa [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L30] using h
                  | L1 => simp [validL] at hv
                  | L30 => simp [validL] at hv
          | k + 2 =>
              refine ⟨0, 1, false, ?_, by omega, by omega⟩
              have h := halfUpdate_caseB specL [] [] rest .L1 (k + 2) (k + 3) (by decide)
              have hpeel : decide (k + 3 < k + 2 ∧ 2 ≤ k + 2) = false := by
                simp only [decide_eq_false_iff_not]; omega
              have hs1 : (k + 2 - (k + 3)) * specL.stride .L1 * (specL.word .L1).length = 0 := by
                simp [specL]
              have hs2 : (k + 3 - (k + 2)) * specL.stride .L1 * (specL.word .L1).length = 1 := by
                simp [specL]
              rw [hpeel, hs1, hs2] at h
              simpa [pushL1_1, guardedStackBitLen_nil, guardedStackBitLen_cons] using h
private theorem hu_pushL30_on_pushL1_1 (m : ℕ) {L : List (TokL × ℕ)} (hv : validL L = true) :
    ∃ rd wr pL, HalfUpdate specL L (pushL30 m (pushL1_1 L)) rd wr pL ∧
      rd ≤ 4 ∧ wr ≤ 4 * m + 5 := by
  cases m with
  | zero =>
      rcases hu_pushL1_1 hv with ⟨rd, wr, pL, hhu, hrd, hwr⟩
      exact ⟨rd, wr, pL, hhu, hrd, by omega⟩
  | succ m' =>
      cases L with
      | nil =>
          have hp : pushL30 (m' + 1) (pushL1_1 []) = [(.L30, m'), (.L1, 0)] := by
            cases m' <;> rfl
          rw [hp]
          refine ⟨0, 4 * (m' + 1) + 1, false, ?_, by omega, by omega⟩
          have h := halfUpdate_caseA specL [] [(.L30, m'), (.L1, 0)] []
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1] using h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 =>
              have hp : pushL30 (m' + 1) (pushL1_1 ((.L0, d) :: rest)) =
                  [(.L30, m'), (.L1, 0)] ++ (.L0, d) :: rest := by cases m' <;> rfl
              rw [hp]
              refine ⟨0, 4 * (m' + 1) + 1, false, ?_, by omega, by omega⟩
              have h := halfUpdate_caseA specL [] [(.L30, m'), (.L1, 0)] ((.L0, d) :: rest)
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1] using h
          | L30 =>
              cases d with
              | zero =>
                  cases rest with
                  | nil => simp [validL] at hv
                  | cons g rest2 =>
                      rcases g with ⟨t2, e⟩
                      cases t2 with
                      | L0 =>
                          have hp : pushL30 (m' + 1) (pushL1_1 ((.L30, 0) :: (.L0, e) :: rest2)) =
                              [(.L30, m'), (.L1, 3)] ++ (.L0, e + 1) :: rest2 := by cases m' <;> rfl
                          rw [hp]
                          refine ⟨4, 4 * (m' + 1) + 5, false, ?_, le_refl 4, le_refl _⟩
                          have h := halfUpdate_caseB specL [(.L30, 0)] [(.L30, m'), (.L1, 3)] rest2 .L0 e (e + 1) (by decide)
                          have hpeel : decide (e + 1 < e ∧ 2 ≤ e) = false := by
                            simp only [decide_eq_false_iff_not]; omega
                          rw [hpeel] at h; simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, Nat.add_assoc] using h
                      | L1 =>
                          have hp : pushL30 (m' + 1) (pushL1_1 ((.L30, 0) :: (.L1, e) :: rest2)) =
                              [(.L30, m'), (.L1, 3), (.L0, 0)] ++ (.L1, e) :: rest2 := by cases m' <;> rfl
                          rw [hp]
                          refine ⟨4, 4 * (m' + 1) + 5, false, ?_, le_refl 4, le_refl _⟩
                          have h := halfUpdate_caseA specL [(.L30, 0)] [(.L30, m'), (.L1, 3), (.L0, 0)] ((.L1, e) :: rest2)
                          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1, fblL_L0, Nat.add_assoc] using h
                      | L30 => simp [validL] at hv
              | succ d' =>
                  have hp : pushL30 (m' + 1) (pushL1_1 ((.L30, d' + 1) :: rest)) =
                      [(.L30, m'), (.L1, 3), (.L0, 0)] ++ (.L30, d') :: rest := by cases m' <;> rfl
                  rw [hp]
                  refine ⟨4, 4 * (m' + 1) + 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, le_refl 4, le_refl _⟩
                  have h := halfUpdate_caseB specL [] [(.L30, m'), (.L1, 3), (.L0, 0)] rest .L30 (d' + 1) d' (by decide)
                  have hs1 : (d' + 1 - d') * specL.stride .L30 * (specL.word .L30).length = 4 := by
                    simp [specL]
                  have hs2 : (d' - (d' + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                    simp [specL]
                  rw [hs1, hs2] at h
                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1, fblL_L0, Nat.add_assoc] using h
          | L1 =>
              match d with
              | 0 =>
                  have hp : pushL30 (m' + 1) (pushL1_1 ((.L1, 0) :: rest)) =
                      [(.L30, m')] ++ (.L1, 1) :: rest := by cases m' <;> rfl
                  rw [hp]
                  refine ⟨0, 4 * (m' + 1) + 1, false, ?_, by omega, by omega⟩
                  have h := halfUpdate_caseB specL [] [(.L30, m')] rest .L1 0 1 (by decide)
                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
              | 1 =>
                  cases rest with
                  | nil =>
                      have hp : pushL30 (m' + 1) (pushL1_1 [(.L1, 1)]) =
                          [(.L30, m'), (.L1, 2)] := by cases m' <;> rfl
                      rw [hp]
                      refine ⟨0, 4 * (m' + 1) + 1, false, ?_, by omega, by omega⟩
                      have h := halfUpdate_caseB specL [] [(.L30, m')] [] .L1 1 2 (by decide)
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using h
                  | cons g rest2 =>
                      rcases g with ⟨t2, e⟩
                      cases t2 with
                      | L0 =>
                          cases e with
                          | zero =>
                              cases rest2 with
                              | nil => have ht := validL_tail hv; simp [validL] at ht
                              | cons h3 rest3 =>
                                  rcases h3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | L30 =>
                                      have hp : pushL30 (m' + 1) (pushL1_1 ((.L1, 1) :: (.L0, 0) :: (.L30, d3) :: rest3)) =
                                          (.L30, d3 + m' + 2) :: rest3 := by
                                        have hp1 : pushL1_1 ((.L1, 1) :: (.L0, 0) :: (.L30, d3) :: rest3) =
                                            (.L30, d3 + 1) :: rest3 := rfl
                                        rw [hp1]; cases m' with | zero => simp [pushL30] | succ _ => simp [pushL30]; omega
                                      rw [hp]
                                      refine ⟨3, 4 * (m' + 2), false, ?_, by omega, by omega⟩
                                      have h := halfUpdate_caseB specL [(.L1, 1), (.L0, 0)] [] rest3 .L30 d3 (d3 + m' + 2) (by decide)
                                      have hpeel : decide (d3 + m' + 2 < d3 ∧ 2 ≤ d3) = false := by
                                        simp only [decide_eq_false_iff_not]; omega
                                      have hs1 : (d3 - (d3 + m' + 2)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                                        rw [Nat.sub_eq_zero_of_le (by omega)]; simp
                                      have hs2 : (d3 + m' + 2 - d3) * specL.stride .L30 * (specL.word .L30).length = 4 * (m' + 2) := by
                                        simp [specL]; omega
                                      rw [hpeel, hs1, hs2] at h
                                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using h
                                  | L0 => have ht := validL_tail hv; simp [validL] at ht
                                  | L1 =>
                                      have hp : pushL30 (m' + 1) (pushL1_1 ((.L1, 1) :: (.L0, 0) :: (.L1, d3) :: rest3)) =
                                          [(.L30, m' + 1)] ++ (.L1, d3) :: rest3 := by
                                        have hp1 : pushL1_1 ((.L1, 1) :: (.L0, 0) :: (.L1, d3) :: rest3) =
                                            (.L30, 0) :: (.L1, d3) :: rest3 := rfl
                                        rw [hp1]; cases m' <;> simp [pushL30]
                                      rw [hp]
                                      refine ⟨3, 4 * (m' + 2), false, ?_, by omega, by omega⟩
                                      have h := halfUpdate_caseA specL [(.L1, 1), (.L0, 0)] [(.L30, m' + 1)] ((.L1, d3) :: rest3)
                                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30, Nat.add_assoc] using h
                          | succ e' =>
                              have hp : pushL30 (m' + 1) (pushL1_1 ((.L1, 1) :: (.L0, e' + 1) :: rest2)) =
                                  [(.L30, m' + 1)] ++ (.L0, e') :: rest2 := by
                                have hp1 : pushL1_1 ((.L1, 1) :: (.L0, e' + 1) :: rest2) =
                                    (.L30, 0) :: (.L0, e') :: rest2 := rfl
                                rw [hp1]; cases m' <;> simp [pushL30]
                              rw [hp]
                              refine ⟨3, 4 * (m' + 2), decide (e' < e' + 1 ∧ 2 ≤ e' + 1), ?_, by omega, by omega⟩
                              have h := halfUpdate_caseB specL [(.L1, 1)] [(.L30, m' + 1)] rest2 .L0 (e' + 1) e' (by decide)
                              have hs1 : (e' + 1 - e') * specL.stride .L0 * (specL.word .L0).length = 1 := by
                                simp [specL]
                              have hs2 : (e' - (e' + 1)) * specL.stride .L0 * (specL.word .L0).length = 0 := by
                                simp [specL]
                              rw [hs1, hs2] at h
                              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L30, Nat.add_assoc] using h
                      | L1 => simp [validL] at hv
                      | L30 => simp [validL] at hv
              | k + 2 =>
                  have hp : pushL30 (m' + 1) (pushL1_1 ((.L1, k + 2) :: rest)) =
                      [(.L30, m')] ++ (.L1, k + 3) :: rest := by cases m' <;> rfl
                  rw [hp]
                  refine ⟨0, 4 * (m' + 1) + 1, false, ?_, by omega, by omega⟩
                  have h := halfUpdate_caseB specL [] [(.L30, m')] rest .L1 (k + 2) (k + 3) (by decide)
                  have hpeel : decide (k + 3 < k + 2 ∧ 2 ≤ k + 2) = false := by
                    simp only [decide_eq_false_iff_not]; omega
                  have hs1 : (k + 2 - (k + 3)) * specL.stride .L1 * (specL.word .L1).length = 0 := by
                    simp [specL]
                  have hs2 : (k + 3 - (k + 2)) * specL.stride .L1 * (specL.word .L1).length = 1 := by
                    simp [specL]
                  rw [hpeel, hs1, hs2] at h
                  simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30] using h
private theorem validL_pushL1_2 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL1_2 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => simpa [pushL1_2, validL] using hv
      | L30 =>
          cases d with
          | zero =>
              have ht := validL_pushL0_one (validL_tail hv)
              cases rest with
              | nil => simp [validL] at hv
              | cons g rest2 =>
                  rcases g with ⟨t2, _⟩
                  cases t2 <;> simpa [pushL1_2, pushL0_one, validL] using ht
          | succ d' =>
              have hv' : validL ((.L30, d') :: rest) = true := by
                cases rest with
                | nil => simp [validL] at hv
                | cons _ _ => exact hv
              simpa [pushL1_2, validL] using hv'
      | L1 =>
          cases d with
          | zero =>
              cases rest with
              | nil => rfl
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      cases e with
                      | zero => exact validL_pushL30 1 (validL_tail (validL_tail hv))
                      | succ e' =>
                          have ht := validL_tail hv
                          have hrest2 : validL ((.L0, e') :: rest2) = true := by
                            cases rest2 with
                            | nil => simp [validL] at ht
                            | cons _ _ => exact ht
                          simpa [pushL1_2, validL] using hrest2
                  | L1 => simp [validL] at hv
                  | L30 => simp [validL] at hv
          | succ k =>
              cases rest with
              | nil => rfl
              | cons g rest2 =>
                  rcases g with ⟨t2, _⟩
                  cases t2 with
                  | L0 =>
                      have ht := validL_tail hv
                      change ((k + 3 != 2) && validL _) = true
                      have hne : (k + 3 != 2) = true := by
                        simp only [bne_iff_ne, ne_eq]; omega
                      rw [hne, Bool.true_and]; exact ht
                  | L1 => simp [validL] at hv
                  | L30 => simp [validL] at hv

private theorem encL_pushL1_2 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL1_2 L) =
      (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => dsimp only [pushL1_2]; rw [encL_L1]; rfl
      | L30 =>
          cases d with
          | zero =>
              change encGuardedHalf specL ((.L1, 4) :: pushL0_one rest) = _
              rw [encL_L1, encL_pushL0_one, encL_L30]; rfl
          | succ d' =>
              change encGuardedHalf specL ((.L1, 4) :: (.L0, 0) :: (.L30, d') :: rest) = _
              rw [encL_L1, encL_L0, encL_L30, encL_L30, lb_pow_1110_succ]; rfl
      | L1 =>
          cases d with
          | zero =>
              cases rest with
              | nil => have hp : pushL1_2 [(.L1, 0)] = [(.L1, 2)] := rfl; rw [hp, encL_L1, encL_L1]; rfl
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      cases e with
                      | zero =>
                          change encGuardedHalf specL (pushL30 1 rest2) = _
                          rw [encL_pushL30, encL_L1, encL_L0]; rfl
                      | succ e' =>
                          change encGuardedHalf specL ((.L30, 0) :: (.L0, e') :: rest2) = _
                          rw [encL_L30, encL_L0, encL_L1, encL_L0, lb_pow_0_succ]; rfl
                  | L1 =>
                      change encGuardedHalf specL ((.L1, 2) :: (.L1, e) :: rest2) = _
                      rw [encL_L1 2, encL_L1 0]; rfl
                  | L30 =>
                      change encGuardedHalf specL ((.L1, 2) :: (.L30, e) :: rest2) = _
                      rw [encL_L1, encL_L1]; rfl
          | succ k =>
              change encGuardedHalf specL ((.L1, k + 3) :: rest) = _
              rw [encL_L1, encL_L1, lb_pow_1_succ, lb_pow_1_succ]

private theorem blL_pushL1_2 {L : List (TokL × ℕ)} (hv : validL L = true) :
    guardedStackBitLen specL (pushL1_2 L) = guardedStackBitLen specL L + 2 := by
  cases L with
  | nil => simp [pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => simp [pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega
      | L30 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp [validL] at hv
              | cons g rest2 =>
                  rcases g with ⟨t2, _⟩
                  cases t2 <;> simp [pushL1_2, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons,
                    fblL_L0, fblL_L1, fblL_L30] <;> omega
          | succ d' =>
              simp [pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30]; omega
      | L1 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp [pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 =>
                      cases e with
                      | zero =>
                          cases rest2 with
                          | nil => have ht := validL_tail hv; simp [validL] at ht
                          | cons h rest3 =>
                              change guardedStackBitLen specL (pushL30 1 (h :: rest3)) = _
                              rw [blL_pushL30]
                              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega
                      | succ e' =>
                          simp [pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L1, fblL_L0]; omega
                  | L1 => simp [validL] at hv
                  | L30 => simp [validL] at hv
          | succ k => simp [pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega

private theorem validL_pushL1_3 {L : List (TokL × ℕ)} (hv : validL L = true) :
    validL (pushL1_3 L) = true := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          cases rest with
          | nil => rfl
          | cons g rest2 =>
              rcases g with ⟨t2, _⟩
              cases t2 with
              | L0 =>
                  have ht := validL_tail hv
                  change ((d + 3 != 2) && validL _) = true
                  have hne : (d + 3 != 2) = true := by
                    simp only [bne_iff_ne, ne_eq]; omega
                  rw [hne, Bool.true_and]; exact ht
              | L1 => simp [validL] at hv
              | L30 => simp [validL] at hv
      | L0 =>
          cases d with
          | zero => exact validL_pushL30 1 (validL_tail hv)
          | succ e' =>
              have hrest : validL ((.L0, e') :: rest) = true := by
                cases rest with
                | nil => simp [validL] at hv
                | cons _ _ => exact hv
              simpa [pushL1_3, validL] using hrest
      | L30 =>
          cases d with
          | zero =>
              have ht := validL_pushL0_one (validL_tail hv)
              cases rest with
              | nil => simp [validL] at hv
              | cons g rest2 =>
                  rcases g with ⟨t2, _⟩
                  cases t2 <;> simpa [pushL1_3, pushL0_one, validL] using ht
          | succ d' =>
              have hv' : validL ((.L30, d') :: rest) = true := by
                cases rest with
                | nil => simp [validL] at hv
                | cons _ _ => exact hv
              simpa [pushL1_3, validL] using hv'

private theorem encL_pushL1_3 (L : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL1_3 L) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          change encGuardedHalf specL ((.L1, d + 3) :: rest) = _
          rw [encL_L1, encL_L1, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ]
      | L0 =>
          cases d with
          | zero =>
              change encGuardedHalf specL (pushL30 1 rest) = _
              rw [encL_pushL30, encL_L0]; rfl
          | succ e' =>
              change encGuardedHalf specL ((.L30, 0) :: (.L0, e') :: rest) = _
              rw [encL_L30, encL_L0, encL_L0, lb_pow_0_succ]; rfl
      | L30 =>
          cases d with
          | zero =>
              change encGuardedHalf specL ((.L1, 5) :: pushL0_one rest) = _
              rw [encL_L1, encL_pushL0_one, encL_L30]; rfl
          | succ d' =>
              change encGuardedHalf specL ((.L1, 5) :: (.L0, 0) :: (.L30, d') :: rest) = _
              rw [encL_L1, encL_L0, encL_L30, encL_L30, lb_pow_1110_succ]; rfl

private theorem blL_pushL1_3 {L : List (TokL × ℕ)} (hv : validL L = true) :
    guardedStackBitLen specL (pushL1_3 L) = guardedStackBitLen specL L + 3 := by
  cases L with
  | nil => simp [pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => simp [pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega
      | L0 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp [validL] at hv
              | cons h rest2 =>
                  change guardedStackBitLen specL (pushL30 1 (h :: rest2)) = _
                  rw [blL_pushL30]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0]; omega
          | succ e' => simp [pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30, fblL_L0]; omega
      | L30 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp [validL] at hv
              | cons g rest2 =>
                  rcases g with ⟨t2, _⟩
                  cases t2 <;> simp [pushL1_3, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons,
                    fblL_L0, fblL_L1, fblL_L30] <;> omega
          | succ d' =>
              simp [pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30]; omega

private theorem hu_L0_pushL1_2 {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L0, d) :: rest) = true) :
    ∃ rd wr pL, HalfUpdate specL ((.L0, d) :: rest) (pushL1_2 (decL0 d rest)) rd wr pL ∧
      rd ≤ 5 ∧ wr ≤ 6 := by
  cases d with
  | zero =>
      have hv_r := validL_tail hv
      cases rest with
      | nil => simp [validL] at hv
      | cons g rest2 =>
          rcases g with ⟨t2, e⟩
          cases t2 with
          | L0 => simp [validL] at hv
          | L30 =>
              cases e with
              | zero =>
                  cases rest2 with
                  | nil => simp [validL] at hv_r
                  | cons h rest3 =>
                      rcases h with ⟨t3, k⟩
                      cases t3 with
                      | L0 =>
                          refine ⟨5, 6, false, ?_, le_refl 5, le_refl 6⟩
                          have hh := halfUpdate_caseB specL [(.L0, 0), (.L30, 0)] [(.L1, 4)] rest3 .L0 k (k + 1) (by decide)
                          have hpeel : decide (k + 1 < k ∧ 2 ≤ k) = false := by
                            simp only [decide_eq_false_iff_not]; omega
                          rw [hpeel] at hh; simpa [decL0, pushL1_2, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using hh
                      | L1 =>
                          refine ⟨5, 6, false, ?_, le_refl 5, le_refl 6⟩
                          have hh := halfUpdate_caseA specL [(.L0, 0), (.L30, 0)] [(.L1, 4), (.L0, 0)] ((.L1, k) :: rest3)
                          simpa [decL0, pushL1_2, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons,
                            fblL_L0, fblL_L30, fblL_L1] using hh
                      | L30 => simp [validL] at hv_r
              | succ e' =>
                  refine ⟨5, 6, decide (e' < e' + 1 ∧ 2 ≤ e' + 1), ?_, le_refl 5, le_refl 6⟩
                  have hh := halfUpdate_caseB specL [(.L0, 0)] [(.L1, 4), (.L0, 0)] rest2 .L30 (e' + 1) e' (by decide)
                  have hs1 : (e' + 1 - e') * specL.stride .L30 * (specL.word .L30).length = 4 := by
                    simp [specL]
                  have hs2 : (e' - (e' + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                    simp [specL]
                  rw [hs1, hs2] at hh
                  simpa [decL0, pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblL_L1] using hh
          | L1 =>
              cases e with
              | zero =>
                  cases rest2 with
                  | nil =>
                      refine ⟨1, 2, false, ?_, by omega, by omega⟩
                      have hh := halfUpdate_caseB specL [(.L0, 0)] [] [] .L1 0 2 (by decide)
                      simpa [decL0, pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using hh
                  | cons h rest3 =>
                      rcases h with ⟨t3, k⟩
                      cases t3 with
                      | L0 =>
                          cases k with
                          | zero =>
                              cases rest3 with
                              | nil => have ht := validL_tail hv_r; simp [validL] at ht
                              | cons h4 rest4 =>
                                  rcases h4 with ⟨t4, d4⟩
                                  cases t4 with
                                  | L30 =>
                                      refine ⟨3, 4, false, ?_, by omega, by omega⟩
                                      have hh := halfUpdate_caseB specL [(.L0, 0), (.L1, 0), (.L0, 0)] [] rest4 .L30 d4 (d4 + 1) (by decide)
                                      have hpeel : decide (d4 + 1 < d4 ∧ 2 ≤ d4) = false := by
                                        simp only [decide_eq_false_iff_not]; omega
                                      have hs1 : (d4 - (d4 + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                                        simp [specL]
                                      have hs2 : (d4 + 1 - d4) * specL.stride .L30 * (specL.word .L30).length = 4 := by
                                        simp [specL]
                                      rw [hpeel, hs1, hs2] at hh
                                      simpa [decL0, pushL1_2, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblL_L1] using hh
                                  | L0 => have ht := validL_tail hv_r; simp [validL] at ht
                                  | L1 =>
                                      refine ⟨3, 4, false, ?_, by omega, by omega⟩
                                      have hh := halfUpdate_caseA specL [(.L0, 0), (.L1, 0), (.L0, 0)] [(.L30, 0)] ((.L1, d4) :: rest4)
                                      simpa [decL0, pushL1_2, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                        fblL_L0, fblL_L1, fblL_L30] using hh
                          | succ k' =>
                              refine ⟨3, 4, decide (k' < k' + 1 ∧ 2 ≤ k' + 1), ?_, by omega, by omega⟩
                              have hh := halfUpdate_caseB specL [(.L0, 0), (.L1, 0)] [(.L30, 0)] rest3 .L0 (k' + 1) k' (by decide)
                              have hs1 : (k' + 1 - k') * specL.stride .L0 * (specL.word .L0).length = 1 := by
                                simp [specL]
                              have hs2 : (k' - (k' + 1)) * specL.stride .L0 * (specL.word .L0).length = 0 := by
                                simp [specL]
                              rw [hs1, hs2] at hh
                              simpa [decL0, pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblL_L1, fblL_L30] using hh
                      | L1 => simp [validL] at hv_r
                      | L30 => simp [validL] at hv_r
              | succ e' =>
                  refine ⟨1, 2, false, ?_, by omega, by omega⟩
                  have hh := halfUpdate_caseB specL [(.L0, 0)] [] rest2 .L1 (e' + 1) (e' + 3) (by decide)
                  have hpeel : decide (e' + 3 < e' + 1 ∧ 2 ≤ e' + 1) = false := by
                    simp only [decide_eq_false_iff_not]; omega
                  have hs1 : (e' + 1 - (e' + 3)) * specL.stride .L1 * (specL.word .L1).length = 0 := by
                    simp [specL]
                  have hs2 : (e' + 3 - (e' + 1)) * specL.stride .L1 * (specL.word .L1).length = 2 := by
                    simp [specL]
                  rw [hpeel, hs1, hs2] at hh
                  simpa [decL0, pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0] using hh
  | succ d' =>
      refine ⟨1, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), ?_, by omega, by omega⟩
      have hh := halfUpdate_caseB specL [] [(.L1, 1)] rest .L0 (d' + 1) d' (by decide)
      have hs1 : (d' + 1 - d') * specL.stride .L0 * (specL.word .L0).length = 1 := by simp [specL]
      have hs2 : (d' - (d' + 1)) * specL.stride .L0 * (specL.word .L0).length = 0 := by simp [specL]
      rw [hs1, hs2] at hh
      simpa [decL0, pushL1_2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1] using hh
private theorem hu_L0_pushL1_3 {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L0, d) :: rest) = true) :
    ∃ rd wr pL, HalfUpdate specL ((.L0, d) :: rest) (pushL1_3 (decL0 d rest)) rd wr pL ∧
      rd ≤ 5 ∧ wr ≤ 7 := by
  cases d with
  | zero =>
      have hv_r := validL_tail hv
      cases rest with
      | nil => simp [validL] at hv
      | cons g rest2 =>
          rcases g with ⟨t2, e⟩
          cases t2 with
          | L0 => simp [validL] at hv
          | L1 =>
              refine ⟨1, 3, false, ?_, by omega, by omega⟩
              have hh := halfUpdate_caseB specL [(.L0, 0)] [] rest2 .L1 e (e + 3) (by decide)
              have hpeel : decide (e + 3 < e ∧ 2 ≤ e) = false := by
                simp only [decide_eq_false_iff_not]; omega
              have hs1 : (e - (e + 3)) * specL.stride .L1 * (specL.word .L1).length = 0 := by
                simp [specL]
              have hs2 : (e + 3 - e) * specL.stride .L1 * (specL.word .L1).length = 3 := by
                simp [specL]
              rw [hpeel, hs1, hs2] at hh
              simpa [decL0, pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0] using hh
          | L30 =>
              cases e with
              | zero =>
                  cases rest2 with
                  | nil => simp [validL] at hv_r
                  | cons h rest3 =>
                      rcases h with ⟨t3, k⟩
                      cases t3 with
                      | L0 =>
                          refine ⟨5, 7, false, ?_, le_refl 5, le_refl 7⟩
                          have hh := halfUpdate_caseB specL [(.L0, 0), (.L30, 0)] [(.L1, 5)] rest3 .L0 k (k + 1) (by decide)
                          have hpeel : decide (k + 1 < k ∧ 2 ≤ k) = false := by
                            simp only [decide_eq_false_iff_not]; omega
                          rw [hpeel] at hh; simpa [decL0, pushL1_3, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] using hh
                      | L1 =>
                          refine ⟨5, 7, false, ?_, le_refl 5, le_refl 7⟩
                          have hh := halfUpdate_caseA specL [(.L0, 0), (.L30, 0)] [(.L1, 5), (.L0, 0)] ((.L1, k) :: rest3)
                          simpa [decL0, pushL1_3, pushL0_one, guardedStackBitLen_nil, guardedStackBitLen_cons,
                            fblL_L0, fblL_L30, fblL_L1] using hh
                      | L30 => simp [validL] at hv_r
              | succ e' =>
                  refine ⟨5, 7, decide (e' < e' + 1 ∧ 2 ≤ e' + 1), ?_, le_refl 5, le_refl 7⟩
                  have hh := halfUpdate_caseB specL [(.L0, 0)] [(.L1, 5), (.L0, 0)] rest2 .L30 (e' + 1) e' (by decide)
                  have hs1 : (e' + 1 - e') * specL.stride .L30 * (specL.word .L30).length = 4 := by
                    simp [specL]
                  have hs2 : (e' - (e' + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                    simp [specL]
                  rw [hs1, hs2] at hh
                  simpa [decL0, pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblL_L1] using hh
  | succ d' =>
      cases d' with
      | zero =>
          cases rest with
          | nil => simp [validL] at hv
          | cons g rest2 =>
              rcases g with ⟨t2, e⟩
              cases t2 with
              | L0 => simp [validL] at hv
              | L30 =>
                  refine ⟨2, 4, false, ?_, by omega, by omega⟩
                  have hh := halfUpdate_caseB specL [(.L0, 1)] [] rest2 .L30 e (e + 1) (by decide)
                  have hpeel : decide (e + 1 < e ∧ 2 ≤ e) = false := by
                    simp only [decide_eq_false_iff_not]; omega
                  have hs1 : (e - (e + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                    simp [specL]
                  have hs2 : (e + 1 - e) * specL.stride .L30 * (specL.word .L30).length = 4 := by
                    simp [specL]
                  rw [hpeel, hs1, hs2] at hh
                  simpa [decL0, pushL1_3, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0] using hh
              | L1 =>
                  refine ⟨2, 4, false, ?_, by omega, by omega⟩
                  have hh := halfUpdate_caseA specL [(.L0, 1)] [(.L30, 0)] ((.L1, e) :: rest2)
                  simpa [decL0, pushL1_3, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblL_L30] using hh
      | succ d'' =>
          refine ⟨2, 4, decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2), ?_, by omega, by omega⟩
          have hh := halfUpdate_caseB specL [] [(.L30, 0)] rest .L0 (d'' + 2) d'' (by decide)
          have hs1 : (d'' + 2 - d'') * specL.stride .L0 * (specL.word .L0).length = 2 := by
            simp [specL]
          have hs2 : (d'' - (d'' + 2)) * specL.stride .L0 * (specL.word .L0).length = 0 := by
            simp [specL]
          rw [hs1, hs2] at hh
          simpa [decL0, pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30] using hh
private theorem hu_pfx_pushL1_3 (u : List (TokL × ℕ)) {rest : List (TokL × ℕ)}
    (hrest : validL rest = true) (hnoL1 : ∀ d r, rest ≠ (.L1, d) :: r)
    (hnoL30 : ∀ d r, rest ≠ (.L30, d) :: r) :
    ∃ rd wr pL, HalfUpdate specL (u ++ rest) (pushL1_3 rest) rd wr pL ∧
      rd ≤ guardedStackBitLen specL u + 1 ∧ wr ≤ 4 := by
  cases rest with
  | nil =>
      refine ⟨guardedStackBitLen specL u, 3, false, ?_, by omega, by omega⟩
      have h := halfUpdate_caseA specL u [(.L1, 2)] []
      simpa [pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1] using h
  | cons f rest2 =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact (hnoL1 d rest2 rfl).elim
      | L30 => exact (hnoL30 d rest2 rfl).elim
      | L0 =>
          cases d with
          | zero =>
              cases rest2 with
              | nil => simp [validL] at hrest
              | cons g rest3 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | L0 => simp [validL] at hrest
                  | L30 =>
                      refine ⟨guardedStackBitLen specL u + 1, 4, false, ?_, by omega, le_refl 4⟩
                      have h := halfUpdate_caseB specL (u ++ [(.L0, 0)]) [] rest3 .L30 e (e + 1) (by decide)
                      have hpeel : decide (e + 1 < e ∧ 2 ≤ e) = false := by
                        simp only [decide_eq_false_iff_not]; omega
                      have hs1 : (e - (e + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by
                        simp [specL]
                      have hs2 : (e + 1 - e) * specL.stride .L30 * (specL.word .L30).length = 4 := by
                        simp [specL]
                      rw [hpeel, hs1, hs2] at h
                      simpa [pushL1_3, pushL30, List.append_assoc, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0] using h
                  | L1 =>
                      refine ⟨guardedStackBitLen specL u + 1, 4, false, ?_, by omega, le_refl 4⟩
                      have h := halfUpdate_caseA specL (u ++ [(.L0, 0)]) [(.L30, 0)] ((.L1, e) :: rest3)
                      simpa [pushL1_3, pushL30, List.append_assoc, sbl_append,
                        guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblL_L30] using h
          | succ e' =>
              refine ⟨guardedStackBitLen specL u + 1, 4, decide (e' < e' + 1 ∧ 2 ≤ e' + 1),
                ?_, by omega, le_refl 4⟩
              have h := halfUpdate_caseB specL u [(.L30, 0)] rest2 .L0 (e' + 1) e' (by decide)
              have hs1 : (e' + 1 - e') * specL.stride .L0 * (specL.word .L0).length = 1 := by
                simp [specL]
              have hs2 : (e' - (e' + 1)) * specL.stride .L0 * (specL.word .L0).length = 0 := by
                simp [specL]
              rw [hs1, hs2] at h
              simpa [pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30] using h
-- Right-side push primitives
private theorem validR_pushR0_one {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR0_one R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          cases rest with
          | nil => simp [validR] at hv
          | cons _ _ => simpa [pushR0_one, validR] using hv
      | R1 | R11 | R2 => simpa [pushR0_one, validR] using hv

private theorem validR_pushR0_two {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR0_two R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          cases rest with
          | nil => simp [validR] at hv
          | cons _ _ => simpa [pushR0_two, validR] using hv
      | R1 | R11 | R2 => simpa [pushR0_two, validR] using hv

private theorem validR_pushR11_body (m : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true)
    (hne : ∀ d rest, R ≠ (.R1, d) :: rest) :
    validR (pushR11_body m R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact (hne d rest rfl).elim
      | R11 =>
          cases rest with
          | nil => rfl
          | cons _ _ => simpa [pushR11_body, validR] using hv
      | R0 => simpa [pushR11_body, validR] using hv
      | R2 => simpa [pushR11_body, validR] using hv

private theorem validR_pushR11 (m : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR11 m R) = true := by
  cases m with
  | zero => exact hv
  | succ m' =>
      cases R with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              have hne : ∀ d' r', rest ≠ (.R1, d') :: r' := by
                intro d' r' he; subst he; simp [validR] at hv
              have hb := validR_pushR11_body m' (validR_tail hv) hne
              change validR ((.R1, 0) :: pushR11_body m' rest) = true
              cases rest with
              | nil => rfl
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | R0 => exact hb
                  | R1 => exact hb
                  | R11 => exact hb
                  | R2 => exact hb
          | R0 => exact validR_pushR11_body m' hv (by simp)
          | R11 => exact validR_pushR11_body m' hv (by simp)
          | R2 => exact validR_pushR11_body m' hv (by simp)

private theorem validR_pushR1 {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR1 R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          have hne : ∀ d' r', rest ≠ (.R1, d') :: r' := by
            intro d' r' he; subst he; simp [validR] at hv
          exact validR_pushR11_body 0 (validR_tail hv) hne
      | R0 | R11 | R2 => simpa [pushR1, validR] using hv

private theorem validR_pushR2 {R : List (TokR × ℕ)} (hv : validR R = true) :
    validR (pushR2 R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R2 =>
          cases rest with
          | nil => rfl
          | cons _ _ => simpa [pushR2, validR] using hv
      | R0 | R1 | R11 => simpa [pushR2, validR] using hv

private theorem encR_pushR0_one (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR0_one R) = (0 : Fin 2) >> encGuardedHalf specR R := by
  cases R with
  | nil => exact zero_cons_default_lb.symm
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          change encGuardedHalf specR ((.R0, d + 1) :: rest) = _
          rw [encR_R0, encR_R0, lb_pow_0_succ]
      | R1 => dsimp only [pushR0_one]; rw [encR_R0]; rfl
      | R11 => dsimp only [pushR0_one]; rw [encR_R0]; rfl
      | R2 => dsimp only [pushR0_one]; rw [encR_R0]; rfl

private theorem encR_pushR0_two (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR0_two R) =
      (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R := by
  cases R with
  | nil =>
      change default = (0 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))
      rw [zero_cons_default_lb, zero_cons_default_lb]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          change encGuardedHalf specR ((.R0, d + 2) :: rest) = _
          rw [encR_R0, encR_R0, lb_pow_0_succ, lb_pow_0_succ]
      | R1 => dsimp only [pushR0_two]; rw [encR_R0]; rfl
      | R11 => dsimp only [pushR0_two]; rw [encR_R0]; rfl
      | R2 => dsimp only [pushR0_two]; rw [encR_R0]; rfl

private theorem encR_pushR11_body (m : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR11_body m R) =
      (([1, 0, 1, 0] : List (Fin 2)) ^ (m + 1)) +> encGuardedHalf specR R := by
  cases R with
  | nil => dsimp only [pushR11_body]; rw [encR_R11]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R11 =>
          change encGuardedHalf specR ((.R11, d + m + 1) :: rest) = _
          rw [encR_R11, encR_R11, ← append_assoc_lb, ← list_pow_add,
            show d + m + 1 + 1 = m + 1 + (d + 1) by omega]
      | R0 | R1 | R2 => dsimp only [pushR11_body]; rw [encR_R11]

private theorem encR_pushR11 (m : ℕ) (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR11 m R) =
      (([1, 0, 1, 0] : List (Fin 2)) ^ m) +> encGuardedHalf specR R := by
  cases m with
  | zero => rfl
  | succ m' =>
      cases R with
      | nil => dsimp only [pushR11]; exact encR_pushR11_body m' []
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              change encGuardedHalf specR ((.R1, 0) :: pushR11_body m' rest) = _
              rw [encR_R1, encR_pushR11_body, encR_R1, pow1010_comm_10]
          | R0 => exact encR_pushR11_body m' ((.R0, d) :: rest)
          | R11 => exact encR_pushR11_body m' ((.R11, d) :: rest)
          | R2 => exact encR_pushR11_body m' ((.R2, d) :: rest)

private theorem encR_pushR1 (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR1 R) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R := by
  cases R with
  | nil => dsimp only [pushR1]; rw [encR_R1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          change encGuardedHalf specR (pushR11_body 0 rest) = _
          rw [encR_pushR11_body, encR_R1]; rfl
      | R0 | R11 | R2 => dsimp only [pushR1]; rw [encR_R1]

private theorem encR_pushR2 (R : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR2 R) =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R := by
  cases R with
  | nil => dsimp only [pushR2]; rw [encR_R2]; rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R2 =>
          change encGuardedHalf specR ((.R2, d + 1) :: rest) = _
          rw [encR_R2, encR_R2, lb_pow_110_succ]
      | R0 | R1 | R11 => dsimp only [pushR2]; rw [encR_R2]; rfl

private theorem blR_pushR0_one {R : List (TokR × ℕ)} (hne : R ≠ []) :
    guardedStackBitLen specR (pushR0_one R) = guardedStackBitLen specR R + 1 := by
  cases R with
  | nil => exact absurd rfl hne
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushR0_one, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0, fblR_R1, fblR_R11, fblR_R2] <;> omega

private theorem blR_pushR11_body (m : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR11_body m R) =
      guardedStackBitLen specR R + 4 * (m + 1) := by
  cases R with
  | nil => simp [pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0, fblR_R1, fblR_R11, fblR_R2] <;> omega

private theorem blR_pushR11 (m : ℕ) (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR11 m R) = guardedStackBitLen specR R + 4 * m := by
  cases m with
  | zero => simp [pushR11]
  | succ m' =>
      cases R with
      | nil => simp [pushR11, blR_pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              change guardedStackBitLen specR ((.R1, 0) :: pushR11_body m' rest) = _
              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, blR_pushR11_body]; omega
          | R0 => exact blR_pushR11_body m' ((.R0, d) :: rest)
          | R11 => exact blR_pushR11_body m' ((.R11, d) :: rest)
          | R2 => exact blR_pushR11_body m' ((.R2, d) :: rest)

private theorem blR_pushR1 (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR1 R) = guardedStackBitLen specR R + 2 := by
  cases R with
  | nil => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          change guardedStackBitLen specR (pushR11_body 0 rest) = _
          rw [blR_pushR11_body]
          simp [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1]; omega
      | R0 | R11 | R2 =>
          simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1]; omega

private theorem blR_pushR2 (R : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR2 R) = guardedStackBitLen specR R + 3 := by
  cases R with
  | nil => simp [pushR2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t <;> simp [pushR2, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2] <;> omega

private theorem pushR1_of_ne_R1 {rest : List (TokR × ℕ)}
    (hnoR1 : ∀ d r, rest ≠ (.R1, d) :: r) :
    pushR1 rest = (.R1, 0) :: rest := by
  cases rest with
  | nil => rfl
  | cons f r' =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact (hnoR1 d r' rfl).elim
      | R0 | R11 | R2 => rfl

private theorem hu_prepend_pushR1 (pfx : List (TokR × ℕ)) (R : List (TokR × ℕ))
    (hv : validR R = true) :
    ∃ rd wr, HalfUpdate specR R (pfx ++ pushR1 R) rd wr false ∧
      rd ≤ 2 ∧ wr ≤ guardedStackBitLen specR pfx + 4 := by
  cases R with
  | nil =>
      refine ⟨0, guardedStackBitLen specR pfx + 2, ?_, by omega, by omega⟩
      have h := halfUpdate_caseA specR [] (pfx ++ [(.R1, 0)]) []
      simpa [pushR1, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] using h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          have hd0 : d = 0 := validR_R1_zero hv
          subst hd0
          cases rest with
          | nil =>
              refine ⟨2, guardedStackBitLen specR pfx + 4, ?_, le_refl 2, le_refl _⟩
              have h := halfUpdate_caseA specR [(.R1, 0)] (pfx ++ [(.R11, 0)]) []
              simpa [pushR1, pushR11_body, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11] using h
          | cons g rest2 =>
              rcases g with ⟨t2, e⟩
              cases t2 with
              | R11 =>
                  refine ⟨2, guardedStackBitLen specR pfx + 4, ?_, le_refl 2, le_refl _⟩
                  have h := halfUpdate_caseB specR [(.R1, 0)] pfx rest2 .R11 e (e + 1) (by decide)
                  have hpeel : decide (e + 1 < e ∧ 2 ≤ e) = false := by
                    simp only [decide_eq_false_iff_not]; omega
                  have hs1 : (e - (e + 1)) * specR.stride .R11 * (specR.word .R11).length = 0 := by
                    simp [specR]
                  have hs2 : (e + 1 - e) * specR.stride .R11 * (specR.word .R11).length = 4 := by
                    simp [specR]
                  rw [hpeel, hs1, hs2] at h
                  simpa [pushR1, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] using h
              | R0 =>
                  refine ⟨2, guardedStackBitLen specR pfx + 4, ?_, le_refl 2, le_refl _⟩
                  have h := halfUpdate_caseA specR [(.R1, 0)] (pfx ++ [(.R11, 0)]) ((.R0, e) :: rest2)
                  simpa [pushR1, pushR11_body, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11] using h
              | R1 =>
                  refine ⟨2, guardedStackBitLen specR pfx + 4, ?_, le_refl 2, le_refl _⟩
                  have h := halfUpdate_caseA specR [(.R1, 0)] (pfx ++ [(.R11, 0)]) ((.R1, e) :: rest2)
                  simpa [pushR1, pushR11_body, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11] using h
              | R2 =>
                  refine ⟨2, guardedStackBitLen specR pfx + 4, ?_, le_refl 2, le_refl _⟩
                  have h := halfUpdate_caseA specR [(.R1, 0)] (pfx ++ [(.R11, 0)]) ((.R2, e) :: rest2)
                  simpa [pushR1, pushR11_body, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11] using h
      | R0 =>
          refine ⟨0, guardedStackBitLen specR pfx + 2, ?_, by omega, by omega⟩
          have h := halfUpdate_caseA specR [] (pfx ++ [(.R1, 0)]) ((.R0, d) :: rest)
          simpa [pushR1, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, List.append_assoc] using h
      | R11 =>
          refine ⟨0, guardedStackBitLen specR pfx + 2, ?_, by omega, by omega⟩
          have h := halfUpdate_caseA specR [] (pfx ++ [(.R1, 0)]) ((.R11, d) :: rest)
          simpa [pushR1, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, List.append_assoc] using h
      | R2 =>
          refine ⟨0, guardedStackBitLen specR pfx + 2, ?_, by omega, by omega⟩
          have h := halfUpdate_caseA specR [] (pfx ++ [(.R1, 0)]) ((.R2, d) :: rest)
          simpa [pushR1, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, List.append_assoc] using h

private theorem hu_prepend_pushR2 (pfx : List (TokR × ℕ)) (R : List (TokR × ℕ)) :
    ∃ wr, HalfUpdate specR R (pfx ++ pushR2 R) 0 wr false ∧
      wr ≤ guardedStackBitLen specR pfx + 3 := by
  cases R with
  | nil =>
      refine ⟨guardedStackBitLen specR pfx + 3, ?_, le_refl _⟩
      have h := halfUpdate_caseA specR [] (pfx ++ [(.R2, 0)]) []
      simpa [pushR2, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2] using h
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R2 =>
          refine ⟨guardedStackBitLen specR pfx + 3, ?_, le_refl _⟩
          have h := halfUpdate_caseB specR [] pfx rest .R2 d (d + 1) (by decide)
          have hpeel : decide (d + 1 < d ∧ 2 ≤ d) = false := by
            simp only [decide_eq_false_iff_not]; omega
          have hs1 : (d - (d + 1)) * specR.stride .R2 * (specR.word .R2).length = 0 := by
            simp [specR]
          have hs2 : (d + 1 - d) * specR.stride .R2 * (specR.word .R2).length = 3 := by
            simp [specR]
          rw [hpeel, hs1, hs2] at h
          simpa [pushR2, guardedStackBitLen_nil, guardedStackBitLen_cons] using h
      | R0 =>
          refine ⟨guardedStackBitLen specR pfx + 3, ?_, le_refl _⟩
          have h := halfUpdate_caseA specR [] (pfx ++ [(.R2, 0)]) ((.R0, d) :: rest)
          simpa [pushR2, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, List.append_assoc] using h
      | R1 =>
          refine ⟨guardedStackBitLen specR pfx + 3, ?_, le_refl _⟩
          have h := halfUpdate_caseA specR [] (pfx ++ [(.R2, 0)]) ((.R1, d) :: rest)
          simpa [pushR2, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, List.append_assoc] using h
      | R11 =>
          refine ⟨guardedStackBitLen specR pfx + 3, ?_, le_refl _⟩
          have h := halfUpdate_caseA specR [] (pfx ++ [(.R2, 0)]) ((.R11, d) :: rest)
          simpa [pushR2, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, List.append_assoc] using h

private theorem hu_pushR11 (m : ℕ) (R : List (TokR × ℕ)) :
    ∃ rd wr, HalfUpdate specR R (pushR11 m R) rd wr false ∧
      rd ≤ 2 ∧ wr ≤ 4 * m + 2 := by
  cases m with
  | zero => exact ⟨0, 0, halfUpdate_refl specR R, by omega, by omega⟩
  | succ m' =>
      cases R with
      | nil =>
          refine ⟨0, 4 * (m' + 1), ?_, by omega, by omega⟩
          have h := halfUpdate_caseA specR [] [(.R11, m')] []
          simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] using h
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              cases rest with
              | nil =>
                  refine ⟨2, 4 * (m' + 1) + 2, ?_, le_refl 2, by omega⟩
                  have h := halfUpdate_caseA specR [(.R1, d)] [(.R1, 0), (.R11, m')] []
                  rw [show 4 * (m' + 1) + 2 = 2 + 4 * (m' + 1) by omega]
                  simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11] using h
              | cons g rest2 =>
                  rcases g with ⟨t2, e⟩
                  cases t2 with
                  | R11 =>
                      refine ⟨2, 4 * (m' + 1) + 2, ?_, le_refl 2, by omega⟩
                      have h := halfUpdate_caseB specR [(.R1, d)] [(.R1, 0)] rest2 .R11 e (e + m' + 1) (by decide)
                      have hpeel : decide (e + m' + 1 < e ∧ 2 ≤ e) = false := by
                        simp only [decide_eq_false_iff_not]; omega
                      have hs1 : (e - (e + m' + 1)) * specR.stride .R11 * (specR.word .R11).length = 0 := by
                        rw [Nat.sub_eq_zero_of_le (by omega)]; simp
                      have hs2 : (e + m' + 1 - e) * specR.stride .R11 * (specR.word .R11).length = 4 * (m' + 1) := by
                        simp [specR]; omega
                      rw [hpeel, hs1, hs2] at h
                      rw [show 4 * (m' + 1) + 2 = 2 + 4 * (m' + 1) by omega]
                      simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] using h
                  | R0 =>
                      refine ⟨2, 4 * (m' + 1) + 2, ?_, le_refl 2, by omega⟩
                      have h := halfUpdate_caseA specR [(.R1, d)] [(.R1, 0), (.R11, m')] ((.R0, e) :: rest2)
                      rw [show 4 * (m' + 1) + 2 = 2 + 4 * (m' + 1) by omega]
                      simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11] using h
                  | R1 =>
                      refine ⟨2, 4 * (m' + 1) + 2, ?_, le_refl 2, by omega⟩
                      have h := halfUpdate_caseA specR [(.R1, d)] [(.R1, 0), (.R11, m')] ((.R1, e) :: rest2)
                      rw [show 4 * (m' + 1) + 2 = 2 + 4 * (m' + 1) by omega]
                      simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11] using h
                  | R2 =>
                      refine ⟨2, 4 * (m' + 1) + 2, ?_, le_refl 2, by omega⟩
                      have h := halfUpdate_caseA specR [(.R1, d)] [(.R1, 0), (.R11, m')] ((.R2, e) :: rest2)
                      rw [show 4 * (m' + 1) + 2 = 2 + 4 * (m' + 1) by omega]
                      simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11] using h
          | R11 =>
              refine ⟨0, 4 * (m' + 1), ?_, by omega, by omega⟩
              have h := halfUpdate_caseB specR [] [] rest .R11 d (d + m' + 1) (by decide)
              have hpeel : decide (d + m' + 1 < d ∧ 2 ≤ d) = false := by
                simp only [decide_eq_false_iff_not]; omega
              have hs1 : (d - (d + m' + 1)) * specR.stride .R11 * (specR.word .R11).length = 0 := by
                rw [Nat.sub_eq_zero_of_le (by omega)]; simp
              have hs2 : (d + m' + 1 - d) * specR.stride .R11 * (specR.word .R11).length = 4 * (m' + 1) := by
                simp [specR]; omega
              rw [hpeel, hs1, hs2] at h
              simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons] using h
          | R0 =>
              refine ⟨0, 4 * (m' + 1), ?_, by omega, by omega⟩
              have h := halfUpdate_caseA specR [] [(.R11, m')] ((.R0, d) :: rest)
              simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] using h
          | R2 =>
              refine ⟨0, 4 * (m' + 1), ?_, by omega, by omega⟩
              have h := halfUpdate_caseA specR [] [(.R11, m')] ((.R2, d) :: rest)
              simpa [pushR11, pushR11_body, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] using h

private theorem hu_R2_pushR0_two (u : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr pR, HalfUpdate specR (u ++ (.R2, d) :: rest) (pushR0_two (decR2 d rest)) rd wr pR ∧
      rd ≤ guardedStackBitLen specR u + 3 ∧ wr ≤ 2 ∧ (pR = true → 1 ≤ d) := by
  cases d with
  | zero =>
      cases rest with
      | nil =>
          refine ⟨guardedStackBitLen specR u + 3, 0, false, ?_, le_refl _, by omega,
            fun h => (Bool.false_ne_true h).elim⟩
          have h := halfUpdate_caseA specR (u ++ [(.R2, 0)]) [] []
          simpa [decR2, pushR0_two, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2] using h
      | cons g rest2 =>
          rcases g with ⟨t2, e⟩
          cases t2 with
          | R0 =>
              refine ⟨guardedStackBitLen specR u + 3, 2, false, ?_, le_refl _, le_refl 2,
                fun h => (Bool.false_ne_true h).elim⟩
              have h := halfUpdate_caseB specR (u ++ [(.R2, 0)]) [] rest2 .R0 e (e + 2) (by decide)
              have hpeel : decide (e + 2 < e ∧ 2 ≤ e) = false := by
                simp only [decide_eq_false_iff_not]; omega
              have hs1 : (e - (e + 2)) * specR.stride .R0 * (specR.word .R0).length = 0 := by
                simp [specR]
              have hs2 : (e + 2 - e) * specR.stride .R0 * (specR.word .R0).length = 2 := by
                simp [specR]
              rw [hpeel, hs1, hs2] at h
              simpa [decR2, pushR0_two, List.append_assoc, sbl_append, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2] using h
          | R1 =>
              refine ⟨guardedStackBitLen specR u + 3, 2, false, ?_, le_refl _, le_refl 2,
                fun h => (Bool.false_ne_true h).elim⟩
              have h := halfUpdate_caseA specR (u ++ [(.R2, 0)]) [(.R0, 1)] ((.R1, e) :: rest2)
              simpa [decR2, pushR0_two, List.append_assoc, sbl_append,
                guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, fblR_R0] using h
          | R11 =>
              refine ⟨guardedStackBitLen specR u + 3, 2, false, ?_, le_refl _, le_refl 2,
                fun h => (Bool.false_ne_true h).elim⟩
              have h := halfUpdate_caseA specR (u ++ [(.R2, 0)]) [(.R0, 1)] ((.R11, e) :: rest2)
              simpa [decR2, pushR0_two, List.append_assoc, sbl_append,
                guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, fblR_R0] using h
          | R2 =>
              refine ⟨guardedStackBitLen specR u + 3, 2, false, ?_, le_refl _, le_refl 2,
                fun h => (Bool.false_ne_true h).elim⟩
              have h := halfUpdate_caseA specR (u ++ [(.R2, 0)]) [(.R0, 1)] ((.R2, e) :: rest2)
              simpa [decR2, pushR0_two, List.append_assoc, sbl_append,
                guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, fblR_R0] using h
  | succ d' =>
      refine ⟨guardedStackBitLen specR u + 3, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1),
        ?_, le_refl _, le_refl 2, fun _ => by omega⟩
      have h := halfUpdate_caseB specR u [(.R0, 1)] rest .R2 (d' + 1) d' (by decide)
      have hs1 : (d' + 1 - d') * specR.stride .R2 * (specR.word .R2).length = 3 := by
        simp [specR]
      have hs2 : (d' - (d' + 1)) * specR.stride .R2 * (specR.word .R2).length = 0 := by
        simp [specR]
      rw [hs1, hs2] at h
      simpa [decR2, pushR0_two, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0] using h
private theorem pushR0_one_pushR1_eq (R : List (TokR × ℕ)) :
    pushR0_one (pushR1 R) = (.R0, 0) :: pushR1 R := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, _⟩
      cases t with
      | R1 =>
          cases rest with
          | nil => rfl
          | cons g _ => rcases g with ⟨t2, _⟩; cases t2 <;> rfl
      | R0 | R11 | R2 => rfl

private theorem pushR0_one_pushR2_eq (R : List (TokR × ℕ)) :
    pushR0_one (pushR2 R) = (.R0, 0) :: pushR2 R := by
  cases R with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

private theorem pushR11_eq_pfx_cons_R1 (m : ℕ) (R : List (TokR × ℕ)) :
    pushR11 m ((.R1, 0) :: pushR2 R) =
      (match m with | 0 => [(.R1, 0)] | m' + 1 => [(.R1, 0), (.R11, m')]) ++ pushR2 R := by
  cases m with
  | zero => rfl
  | succ m' =>
      cases R with
      | nil => rfl
      | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl

-- ============================================================================
-- Section 5: Global Injectivity of `evalStackCfg`
-- ============================================================================

-- Lift `encR_inj` directly from public `PriorGuarded.evalListCounterCfg_inj`!
private def mapTokR : TokR → PriorGuarded.TokR
  | .R0 => .R0
  | .R1 => .R1
  | .R11 => .R11
  | .R2 => .R2

private theorem mapTokR_inj : Function.Injective mapTokR
  | .R0, .R0, _ => rfl
  | .R1, .R1, _ => rfl
  | .R11, .R11, _ => rfl
  | .R2, .R2, _ => rfl

private def mapListR : List (TokR × ℕ) → List (PriorGuarded.TokR × ℕ)
  | [] => []
  | (t, d) :: rest => (mapTokR t, d) :: mapListR rest

private theorem mapListR_inj : ∀ {R₁ R₂ : List (TokR × ℕ)},
    mapListR R₁ = mapListR R₂ → R₁ = R₂
  | [], [], _ => rfl
  | (t₁, d₁) :: r₁, (t₂, d₂) :: r₂, h => by
      simp only [mapListR, List.cons.injEq, Prod.mk.injEq] at h
      rw [mapTokR_inj h.1.1, h.1.2, mapListR_inj h.2]

private theorem mapListR_enc : ∀ R : List (TokR × ℕ),
    encCounterHalf PriorGuarded.specR (mapListR R) = encGuardedHalf specR R
  | [] => rfl
  | (t, d) :: rest => by
      have ih := mapListR_enc rest
      dsimp only [mapListR, encCounterHalf, encGuardedHalf_nil, encGuardedHalf_cons]
      rw [ih]
      cases t <;>
        simp only [mapTokR, evalCounterRecord, PriorGuarded.specR, specR,
          List.nil_append, List.append_nil, Nat.one_mul, Nat.zero_mul, Nat.zero_add]

private theorem mapListR_validRInner : ∀ {R : List (TokR × ℕ)},
    validR R = true → PriorGuarded.validRInner (mapListR R) = true
  | [], _ => rfl
  | [(t, d)], hv => by
      cases t with
      | R0 => simp [validR] at hv
      | R1 => simpa [validR, mapListR, mapTokR, PriorGuarded.validRInner] using hv
      | R11 => rfl
      | R2 => rfl
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      have ih := mapListR_validRInner (validR_tail hv)
      cases t₁ <;> cases t₂ <;> simp [validR, mapListR, mapTokR, PriorGuarded.validRInner] at hv ⊢
      all_goals try exact ih
      · exact ⟨hv.1, ih⟩
      · exact ⟨hv.1, ih⟩
      · exact ⟨hv.1, ih⟩

private def toPGStateR :
    List (TokR × ℕ) → GLCState PriorGuarded.ListCounterMode PriorGuarded.TokL PriorGuarded.TokR
  | (.R1, _) :: rest => ⟨.mSEP1, [], mapListR rest⟩
  | R => ⟨.mSEP0, [], mapListR R⟩

private theorem toPGStateR_valid {R : List (TokR × ℕ)} (hv : validR R = true) :
    PriorGuarded.sys.validState (toPGStateR R) = true := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          have hv' := mapListR_validRInner (validR_tail hv)
          change (PriorGuarded.validL [] && PriorGuarded.validR (mapListR rest)) = true
          cases rest with
          | nil => rfl
          | cons g rest2 =>
              rcases g with ⟨t2, _⟩
              cases t2 with
              | R1 => simp [validR] at hv
              | R0 | R11 | R2 => simpa [PriorGuarded.validL, PriorGuarded.validR, mapListR, mapTokR] using hv'
      | R0 | R11 | R2 =>
          have hv' := mapListR_validRInner hv
          simpa [toPGStateR, PriorGuarded.sys, PriorGuarded.validState,
            PriorGuarded.validL, PriorGuarded.validR, mapListR, mapTokR] using hv'

private theorem toPGStateR_eval (R : List (TokR × ℕ)) :
    PriorGuarded.evalListCounterCfg (toPGStateR R) =
      ((0 : Fin 2) >> default) {{0}}> ((0 : Fin 2) >> encGuardedHalf specR R) := by
  cases R with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [toPGStateR, PriorGuarded.evalListCounterCfg, PriorGuarded.modePfxL,
            PriorGuarded.modePfxR, encCounterHalf, ListBlank.append, mapListR_enc, encR_R1]
      | R0 | R11 | R2 =>
          simp only [toPGStateR, PriorGuarded.evalListCounterCfg, PriorGuarded.modePfxL,
            PriorGuarded.modePfxR, encCounterHalf, ListBlank.append, mapListR_enc]

private theorem encR_inj {R₁ R₂ : List (TokR × ℕ)}
    (hv₁ : validR R₁ = true) (hv₂ : validR R₂ = true)
    (heq : encGuardedHalf specR R₁ = encGuardedHalf specR R₂) : R₁ = R₂ := by
  have hcfg : PriorGuarded.evalListCounterCfg (toPGStateR R₁) =
      PriorGuarded.evalListCounterCfg (toPGStateR R₂) := by
    rw [toPGStateR_eval, toPGStateR_eval, heq]
  have hst := PriorGuarded.evalListCounterCfg_inj (toPGStateR R₁) (toPGStateR R₂)
    (toPGStateR_valid hv₁) (toPGStateR_valid hv₂) hcfg
  cases R₁ with
  | nil =>
      cases R₂ with
      | nil => rfl
      | cons g rest2 =>
          rcases g with ⟨t2, _⟩
          cases t2 with
          | R1 => simp [toPGStateR] at hst
          | R0 | R11 | R2 => simp [toPGStateR, mapListR] at hst
  | cons f rest1 =>
      rcases f with ⟨t1, d1⟩
      cases R₂ with
      | nil =>
          cases t1 with
          | R1 => simp [toPGStateR] at hst
          | R0 | R11 | R2 => simp [toPGStateR, mapListR] at hst
      | cons g rest2 =>
          rcases g with ⟨t2, d2⟩
          cases t1 with
          | R1 =>
              cases t2 with
              | R1 =>
                  have hd1 : d1 = 0 := validR_R1_zero hv₁
                  have hd2 : d2 = 0 := validR_R1_zero hv₂
                  simp only [toPGStateR, GLCState.mk.injEq, true_and] at hst
                  rw [hd1, hd2, mapListR_inj hst]
              | R0 | R11 | R2 => simp [toPGStateR] at hst
          | R0 | R11 | R2 =>
              cases t2 with
              | R1 => simp [toPGStateR] at hst
              | R0 | R11 | R2 =>
                  simp only [toPGStateR, GLCState.mk.injEq, true_and] at hst
                  exact mapListR_inj hst

-- Injectivity of `encGuardedHalf specL` on `validL`
private theorem encL_ne_default : ∀ {L : List (TokL × ℕ)},
    validL L = true → L ≠ [] → encGuardedHalf specL L ≠ (default : ListBlank (Fin 2))
  | [], _, hne => (hne rfl).elim
  | [(.L0, _)], hv, _ => by simp [validL] at hv
  | [(.L30, _)], hv, _ => by simp [validL] at hv
  | (.L1, d) :: rest, _, _ => by
      intro h
      rw [encL_L1, lb_pow_1_succ] at h
      have hh := congrArg ListBlank.head h
      simp only [ListBlank.head_cons, default_head_eq] at hh
      exact absurd hh (by decide)
  | (.L30, d) :: _ :: _, _, _ => by
      intro h
      rw [encL_L30, lb_pow_1110_succ] at h
      have hh := congrArg ListBlank.head h
      simp only [ListBlank.head_cons, default_head_eq] at hh
      exact absurd hh (by decide)
  | (.L0, d) :: f :: rest, hv, _ => by
      intro h
      rw [encL_L0] at h
      have hdrop : ∀ (n : ℕ) (t : ListBlank (Fin 2)),
          (([0] : List (Fin 2)) ^ n) +> t = default → t = default := by
        intro n
        induction n with
        | zero => intro _ ht; exact ht
        | succ n ih =>
            intro t ht
            rw [lb_pow_0_succ] at ht
            have ht' : (([0] : List (Fin 2)) ^ n) +> t = default := by
              have htl := congrArg ListBlank.tail ht
              simpa [ListBlank.tail_cons, default_tail_eq] using htl
            exact ih t ht'
      exact encL_ne_default (validL_tail hv) (List.cons_ne_nil _ _) (hdrop (d + 1) _ h)

private theorem encL_head_ne_0 {L : List (TokL × ℕ)} (hnoL0 : ∀ d r, L ≠ (.L0, d) :: r)
    (hne : L ≠ []) : (encGuardedHalf specL L).head = 1 := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 => exact (hnoL0 d rest rfl).elim
      | L1 => rw [encL_L1, lb_pow_1_succ, ListBlank.head_cons]
      | L30 => rw [encL_L30, lb_pow_1110_succ, ListBlank.head_cons]

private theorem pow0_eq_pow0 :
    ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
      t₁.head = 1 → t₂.head = 1 →
      (([0] : List (Fin 2)) ^ a) +> t₁ = (([0] : List (Fin 2)) ^ b) +> t₂ →
      a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, b + 1, _, _, h1, _, heq => by
      rw [list_pow_zero, lb_pow_0_succ] at heq
      have hh := congrArg ListBlank.head heq
      simp only [ListBlank.append, ListBlank.head_cons] at hh
      rw [h1] at hh; exact absurd hh (by decide)
  | a + 1, 0, _, _, _, h2, heq => by
      rw [list_pow_zero, lb_pow_0_succ] at heq
      have hh := congrArg ListBlank.head heq
      simp only [ListBlank.append, ListBlank.head_cons] at hh
      rw [h2] at hh; exact absurd hh (by decide)
  | a + 1, b + 1, _, _, h1, h2, heq => by
      rw [lb_pow_0_succ, lb_pow_0_succ] at heq
      have ⟨hab, htt⟩ := pow0_eq_pow0 a b h1 h2 (cons_inj_lb heq).2
      exact ⟨congrArg Nat.succ hab, htt⟩

private theorem pow1_eq_pow1 :
    ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
      t₁.head = 0 → t₂.head = 0 →
      (([1] : List (Fin 2)) ^ a) +> t₁ = (([1] : List (Fin 2)) ^ b) +> t₂ →
      a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, b + 1, _, _, h1, _, heq => by
      rw [list_pow_zero, lb_pow_1_succ] at heq
      have hh := congrArg ListBlank.head heq
      simp only [ListBlank.append, ListBlank.head_cons] at hh
      rw [h1] at hh; exact absurd hh (by decide)
  | a + 1, 0, _, _, _, h2, heq => by
      rw [list_pow_zero, lb_pow_1_succ] at heq
      have hh := congrArg ListBlank.head heq
      simp only [ListBlank.append, ListBlank.head_cons] at hh
      rw [h2] at hh; exact absurd hh (by decide)
  | a + 1, b + 1, _, _, h1, h2, heq => by
      rw [lb_pow_1_succ, lb_pow_1_succ] at heq
      have ⟨hab, htt⟩ := pow1_eq_pow1 a b h1 h2 (cons_inj_lb heq).2
      exact ⟨congrArg Nat.succ hab, htt⟩

private theorem encL_head_0_after_L1 {L : List (TokL × ℕ)} {d : ℕ}
    (hv : validL ((.L1, d) :: L) = true) : (encGuardedHalf specL L).head = 0 := by
  cases L with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, _⟩
      cases t with
      | L0 => rw [encL_L0, lb_pow_0_succ, ListBlank.head_cons]
      | L1 => simp [validL] at hv
      | L30 => simp [validL] at hv

private theorem encL_not_1110_of_nondefault {L : List (TokL × ℕ)} {u : ListBlank (Fin 2)}
    (hv : validL L = true) (hnoL30 : ∀ d r, L ≠ (.L30, d) :: r)
    (hune : u ≠ (default : ListBlank (Fin 2))) :
    encGuardedHalf specL L ≠ (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> u := by
  intro heq
  cases L with
  | nil =>
      have hh := congrArg ListBlank.head heq
      simp only [encL_nil, default_head_eq, ListBlank.head_cons] at hh
      exact absurd hh (by decide)
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L30 => exact hnoL30 d rest rfl
      | L0 =>
          rw [encL_L0, lb_pow_0_succ] at heq
          exact absurd (cons_inj_lb heq).1 (by decide)
      | L1 =>
          have hh0 := encL_head_0_after_L1 hv
          match d with
          | 0 =>
              rw [encL_L1, lb_pow_1_succ] at heq
              have htl : encGuardedHalf specL rest =
                  (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> u := (cons_inj_lb heq).2
              have hhd := congrArg ListBlank.head htl
              rw [hh0, ListBlank.head_cons] at hhd; exact absurd hhd (by decide)
          | 1 =>
              rw [encL_L1, lb_pow_1_succ, lb_pow_1_succ] at heq
              have htl : encGuardedHalf specL rest =
                  (1 : Fin 2) >> (0 : Fin 2) >> u := (cons_inj_lb (cons_inj_lb heq).2).2
              have hhd := congrArg ListBlank.head htl
              rw [hh0, ListBlank.head_cons] at hhd; exact absurd hhd (by decide)
          | 2 =>
              have hnil := validL_L1_2_nil hv
              subst hnil
              rw [encL_L1] at heq
              have htail : (default : ListBlank (Fin 2)) = (0 : Fin 2) >> u :=
                (cons_inj_lb (cons_inj_lb (cons_inj_lb heq).2).2).2
              have htl := congrArg ListBlank.tail htail
              simp only [default_tail_eq, ListBlank.tail_cons] at htl
              exact hune htl.symm
          | k + 3 =>
              rw [encL_L1, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ] at heq
              have htail := (cons_inj_lb (cons_inj_lb (cons_inj_lb heq).2).2).2
              exact absurd (cons_inj_lb htail).1 (by decide)

private theorem pow1110_ne_default (n : ℕ) (t : ListBlank (Fin 2)) (ht : t ≠ default) :
    (([1, 1, 1, 0] : List (Fin 2)) ^ n) +> t ≠ (default : ListBlank (Fin 2)) := by
  cases n with
  | zero => exact ht
  | succ n' =>
      rw [lb_pow_1110_succ]
      intro h
      have hh := congrArg ListBlank.head h
      simp only [ListBlank.head_cons, default_head_eq] at hh
      exact absurd hh (by decide)

private theorem pow1110_eq_pow1110 :
    ∀ (a b : ℕ) {L₁ L₂ : List (TokL × ℕ)},
      validL L₁ = true → validL L₂ = true →
      L₁ ≠ [] → L₂ ≠ [] →
      (∀ d r, L₁ ≠ (.L30, d) :: r) → (∀ d r, L₂ ≠ (.L30, d) :: r) →
      (([1, 1, 1, 0] : List (Fin 2)) ^ a) +> encGuardedHalf specL L₁ =
        (([1, 1, 1, 0] : List (Fin 2)) ^ b) +> encGuardedHalf specL L₂ →
      a = b ∧ encGuardedHalf specL L₁ = encGuardedHalf specL L₂
  | 0, 0, _, _, _, _, _, _, _, _, heq => ⟨rfl, heq⟩
  | 0, b + 1, L₁, L₂, hv₁, hv₂, _, hne₂, hno₁, _, heq => by
      rw [list_pow_zero, lb_pow_1110_succ] at heq
      have hne := pow1110_ne_default b (encGuardedHalf specL L₂) (encL_ne_default hv₂ hne₂)
      exact (encL_not_1110_of_nondefault hv₁ hno₁ hne heq).elim
  | a + 1, 0, L₁, L₂, hv₁, hv₂, hne₁, _, _, hno₂, heq => by
      rw [list_pow_zero, lb_pow_1110_succ] at heq
      have hne := pow1110_ne_default a (encGuardedHalf specL L₁) (encL_ne_default hv₁ hne₁)
      exact (encL_not_1110_of_nondefault hv₂ hno₂ hne heq.symm).elim
  | a + 1, b + 1, L₁, L₂, hv₁, hv₂, hne₁, hne₂, hno₁, hno₂, heq => by
      rw [lb_pow_1110_succ, lb_pow_1110_succ] at heq
      have h' := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb heq).2).2).2).2
      have ⟨hab, htt⟩ := pow1110_eq_pow1110 a b hv₁ hv₂ hne₁ hne₂ hno₁ hno₂ h'
      exact ⟨congrArg Nat.succ hab, htt⟩

private theorem encL_inj : ∀ {L₁ L₂ : List (TokL × ℕ)},
    validL L₁ = true → validL L₂ = true →
    encGuardedHalf specL L₁ = encGuardedHalf specL L₂ → L₁ = L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
      intro L₂ _ hv₂ h
      cases L₂ with
      | nil => rfl
      | cons g rest2 =>
          exact (encL_ne_default hv₂ (List.cons_ne_nil g rest2) h.symm).elim
  | cons f₁ rest₁ ih =>
      intro L₂ hv₁ hv₂ h
      cases L₂ with
      | nil =>
          exact (encL_ne_default hv₁ (List.cons_ne_nil f₁ rest₁) h).elim
      | cons f₂ rest₂ =>
          rcases f₁ with ⟨t₁, d₁⟩
          rcases f₂ with ⟨t₂, d₂⟩
          cases t₁ with
          | L0 =>
              have hne1 : rest₁ ≠ [] := by
                intro he; subst he; simp [validL] at hv₁
              have hno1 : ∀ d r, rest₁ ≠ (.L0, d) :: r := by
                intro d r he; subst he; simp [validL] at hv₁
              cases t₂ with
              | L0 =>
                  have hne2 : rest₂ ≠ [] := by
                    intro he; subst he; simp [validL] at hv₂
                  have hno2 : ∀ d r, rest₂ ≠ (.L0, d) :: r := by
                    intro d r he; subst he; simp [validL] at hv₂
                  rw [encL_L0, encL_L0] at h
                  have ⟨hd, ht⟩ := pow0_eq_pow0 (d₁ + 1) (d₂ + 1)
                    (encL_head_ne_0 hno1 hne1) (encL_head_ne_0 hno2 hne2) h
                  have hd' : d₁ = d₂ := by omega
                  rw [hd', ih (validL_tail hv₁) (validL_tail hv₂) ht]
              | L1 =>
                  rw [encL_L0, encL_L1, lb_pow_0_succ, lb_pow_1_succ] at h
                  exact absurd (cons_inj_lb h).1 (by decide)
              | L30 =>
                  rw [encL_L0, encL_L30, lb_pow_0_succ, lb_pow_1110_succ] at h
                  exact absurd (cons_inj_lb h).1 (by decide)
          | L1 =>
              cases t₂ with
              | L0 =>
                  rw [encL_L1, encL_L0, lb_pow_1_succ, lb_pow_0_succ] at h
                  exact absurd (cons_inj_lb h).1 (by decide)
              | L1 =>
                  rw [encL_L1, encL_L1] at h
                  have ⟨hd, ht⟩ := pow1_eq_pow1 (d₁ + 1) (d₂ + 1)
                    (encL_head_0_after_L1 hv₁) (encL_head_0_after_L1 hv₂) h
                  have hd' : d₁ = d₂ := by omega
                  rw [hd', ih (validL_tail hv₁) (validL_tail hv₂) ht]
              | L30 =>
                  have hne2 : rest₂ ≠ [] := by
                    intro he; subst he; simp [validL] at hv₂
                  rw [encL_L30, lb_pow_1110_succ] at h
                  have hne := pow1110_ne_default d₂ (encGuardedHalf specL rest₂)
                    (encL_ne_default (validL_tail hv₂) hne2)
                  exact (encL_not_1110_of_nondefault hv₁ (by simp) hne h).elim
          | L30 =>
              have hne1 : rest₁ ≠ [] := by
                intro he; subst he; simp [validL] at hv₁
              cases t₂ with
              | L0 =>
                  rw [encL_L30, encL_L0, lb_pow_1110_succ, lb_pow_0_succ] at h
                  exact absurd (cons_inj_lb h).1 (by decide)
              | L1 =>
                  rw [encL_L30, lb_pow_1110_succ] at h
                  have hne := pow1110_ne_default d₁ (encGuardedHalf specL rest₁)
                    (encL_ne_default (validL_tail hv₁) hne1)
                  exact (encL_not_1110_of_nondefault hv₂ (by simp) hne h.symm).elim
              | L30 =>
                  have hne2 : rest₂ ≠ [] := by
                    intro he; subst he; simp [validL] at hv₂
                  have hno1 : ∀ d r, rest₁ ≠ (.L30, d) :: r := by
                    intro d r he; subst he; simp [validL] at hv₁
                  have hno2 : ∀ d r, rest₂ ≠ (.L30, d) :: r := by
                    intro d r he; subst he; simp [validL] at hv₂
                  rw [encL_L30, encL_L30] at h
                  have ⟨hd, ht⟩ := pow1110_eq_pow1110 (d₁ + 1) (d₂ + 1)
                    (validL_tail hv₁) (validL_tail hv₂) hne1 hne2 hno1 hno2 h
                  have hd' : d₁ = d₂ := by omega
                  rw [hd', ih (validL_tail hv₁) (validL_tail hv₂) ht]

theorem evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro s₁ s₂ hv₁ hv₂ heq
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  have ⟨hL₁, hR₁⟩ := (evalValid_iff ⟨m₁, L₁, R₁⟩).mp hv₁
  have ⟨hL₂, hR₂⟩ := (evalValid_iff ⟨m₂, L₂, R₂⟩).mp hv₂
  dsimp only at hL₁ hR₁ hL₂ hR₂
  cases m₁ <;> cases m₂ <;>
    simp only [evalStackCfg, modePfxL, modePfxR, ListBlank.append,
      ListBlank.head_cons, ListBlank.tail_cons, Cfg.mk.injEq, Option.some.injEq,
      Tape.mk.injEq] at heq
  all_goals try (rcases heq with ⟨hq, _⟩; exact absurd hq (by decide))
  · rcases heq with ⟨_, _, hL, hR⟩
    rw [encL_inj hL₁ hL₂ (cons_inj_lb hL).2, encR_inj hR₁ hR₂ hR]
  · rcases heq with ⟨_, hh, hL, htl⟩
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
      apply ListBlank.ext; intro i
      cases i with
      | zero => rw [ListBlank.nth_zero, ListBlank.nth_zero]; exact hh
      | succ i' => rw [ListBlank.nth_succ, ListBlank.nth_succ, htl]
    rw [encL_inj hL₁ hL₂ (cons_inj_lb hL).2, encR_inj hR₁ hR₂ hR]
  · rcases heq with ⟨_, _, hL, hR⟩
    rw [encL_inj hL₁ hL₂ hL, encR_inj hR₁ hR₂ (cons_inj_lb hR).2]
  · rcases heq with ⟨_, _, hL, hR⟩
    rw [encL_inj hL₁ hL₂ hL, encR_inj hR₁ hR₂ (cons_inj_lb (cons_inj_lb hR).2).2]

-- ============================================================================
-- Section 6: Nowhere-Density (`NoFactor [1, 1, 1]`), Frame Hygiene, and
-- `GuardedCoalescedWord` (`L30` & `R11`)
-- ============================================================================

private theorem no111_cons0 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((0 : Fin 2) >> t).nth pos = 1 ∧ ((0 : Fin 2) >> t).nth (pos + 1) = 1 ∧
      ((0 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => simp [ListBlank.nth_zero, ListBlank.head_cons] at h0
  | p + 1 =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 1 + 1 = (p + 1) + 1 by rfl, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 1 + 2 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no111_pow0 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([0] : List (Fin 2)) ^ n) +> t).nth pos = 1 ∧
      ((([0] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 1 ∧
      ((([0] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ _ ih => exact no111_cons0 ih

private theorem no111_cons10 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((1 : Fin 2) >> (0 : Fin 2) >> t).nth pos = 1 ∧
      ((1 : Fin 2) >> (0 : Fin 2) >> t).nth (pos + 1) = 1 ∧
      ((1 : Fin 2) >> (0 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h1
  | 1 => simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h0
  | p + 2 =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 2 + 1 = (p + 1) + 2 by omega,
        ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 2 + 2 = (p + 2) + 2 by omega,
        ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no111_cons110 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t).nth pos = 1 ∧
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t).nth (pos + 1) = 1 ∧
      ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 =>
      simp [show (0 : ℕ) + 2 = 2 by rfl, ListBlank.nth_succ, ListBlank.nth_zero,
        ListBlank.tail_cons, ListBlank.head_cons] at h2
  | 1 =>
      simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h1
  | 2 =>
      simp [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.tail_cons, ListBlank.head_cons] at h0
  | p + 3 =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons,
        ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 3 + 1 = (p + 1) + 3 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
        ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 3 + 2 = (p + 2) + 3 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
        ListBlank.nth_succ, ListBlank.tail_cons, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no111_pow1010 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([1, 0, 1, 0] : List (Fin 2)) ^ n) +> t).nth pos = 1 ∧
      ((([1, 0, 1, 0] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 1 ∧
      ((([1, 0, 1, 0] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ _ ih => exact no111_cons10 (no111_cons10 ih)

private theorem no111_pow110 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 1 ∧ t.nth (pos + 1) = 1 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([1, 1, 0] : List (Fin 2)) ^ n) +> t).nth pos = 1 ∧
      ((([1, 1, 0] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 1 ∧
      ((([1, 1, 0] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ _ ih => exact no111_cons110 ih

private theorem no111_encR : ∀ (R : List (TokR × ℕ)) (pos : ℕ),
    ¬((encGuardedHalf specR R).nth pos = 1 ∧
      (encGuardedHalf specR R).nth (pos + 1) = 1 ∧
      (encGuardedHalf specR R).nth (pos + 2) = 1)
  | [], pos => by
      intro ⟨h0, _, _⟩
      have hdef : ∀ p : ℕ, (default : ListBlank (Fin 2)).nth p = 0 := by
        intro p
        induction p with
        | zero => rfl
        | succ _ ih => rw [ListBlank.nth_succ, default_tail_eq]; exact ih
      have hdef_p := hdef pos
      rw [encR_nil, hdef_p] at h0; exact absurd h0 (by decide)
  | (.R0, d) :: Rs, pos => by
      rw [encR_R0]; exact no111_pow0 (d + 1) (no111_encR Rs) pos
  | (.R1, _) :: Rs, pos => by
      rw [encR_R1]; exact no111_cons10 (no111_encR Rs) pos
  | (.R11, d) :: Rs, pos => by
      rw [encR_R11]; exact no111_pow1010 (d + 1) (no111_encR Rs) pos
  | (.R2, d) :: Rs, pos => by
      rw [encR_R2]; exact no111_pow110 (d + 1) (no111_encR Rs) pos

theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s : GuardedStackState StackMode TokL TokR =>
      evalOneSidedValid guardSpec s = true) (fun s => encGuardedHalf specR s.R) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(1 : Fin 2), 1, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no111_encR s.R pos ⟨h0, h1, h2⟩

-- Index-wise `NoAdjNonPrimRawNonComm` helpers (`w.drop p ++ w.take p = w`)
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

private theorem getElem_pow0 (a i : ℕ) (hi : i < (([0] : List (Fin 2)) ^ a).length) :
    (([0] : List (Fin 2)) ^ a)[i]'hi = (0 : Fin 2) := by
  induction a generalizing i with
  | zero => simp [list_pow_zero] at hi
  | succ a ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by simp only [len_list_pow, List.length_cons, List.length_nil] at hi ⊢; omega)

private theorem getElem_pow1 (a i : ℕ) (hi : i < (([1] : List (Fin 2)) ^ a).length) :
    (([1] : List (Fin 2)) ^ a)[i]'hi = (1 : Fin 2) := by
  induction a generalizing i with
  | zero => simp [list_pow_zero] at hi
  | succ a ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by simp only [len_list_pow, List.length_cons, List.length_nil] at hi ⊢; omega)

private theorem getElem_pow1110 (a i : ℕ) (hi : i < (([1, 1, 1, 0] : List (Fin 2)) ^ a).length) :
    (([1, 1, 1, 0] : List (Fin 2)) ^ a)[i]'hi = if i % 4 = 3 then (0 : Fin 2) else 1 := by
  induction a generalizing i with
  | zero => simp [list_pow_zero] at hi
  | succ a ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | i' + 4 =>
          have hi' : i' < (([1, 1, 1, 0] : List (Fin 2)) ^ a).length := by
            simp only [len_list_pow, List.length_cons, List.length_nil] at hi ⊢; omega
          change (([1, 1, 1, 0] : List (Fin 2)) ^ a)[i']'hi' = _
          rw [ih i' hi']; rw [show (i' + 4) % 4 = i' % 4 by omega]

private theorem getElem_pow1010 (a i : ℕ) (hi : i < (([1, 0, 1, 0] : List (Fin 2)) ^ a).length) :
    (([1, 0, 1, 0] : List (Fin 2)) ^ a)[i]'hi = if i % 2 = 0 then (1 : Fin 2) else 0 := by
  induction a generalizing i with
  | zero => simp [list_pow_zero] at hi
  | succ a ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | i' + 4 =>
          have hi' : i' < (([1, 0, 1, 0] : List (Fin 2)) ^ a).length := by
            simp only [len_list_pow, List.length_cons, List.length_nil] at hi ⊢; omega
          change (([1, 0, 1, 0] : List (Fin 2)) ^ a)[i']'hi' = _
          rw [ih i' hi']
          rw [show (i' + 4) % 2 = i' % 2 by omega]

private theorem getElem_pow110 (a i : ℕ) (hi : i < (([1, 1, 0] : List (Fin 2)) ^ a).length) :
    (([1, 1, 0] : List (Fin 2)) ^ a)[i]'hi = if i % 3 = 2 then (0 : Fin 2) else 1 := by
  induction a generalizing i with
  | zero => simp [list_pow_zero] at hi
  | succ a ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | i' + 3 =>
          have hi' : i' < (([1, 1, 0] : List (Fin 2)) ^ a).length := by
            simp only [len_list_pow, List.length_cons, List.length_nil] at hi ⊢; omega
          change (([1, 1, 0] : List (Fin 2)) ^ a)[i']'hi' = _
          rw [ih i' hi']; rw [show (i' + 3) % 3 = i' % 3 by omega]

private theorem len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by
  simpa using len_list_pow [0] a
private theorem len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by
  simpa using len_list_pow [1] a
private theorem len_pow1110 (a : ℕ) : (([1, 1, 1, 0] : List (Fin 2)) ^ a).length = 4 * a := by
  rw [len_list_pow]; simp; omega
private theorem len_pow1010 (a : ℕ) : (([1, 0, 1, 0] : List (Fin 2)) ^ a).length = 4 * a := by
  rw [len_list_pow]; simp; omega
private theorem len_pow110 (a : ℕ) : (([1, 1, 0] : List (Fin 2)) ^ a).length = 3 * a := by
  rw [len_list_pow]; simp; omega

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

private theorem not_pp_0_1110 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ ([1, 1, 1, 0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([1, 1, 1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 4 * b := by simp [w, len_pow0, len_pow1110]
  rw [hlen] at h2p
  have hw0 : w[0]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
  have hwlast : w[w.length - 1]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0]; omega), getElem_pow1110]
    rw [List.length_append, len_pow0, len_pow1110, if_pos (by omega : (a + 4 * b - 1 - a) % 4 = 3)]
  have hp0 : w[p]'(by rw [hlen]; omega) = 0 := by
    have h := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    simpa [Nat.add_zero, hw0] using h
  have hpm : w[p - 1]'(by rw [hlen]; omega) = 0 := by
    have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hidx : w.length - p + (p - 1) = w.length - 1 := by rw [hlen]; omega
    simpa [hidx, hwlast] using h
  by_cases hlt : p < a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hadd : p + (a - p) = a := by omega
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 1 := by
      simp only [hadd, w]
      rw [List.getElem_append_right (by rw [len_pow0]), getElem_pow1110]
      simp [len_pow0]
    have hR : w[a - p]'(by rw [hlen]; omega) = 0 := by
      simp only [w]
      rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
    rw [hL, hR] at h; exact absurd h (by decide)
  · by_cases heq : p = a
    · subst heq
      simp only [w] at hp0
      rw [List.getElem_append_right (by rw [len_pow0]), getElem_pow1110] at hp0
      simp [len_pow0] at hp0
    · simp only [w] at hp0 hpm
      rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow1110] at hp0
      rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow1110] at hpm
      simp only [len_pow0] at hp0 hpm
      split at hp0 <;> [skip; exact absurd hp0 (by decide)]
      split at hpm <;> [omega; exact absurd hpm (by decide)]

private theorem not_pp_1110_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 1, 1, 0] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1, 1, 1, 0] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, len_pow1110, len_pow0]
  rw [hlen] at h2p
  have hw0 : w[0]'(by rw [hlen]; omega) = 1 := by
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow1110]; omega), getElem_pow1110]; rfl
  have hwlast : w[w.length - 1]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow1110]; omega), getElem_pow0]
  by_cases hp1 : p = 1
  · subst hp1
    have h := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    rw [hw0] at h
    rw [show w[w.length - 1 + 0]'(by rw [hlen]; omega) = w[w.length - 1]'(by rw [hlen]; omega) from rfl,
      hwlast] at h
    exact absurd h (by decide)
  · have hwl2 : w[w.length - 2]'(by rw [hlen]; omega) = 0 := by
      simp only [w]
      by_cases hb1 : b = 1
      · rw [List.getElem_append_left (by rw [hlen, len_pow1110]; omega), getElem_pow1110]
        rw [List.length_append, len_pow1110, len_pow0, if_pos (by omega : (4 * a + b - 2) % 4 = 3)]
      · rw [List.getElem_append_right (by rw [hlen, len_pow1110]; omega), getElem_pow0]
    have h1 := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have h2 := rot_wrap (by rw [hlen]; omega) hrot (i := p - 2) (by omega)
    have hp1_eq : w[p - 1]'(by rw [hlen]; omega) = 0 := by
      have hi : w.length - p + (p - 1) = w.length - 1 := by rw [hlen]; omega
      simpa [hi, hwlast] using h1
    have hp2_eq : w[p - 2]'(by rw [hlen]; omega) = 0 := by
      have hi : w.length - p + (p - 2) = w.length - 2 := by rw [hlen]; omega
      simpa [hi, hwl2] using h2
    by_cases hlt : p - 1 < 4 * a
    · simp only [w] at hp1_eq hp2_eq
      rw [List.getElem_append_left (by rw [len_pow1110]; omega), getElem_pow1110] at hp1_eq
      rw [List.getElem_append_left (by rw [len_pow1110]; omega), getElem_pow1110] at hp2_eq
      split at hp1_eq <;> [skip; exact absurd hp1_eq (by decide)]
      split at hp2_eq <;> [omega; exact absurd hp2_eq (by decide)]
    · have h0 := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
      rw [hw0] at h0
      have hhi : 4 * a ≤ w.length - p + 0 := by rw [hlen]; omega
      simp only [w] at h0
      rw [List.getElem_append_right (by rw [len_pow1110]; exact hhi), getElem_pow0] at h0
      exact absurd h0 (by decide)

private theorem not_pp_1110_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 1, 1, 0] : List (Fin 2)) ^ a) ++ ([1] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1, 1, 1, 0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, len_pow1110, len_pow1]
  rw [hlen] at h2p
  have hw_lt : ∀ j (hj : j < 4 * a),
      w[j]'(by rw [hlen]; omega) = if j % 4 = 3 then (0 : Fin 2) else 1 := by
    intro j hj
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow1110]; exact hj), getElem_pow1110]
  have hw_ge : ∀ j (hj1 : 4 * a ≤ j) (hj2 : j < w.length), w[j]'hj2 = (1 : Fin 2) := by
    intro j hj1 hj2
    simp only [w]; rw [List.getElem_append_right (by rw [len_pow1110]; exact hj1), getElem_pow1]
  by_cases hp4 : p ≤ 3
  · have h := rot_ge hrot (i := 3 - p) (by rw [hlen]; omega)
    have hadd : p + (3 - p) = 3 := by omega
    have hL : w[p + (3 - p)]'(by rw [hlen]; omega) = 0 := by
      simp only [hadd]; rw [hw_lt 3 (by omega)]; rfl
    have hR : w[3 - p]'(by rw [hlen]; omega) = 1 := by
      rw [hw_lt (3 - p) (by omega)]; split <;> [omega; rfl]
    rw [hL, hR] at h; exact absurd h (by decide)
  · by_cases hnp : 4 * a ≤ w.length - p
    · have h := rot_wrap (by rw [hlen]; omega) hrot (i := 3) (by omega)
      rw [hw_lt 3 (by omega), hw_ge (w.length - p + 3) (by omega) (by rw [hlen]; omega)] at h
      exact absurd h (by decide)
    · have hp_lt : p < 4 * a := by rw [hlen] at hnp; omega
      have h0 : w[p - 1]'(by rw [hlen]; omega) = 1 := by
        have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
        have hlast : w[w.length - p + (p - 1)]'(by rw [hlen]; omega) = 1 :=
          hw_ge (w.length - p + (p - 1)) (by rw [hlen]; omega) (by rw [hlen]; omega)
        rw [h, hlast]
      have h1 : w[p]'(by rw [hlen]; omega) = 1 := by
        have h := rot_ge hrot (i := 0) (by rw [hlen]; omega)
        simpa [Nat.add_zero, hw_lt 0 (by omega)] using h
      have h2 : w[p + 1]'(by rw [hlen]; omega) = 1 := by
        have h := rot_ge hrot (i := 1) (by rw [hlen]; omega)
        rw [h, hw_lt 1 (by omega)]; rfl
      have h3 : w[p + 2]'(by rw [hlen]; omega) = 1 := by
        have h := rot_ge hrot (i := 2) (by rw [hlen]; omega)
        rw [h, hw_lt 2 (by omega)]; rfl
      have hmod : (p - 1) % 4 = 3 ∨ p % 4 = 3 ∨ (p + 1) % 4 = 3 ∨ (p + 2) % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · rw [hw_lt (p - 1) (by omega)] at h0; simp [hm] at h0
      · rw [hw_lt p (by omega)] at h1; simp [hm] at h1
      · have hlt : p + 1 < 4 * a := by omega
        rw [hw_lt (p + 1) hlt] at h2; simp [hm] at h2
      · have hlt : p + 2 < 4 * a := by omega
        rw [hw_lt (p + 2) hlt] at h3; simp [hm] at h3

private theorem not_pp_0_10 (a : ℕ) (ha : 1 ≤ a) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ [1, 0]) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ [(1 : Fin 2), 0]
  have hlen : w.length = a + 2 := by simp [w, len_pow0]
  rw [hlen] at h2p
  by_cases hpa : p ≤ a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hadd : p + (a - p) = a := by omega
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 1 := by
      simp only [hadd, w]; rw [List.getElem_append_right (by rw [len_pow0])]
      simp [len_pow0]
    have hR : w[a - p]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
    rw [hL, hR] at h; exact absurd h (by decide)
  · omega

private theorem not_pp_10_0 (b : ℕ) (hb : 1 ≤ b) :
    gsIsProperPower ([(1 : Fin 2), 0] ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := [(1 : Fin 2), 0] ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = b + 2 := by simp [w, len_pow0]
  rw [hlen] at h2p
  have h := rot_ge hrot (i := 0) (by rw [hlen]; omega)
  have h0 : w[0]'(by rw [hlen]; omega) = 1 := rfl
  have hp_eq : w[p]'(by rw [hlen]; omega) = 0 := by
    by_cases hp1 : p = 1
    · subst hp1; rfl
    · simp only [w]; rw [List.getElem_append_right (by simp; omega), getElem_pow0]
  simp [h0, hp_eq] at h

private theorem not_pp_0_1010 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ ([1, 0, 1, 0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 4 * b := by simp [w, len_pow0, len_pow1010]
  rw [hlen] at h2p
  have hw0 : w[0]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
  have hwlast : w[w.length - 1]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0]; omega), getElem_pow1010]
    rw [List.length_append, len_pow0, len_pow1010, if_neg (by omega : (a + 4 * b - 1 - a) % 2 ≠ 0)]
  have hp0 : w[p]'(by rw [hlen]; omega) = 0 := by
    simpa [Nat.add_zero, hw0] using rot_ge hrot (i := 0) (by rw [hlen]; omega)
  have hpm : w[p - 1]'(by rw [hlen]; omega) = 0 := by
    have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hidx : w.length - p + (p - 1) = w.length - 1 := by rw [hlen]; omega
    simpa [hidx, hwlast] using h
  by_cases hlt : p < a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hadd : p + (a - p) = a := by omega
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 1 := by
      simp only [hadd, w]; rw [List.getElem_append_right (by rw [len_pow0]), getElem_pow1010]
      simp [len_pow0]
    have hR : w[a - p]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
    rw [hL, hR] at h; exact absurd h (by decide)
  · by_cases heq : p = a
    · subst heq
      simp only [w] at hp0
      rw [List.getElem_append_right (by rw [len_pow0]), getElem_pow1010] at hp0
      simp [len_pow0] at hp0
    · simp only [w] at hp0 hpm
      rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow1010] at hp0
      rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow1010] at hpm
      simp only [len_pow0] at hp0 hpm
      split at hp0 <;> [exact absurd hp0 (by decide); skip]
      split at hpm <;> [exact absurd hpm (by decide); omega]

private theorem not_pp_1010_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 0, 1, 0] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1, 0, 1, 0] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + b := by simp [w, len_pow1010, len_pow0]
  rw [hlen] at h2p
  have hw0 : w[0]'(by rw [hlen]; omega) = 1 := by
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow1010]; omega), getElem_pow1010]; rfl
  have hwlast : w[w.length - 1]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow1010]; omega), getElem_pow0]
  by_cases hp1 : p = 1
  · subst hp1
    have h := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    rw [hw0] at h
    have hhi : w[w.length - 1 + 0]'(by rw [hlen]; omega) = 0 := hwlast
    rw [hhi] at h; exact absurd h (by decide)
  · have hwl2 : w[w.length - 2]'(by rw [hlen]; omega) = 0 := by
      simp only [w]
      by_cases hb1 : b = 1
      · rw [List.getElem_append_left (by rw [hlen, len_pow1010]; omega), getElem_pow1010]
        rw [List.length_append, len_pow1010, len_pow0, if_neg (by omega : (4 * a + b - 2) % 2 ≠ 0)]
      · rw [List.getElem_append_right (by rw [hlen, len_pow1010]; omega), getElem_pow0]
    have hp1_eq : w[p - 1]'(by rw [hlen]; omega) = 0 := by
      have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
      have hi : w.length - p + (p - 1) = w.length - 1 := by rw [hlen]; omega
      simpa [hi, hwlast] using h
    have hp2_eq : w[p - 2]'(by rw [hlen]; omega) = 0 := by
      have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 2) (by omega)
      have hi : w.length - p + (p - 2) = w.length - 2 := by rw [hlen]; omega
      simpa [hi, hwl2] using h
    by_cases hlt : p - 1 < 4 * a
    · simp only [w] at hp1_eq hp2_eq
      rw [List.getElem_append_left (by rw [len_pow1010]; omega), getElem_pow1010] at hp1_eq
      rw [List.getElem_append_left (by rw [len_pow1010]; omega), getElem_pow1010] at hp2_eq
      split at hp1_eq <;> [exact absurd hp1_eq (by decide); skip]
      split at hp2_eq <;> [exact absurd hp2_eq (by decide); omega]
    · have h0 := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
      rw [hw0] at h0
      simp only [w] at h0
      rw [List.getElem_append_right (by rw [hlen, len_pow1010]; omega), getElem_pow0] at h0
      exact absurd h0 (by decide)

private theorem not_pp_0_110 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ ([1, 1, 0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([1, 1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 3 * b := by simp [w, len_pow0, len_pow110]
  rw [hlen] at h2p
  have hw0 : w[0]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
  have hwlast : w[w.length - 1]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow0]; omega), getElem_pow110]
    rw [List.length_append, len_pow0, len_pow110, if_pos (by omega : (a + 3 * b - 1 - a) % 3 = 2)]
  have hp0 : w[p]'(by rw [hlen]; omega) = 0 := by
    simpa [Nat.add_zero, hw0] using rot_ge hrot (i := 0) (by rw [hlen]; omega)
  have hpm : w[p - 1]'(by rw [hlen]; omega) = 0 := by
    have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
    have hidx : w.length - p + (p - 1) = w.length - 1 := by rw [hlen]; omega
    simpa [hidx, hwlast] using h
  by_cases hlt : p < a
  · have h := rot_ge hrot (i := a - p) (by rw [hlen]; omega)
    have hadd : p + (a - p) = a := by omega
    have hL : w[p + (a - p)]'(by rw [hlen]; omega) = 1 := by
      simp only [hadd, w]; rw [List.getElem_append_right (by rw [len_pow0]), getElem_pow110]
      simp [len_pow0]
    have hR : w[a - p]'(by rw [hlen]; omega) = 0 := by
      simp only [w]; rw [List.getElem_append_left (by rw [len_pow0]; omega), getElem_pow0]
    rw [hL, hR] at h; exact absurd h (by decide)
  · by_cases heq : p = a
    · subst heq
      simp only [w] at hp0
      rw [List.getElem_append_right (by rw [len_pow0]), getElem_pow110] at hp0
      simp [len_pow0] at hp0
    · simp only [w] at hp0 hpm
      rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow110] at hp0
      rw [List.getElem_append_right (by rw [len_pow0]; omega), getElem_pow110] at hpm
      simp only [len_pow0] at hp0 hpm
      split at hp0 <;> [skip; exact absurd hp0 (by decide)]
      split at hpm <;> [omega; exact absurd hpm (by decide)]

private theorem not_pp_110_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 1, 0] : List (Fin 2)) ^ a) ++ ([0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1, 1, 0] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + b := by simp [w, len_pow110, len_pow0]
  rw [hlen] at h2p
  have hw0 : w[0]'(by rw [hlen]; omega) = 1 := by
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow110]; omega), getElem_pow110]; rfl
  have hwlast : w[w.length - 1]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow110]; omega), getElem_pow0]
  by_cases hp1 : p = 1
  · subst hp1
    have h := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
    rw [hw0] at h
    have hhi : w[w.length - 1 + 0]'(by rw [hlen]; omega) = 0 := hwlast
    rw [hhi] at h; exact absurd h (by decide)
  · have hwl2 : w[w.length - 2]'(by rw [hlen]; omega) = 0 := by
      simp only [w]
      by_cases hb1 : b = 1
      · rw [List.getElem_append_left (by rw [hlen, len_pow110]; omega), getElem_pow110]
        rw [List.length_append, len_pow110, len_pow0, if_pos (by omega : (3 * a + b - 2) % 3 = 2)]
      · rw [List.getElem_append_right (by rw [hlen, len_pow110]; omega), getElem_pow0]
    have hp1_eq : w[p - 1]'(by rw [hlen]; omega) = 0 := by
      have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
      have hi : w.length - p + (p - 1) = w.length - 1 := by rw [hlen]; omega
      simpa [hi, hwlast] using h
    have hp2_eq : w[p - 2]'(by rw [hlen]; omega) = 0 := by
      have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 2) (by omega)
      have hi : w.length - p + (p - 2) = w.length - 2 := by rw [hlen]; omega
      simpa [hi, hwl2] using h
    by_cases hlt : p - 1 < 3 * a
    · simp only [w] at hp1_eq hp2_eq
      rw [List.getElem_append_left (by rw [len_pow110]; omega), getElem_pow110] at hp1_eq
      rw [List.getElem_append_left (by rw [len_pow110]; omega), getElem_pow110] at hp2_eq
      split at hp1_eq <;> [skip; exact absurd hp1_eq (by decide)]
      split at hp2_eq <;> [omega; exact absurd hp2_eq (by decide)]
    · have h0 := rot_wrap (by rw [hlen]; omega) hrot (i := 0) (by omega)
      rw [hw0] at h0
      simp only [w] at h0
      rw [List.getElem_append_right (by rw [hlen, len_pow110]; omega), getElem_pow0] at h0
      exact absurd h0 (by decide)

private theorem not_pp_10_110 (b : ℕ) (hb : 1 ≤ b) :
    gsIsProperPower ([(1 : Fin 2), 0] ++ ([1, 1, 0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := [(1 : Fin 2), 0] ++ (([1, 1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 + 3 * b := by simp [w, len_pow110]; omega
  rw [hlen] at h2p
  have hw0 : w[0]'(by rw [hlen]; omega) = 1 := rfl
  have hw1 : w[1]'(by rw [hlen]; omega) = 0 := rfl
  have hwl : w[w.length - 1]'(by rw [hlen]; omega) = 0 := by
    simp only [w]; rw [List.getElem_append_right (by rw [hlen]; simp; omega), getElem_pow110]
    have h2 : ([(1 : Fin 2), 0] : List (Fin 2)).length = 2 := rfl
    rw [List.length_append, h2, len_pow110, if_pos (by omega : (2 + 3 * b - 1 - 2) % 3 = 2)]
  by_cases hp1 : p = 1
  · subst hp1
    have h := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    change w[1]'(by rw [hlen]; omega) = w[0]'(by rw [hlen]; omega) at h; rw [hw1, hw0] at h; exact absurd h (by decide)
  · have hA : w[p - 1]'(by rw [hlen]; omega) = 0 := by
      have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
      rw [h, getElem_idx_eq _ (by rw [hlen]; omega) (by rw [hlen]; omega : w.length - p + (p - 1) = w.length - 1)]
      exact hwl
    have hC : w[p + 1]'(by rw [hlen]; omega) = 0 := by
      have h := rot_ge hrot (i := 1) (by rw [hlen]; omega)
      rw [h]; exact hw1
    by_cases hp2 : p = 2
    · subst hp2
      simp only [w] at hC
      rw [List.getElem_append_right (by simp), getElem_pow110] at hC
      exact absurd hC (by decide)
    · simp only [w] at hA hC
      rw [List.getElem_append_right (by simp; omega), getElem_pow110] at hA
      rw [List.getElem_append_right (by simp; omega), getElem_pow110] at hC
      simp only [List.length_cons, List.length_nil] at hA hC
      split at hA <;> [skip; exact absurd hA (by decide)]
      split at hC <;> [omega; exact absurd hC (by decide)]

private theorem not_pp_110_10 (a : ℕ) (ha : 1 ≤ a) :
    gsIsProperPower ((([1, 1, 0] : List (Fin 2)) ^ a) ++ [(1 : Fin 2), 0]) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1, 1, 0] : List (Fin 2)) ^ a) ++ [(1 : Fin 2), 0]
  have hlen : w.length = 3 * a + 2 := by simp [w, len_pow110]
  rw [hlen] at h2p
  have hw_lt : ∀ j (hj : j < 3 * a),
      w[j]'(by rw [hlen]; omega) = if j % 3 = 2 then (0 : Fin 2) else 1 := by
    intro j hj
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow110]; exact hj), getElem_pow110]
  by_cases hp1 : p = 1
  · subst hp1
    have h := rot_ge hrot (i := 1) (by rw [hlen]; omega)
    rw [hw_lt 2 (by omega), hw_lt 1 (by omega)] at h; exact absurd h (by decide)
  · by_cases hp2 : p = 2
    · subst hp2
      have h := rot_ge hrot (i := 0) (by rw [hlen]; omega)
      change w[2]'(by rw [hlen]; omega) = w[0]'(by rw [hlen]; omega) at h
      rw [hw_lt 2 (by omega), hw_lt 0 (by omega)] at h
      exact absurd h (by decide)
    · have ha2 : 2 ≤ a := by omega
      have hwl1 : w[w.length - 1]'(by rw [hlen]; omega) = 0 := by
        simp only [w]; rw [List.getElem_append_right (by rw [hlen, len_pow110]; omega)]
        simp [len_pow110]
      have hwl3 : w[w.length - 3]'(by rw [hlen]; omega) = 0 := by
        rw [hw_lt (w.length - 3) (by rw [hlen]; omega)]
        have hm : (w.length - 3) % 3 = 2 := by rw [hlen]; omega
        simp [hm]
      have h1 : w[p - 1]'(by rw [hlen]; omega) = 0 := by
        have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
        have hi : w.length - p + (p - 1) = w.length - 1 := by rw [hlen]; omega
        simpa [hi, hwl1] using h
      have h3 : w[p - 3]'(by rw [hlen]; omega) = 0 := by
        have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 3) (by omega)
        have hi : w.length - p + (p - 3) = w.length - 3 := by rw [hlen]; omega
        simpa [hi, hwl3] using h
      rw [hw_lt (p - 1) (by omega)] at h1
      rw [hw_lt (p - 3) (by omega)] at h3
      split at h1 <;> [skip; exact absurd h1 (by decide)]
      split at h3 <;> [omega; exact absurd h3 (by decide)]

private theorem not_pp_1010_110 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 0, 1, 0] : List (Fin 2)) ^ a) ++ ([1, 1, 0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1, 0, 1, 0] : List (Fin 2)) ^ a) ++ (([1, 1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = 4 * a + 3 * b := by simp [w, len_pow1010, len_pow110]
  rw [hlen] at h2p
  have hw_lt : ∀ j (hj : j < 4 * a),
      w[j]'(by rw [hlen]; omega) = if j % 2 = 0 then (1 : Fin 2) else 0 := by
    intro j hj
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow1010]; exact hj), getElem_pow1010]
  have hw_ge : ∀ j (hj1 : 4 * a ≤ j) (hj2 : j < w.length),
      w[j]'hj2 = if (j - 4 * a) % 3 = 2 then (0 : Fin 2) else 1 := by
    intro j hj1 hj2
    simp only [w]
    rw [List.getElem_append_right (by rw [len_pow1010]; exact hj1), getElem_pow110]
    simp [len_pow1010]
  by_cases hp1 : p = 1
  · subst hp1
    have h := rot_ge hrot (i := 0) (by rw [hlen]; omega)
    change w[1]'(by rw [hlen]; omega) = w[0]'(by rw [hlen]; omega) at h
    rw [hw_lt 1 (by omega), hw_lt 0 (by omega)] at h
    exact absurd h (by decide)
  · by_cases hp2 : p = 2
    · subst hp2
      have h := rot_ge hrot (i := w.length - 3) (by rw [hlen]; omega)
      rw [hw_ge (w.length - 3) (by rw [hlen]; omega) (by rw [hlen]; omega),
        hw_ge (2 + (w.length - 3)) (by rw [hlen]; omega) (by rw [hlen]; omega)] at h
      have hm1 : (w.length - 3 - 4 * a) % 3 = 0 := by rw [hlen]; omega
      have hm2 : (2 + (w.length - 3) - 4 * a) % 3 = 2 := by rw [hlen]; omega
      simp [hm1, hm2] at h
    · have hA : w[p - 3]'(by rw [hlen]; omega) = 1 := by
        have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 3) (by omega)
        rw [h, getElem_idx_eq _ (by rw [hlen]; omega) (by rw [hlen]; omega : w.length - p + (p - 3) = w.length - 3),
          hw_ge (w.length - 3) (by rw [hlen]; omega) (by rw [hlen]; omega)]
        have hm : (w.length - 3 - 4 * a) % 3 = 0 := by rw [hlen]; omega
        simp [hm]
      have hB : w[p - 2]'(by rw [hlen]; omega) = 1 := by
        have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 2) (by omega)
        rw [h, getElem_idx_eq _ (by rw [hlen]; omega) (by rw [hlen]; omega : w.length - p + (p - 2) = w.length - 2),
          hw_ge (w.length - 2) (by rw [hlen]; omega) (by rw [hlen]; omega)]
        have hm : (w.length - 2 - 4 * a) % 3 = 1 := by rw [hlen]; omega
        simp [hm]
      have hC : w[p - 1]'(by rw [hlen]; omega) = 0 := by
        have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
        rw [h, getElem_idx_eq _ (by rw [hlen]; omega) (by rw [hlen]; omega : w.length - p + (p - 1) = w.length - 1),
          hw_ge (w.length - 1) (by rw [hlen]; omega) (by rw [hlen]; omega)]
        have hm : (w.length - 1 - 4 * a) % 3 = 2 := by rw [hlen]; omega
        simp [hm]
      have hE : w[p + 1]'(by rw [hlen]; omega) = 0 := by
        have h := rot_ge hrot (i := 1) (by rw [hlen]; omega)
        rw [h, hw_lt 1 (by omega)]; rfl
      by_cases hlt : p - 2 < 4 * a
      · rw [hw_lt (p - 3) (by omega)] at hA
        rw [hw_lt (p - 2) hlt] at hB
        split at hA <;> [skip; exact absurd hA (by decide)]
        split at hB <;> [omega; exact absurd hB (by decide)]
      · rw [hw_ge (p - 1) (by omega) (by rw [hlen]; omega)] at hC
        rw [hw_ge (p + 1) (by omega) (by rw [hlen]; omega)] at hE
        split at hC <;> [skip; exact absurd hC (by decide)]
        split at hE <;> [omega; exact absurd hE (by decide)]

private theorem not_pp_110_1010 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1, 1, 0] : List (Fin 2)) ^ a) ++ ([1, 0, 1, 0] ^ b)) = true → False := by
  apply not_proper_power_of_shift
  intro p hp h2p hrot
  set w := (([1, 1, 0] : List (Fin 2)) ^ a) ++ (([1, 0, 1, 0] : List (Fin 2)) ^ b)
  have hlen : w.length = 3 * a + 4 * b := by simp [w, len_pow110, len_pow1010]
  rw [hlen] at h2p
  have hw_lt : ∀ j (hj : j < 3 * a),
      w[j]'(by rw [hlen]; omega) = if j % 3 = 2 then (0 : Fin 2) else 1 := by
    intro j hj
    simp only [w]; rw [List.getElem_append_left (by rw [len_pow110]; exact hj), getElem_pow110]
  have hw_ge : ∀ j (hj1 : 3 * a ≤ j) (hj2 : j < w.length),
      w[j]'hj2 = if (j - 3 * a) % 2 = 0 then (1 : Fin 2) else 0 := by
    intro j hj1 hj2
    simp only [w]
    rw [List.getElem_append_right (by rw [len_pow110]; exact hj1), getElem_pow1010]
    simp [len_pow110]
  by_cases hp1 : p = 1
  · subst hp1
    have h := rot_ge hrot (i := 1) (by rw [hlen]; omega)
    rw [hw_lt 2 (by omega), hw_lt 1 (by omega)] at h; exact absurd h (by decide)
  · by_cases hp2 : p = 2
    · subst hp2
      have h := rot_ge hrot (i := 0) (by rw [hlen]; omega)
      change w[2]'(by rw [hlen]; omega) = w[0]'(by rw [hlen]; omega) at h
      rw [hw_lt 2 (by omega), hw_lt 0 (by omega)] at h
      exact absurd h (by decide)
    · have hA : w[p - 3]'(by rw [hlen]; omega) = 0 := by
        have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 3) (by omega)
        rw [h, getElem_idx_eq _ (by rw [hlen]; omega) (by rw [hlen]; omega : w.length - p + (p - 3) = w.length - 3),
          hw_ge (w.length - 3) (by rw [hlen]; omega) (by rw [hlen]; omega)]
        have hm : (w.length - 3 - 3 * a) % 2 = 1 := by rw [hlen]; omega
        simp [hm]
      have hC : w[p - 1]'(by rw [hlen]; omega) = 0 := by
        have h := rot_wrap (by rw [hlen]; omega) hrot (i := p - 1) (by omega)
        rw [h, getElem_idx_eq _ (by rw [hlen]; omega) (by rw [hlen]; omega : w.length - p + (p - 1) = w.length - 1),
          hw_ge (w.length - 1) (by rw [hlen]; omega) (by rw [hlen]; omega)]
        have hm : (w.length - 1 - 3 * a) % 2 = 1 := by rw [hlen]; omega
        simp [hm]
      have hD : w[p]'(by rw [hlen]; omega) = 1 := by
        simpa [Nat.add_zero, hw_lt 0 (by omega)] using rot_ge hrot (i := 0) (by rw [hlen]; omega)
      have hE : w[p + 1]'(by rw [hlen]; omega) = 1 := by
        have h := rot_ge hrot (i := 1) (by rw [hlen]; omega)
        rw [h, hw_lt 1 (by omega)]; rfl
      by_cases hge : 3 * a ≤ p
      · rw [hw_ge p hge (by rw [hlen]; omega)] at hD
        rw [hw_ge (p + 1) (by omega) (by rw [hlen]; omega)] at hE
        split at hD <;> [skip; exact absurd hD (by decide)]
        split at hE <;> [omega; exact absurd hE (by decide)]
      · rw [hw_lt (p - 3) (by omega)] at hA
        rw [hw_lt (p - 1) (by omega)] at hC
        split at hA <;> [skip; exact absurd hA (by decide)]
        split at hC <;> [omega; exact absurd hC (by decide)]

-- Canonical frame hygiene lemmas
private theorem merged_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → GuardedMergedFrames specL L
  | [], _ => trivial
  | [(_, _)], _ => fun h => by simp [specL] at h
  | (t₁, _) :: (t₂, d₂) :: rest, hv => by
      refine ⟨fun h => by simp [specL] at h, ?_, merged_L (validL_tail hv)⟩
      intro _ heq; subst heq
      cases t₁ <;> simp [validL] at hv

private theorem merged_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → GuardedMergedFrames specR R
  | [], _ => trivial
  | [(t, d)], hv => by
      cases t with
      | R1 => intro _; exact validR_R1_zero hv
      | R0 | R11 | R2 => intro h; simp [specR] at h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, ?_, merged_R (validR_tail hv)⟩
      · cases t₁ with
        | R1 => intro _; exact validR_R1_zero hv
        | R0 | R11 | R2 => intro h; simp [specR] at h
      · intro hst heq; subst heq
        cases t₁ with | R1 => simp [specR] at hst | R0 => simp [validR] at hv | R11 => simp [validR] at hv | R2 => simp [validR] at hv

private theorem noAdjStride0_L : ∀ (L : List (TokL × ℕ)), NoAdjStride0 specL L
  | [] => trivial
  | [_] => trivial
  | _ :: f₂ :: rest => ⟨fun h => by simp [specL] at h, noAdjStride0_L (f₂ :: rest)⟩

private theorem noAdjStride0_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → NoAdjStride0 specR R
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjStride0_R (validR_tail hv)⟩
      cases t₁ with
      | R1 =>
          intro _
          cases t₂ with
          | R1 => simp [validR] at hv
          | R0 | R11 | R2 => simp [specR]
      | R0 | R11 | R2 => intro h; simp [specR] at h

private theorem noTripleCommute_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → NoTripleCommute specL L
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
      refine ⟨?_, noTripleCommute_L (validL_tail hv)⟩
      intro ⟨hc12, _⟩
      cases t₁ <;> cases t₂ <;> simp [specL, validL] at hc12 hv

private theorem noTripleCommute_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → NoTripleCommute specR R
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
      refine ⟨?_, noTripleCommute_R (validR_tail hv)⟩
      intro ⟨hc12, hc23⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> first
        | (simp [specR] at hc12; done)
        | (simp [specR] at hc23; done)
        | simp [validR] at hv

private theorem noAdjNonPrim_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → NoAdjNonPrimRawNonComm specL L
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjNonPrim_L (validL_tail hv)⟩
      intro ⟨_, hpp⟩
      cases t₁ <;> cases t₂
      · simp [validL] at hv
      · simp only [specL, Nat.one_mul] at hpp; exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp only [specL, Nat.one_mul] at hpp; exact not_pp_0_1110 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp only [specL, Nat.one_mul] at hpp; exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp [validL] at hv
      · simp [validL] at hv
      · simp only [specL, Nat.one_mul] at hpp; exact not_pp_1110_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp only [specL, Nat.one_mul] at hpp; exact not_pp_1110_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp [validL] at hv

private theorem noAdjNonPrim_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → NoAdjNonPrimRawNonComm specR R
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjNonPrim_R (validR_tail hv)⟩
      intro ⟨hnc, hpp⟩
      cases t₁ <;> cases t₂
      · simp [validR] at hv
      · simp only [specR, Nat.zero_mul, Nat.zero_add, Nat.one_mul, list_pow_one] at hpp
        exact not_pp_0_10 (d₁ + 1) (by omega) hpp
      · simp only [specR, Nat.one_mul] at hpp
        exact not_pp_0_1010 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp only [specR, Nat.one_mul] at hpp
        exact not_pp_0_110 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp only [specR, Nat.zero_mul, Nat.zero_add, Nat.one_mul, list_pow_one] at hpp
        exact not_pp_10_0 (d₂ + 1) (by omega) hpp
      · simp [validR] at hv
      · exact hnc rfl
      · simp only [specR, Nat.zero_mul, Nat.zero_add, Nat.one_mul, list_pow_one] at hpp
        exact not_pp_10_110 (d₂ + 1) (by omega) hpp
      · simp only [specR, Nat.one_mul] at hpp
        exact not_pp_1010_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp [validR] at hv
      · simp [validR] at hv
      · simp only [specR, Nat.one_mul] at hpp
        exact not_pp_1010_110 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp only [specR, Nat.one_mul] at hpp
        exact not_pp_110_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp only [specR, Nat.zero_mul, Nat.zero_add, Nat.one_mul, list_pow_one] at hpp
        exact not_pp_110_10 (d₁ + 1) (by omega) hpp
      · simp only [specR, Nat.one_mul] at hpp
        exact not_pp_110_1010 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · simp [validR] at hv

private theorem no3Distinct_L : ∀ (L : List (TokL × ℕ)), No3DistinctNonPrimGe2 specL L
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide

private theorem no3Distinct_R : ∀ (R : List (TokR × ℕ)), No3DistinctNonPrimGe2 specR R
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide

private theorem anchored_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → GuardedAnchoredFrames specL L
  | [], _ => trivial
  | [(.L0, _)], hv => by simp [validL] at hv
  | [(.L30, _)], hv => by simp [validL] at hv
  | [(.L1, _)], _ => Or.inl ⟨1, by simp [specL], by decide⟩
  | _ :: f₂ :: rest, hv => anchored_L (L := f₂ :: rest) (validL_tail hv)

private theorem anchored_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → GuardedAnchoredFrames specR R
  | [], _ => trivial
  | [(.R0, _)], hv => by simp [validR] at hv
  | [(.R1, _)], _ => Or.inl ⟨1, by simp [specR], by decide⟩
  | [(.R11, _)], _ => Or.inl ⟨1, by simp [specR], by decide⟩
  | [(.R2, _)], _ => Or.inl ⟨1, by simp [specR], by decide⟩
  | _ :: f₂ :: rest, hv => anchored_R (R := f₂ :: rest) (validR_tail hv)

-- Bilateral `GuardedCoalescedWord` for `tL = .L30` and `tR = .R11`
private theorem takeNonTw_zero {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec t_w xs 0 = [] := by
  cases xs with
  | nil => rfl
  | cons f _ => rcases f with ⟨_, _⟩; rfl

private theorem takeNonTw_L0 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L30 ((.L0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L30 rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L0 * d + specL.offset .L0 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L30 ((.L0, d) :: rest) (f + 1) =
      if specL.word .L0 ≠ specL.word .L30 then
        ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)) ++
          takeNonTwPrefix specL .L30 rest
            (f + 1 - ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L0 ≠ specL.word .L30), he]
  rfl

private theorem takeNonTw_L1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L30 ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L30 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L30 ((.L1, d) :: rest) (f + 1) =
      if specL.word .L1 ≠ specL.word .L30 then
        ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
          takeNonTwPrefix specL .L30 rest
            (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L1 ≠ specL.word .L30), he]
  rfl

private theorem takeNonTw_R0 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R11 ((.R0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R11 rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R0 * d + specR.offset .R0 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R11 ((.R0, d) :: rest) (f + 1) =
      if specR.word .R0 ≠ specR.word .R11 then
        ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)) ++
          takeNonTwPrefix specR .R11 rest
            (f + 1 - ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R0 ≠ specR.word .R11), he]
  rfl

private theorem takeNonTw_R1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R11 ((.R1, d) :: rest) (f + 1) =
      (([(1 : Fin 2), 0]).take (f + 1)) ++
        takeNonTwPrefix specR .R11 rest
          (f + 1 - (([(1 : Fin 2), 0]).take (f + 1)).length) := by
  have he : specR.stride .R1 * d + specR.offset .R1 = 1 := by
    change 0 * d + 1 = 1; omega
  have hw : specR.word .R1 ^ 1 = [(1 : Fin 2), 0] := rfl
  have h0 : takeNonTwPrefix specR .R11 ((.R1, d) :: rest) (f + 1) =
      if specR.word .R1 ≠ specR.word .R11 then
        ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)) ++
          takeNonTwPrefix specR .R11 rest
            (f + 1 - ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R1 ≠ specR.word .R11), he, hw]

private theorem takeNonTw_R2 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R11 ((.R2, d) :: rest) (f + 1) =
      ((([1, 1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R11 rest
          (f + 1 - ((([1, 1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R2 * d + specR.offset .R2 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R11 ((.R2, d) :: rest) (f + 1) =
      if specR.word .R2 ≠ specR.word .R11 then
        ((specR.word .R2 ^ (specR.stride .R2 * d + specR.offset .R2)).take (f + 1)) ++
          takeNonTwPrefix specR .R11 rest
            (f + 1 - ((specR.word .R2 ^ (specR.stride .R2 * d + specR.offset .R2)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R2 ≠ specR.word .R11), he]
  rfl

private def No01110 (xs : List (Fin 2)) : Prop :=
  ∀ i (hi : i + 4 < xs.length),
    ¬ (xs[i]'(by omega) = 0 ∧ xs[i + 1]'(by omega) = 1 ∧
       xs[i + 2]'(by omega) = 1 ∧ xs[i + 3]'(by omega) = 1 ∧
       xs[i + 4]'hi = 0)

private theorem no01110_take {xs : List (Fin 2)} (h : No01110 xs) (k : ℕ) :
    No01110 (xs.take k) := by
  intro i hi ⟨h0, h1, h2, h3, h4⟩
  have hlt : i + 4 < xs.length := by
    rw [List.length_take] at hi; omega
  simp only [List.getElem_take] at h0 h1 h2 h3 h4
  exact h i hlt ⟨h0, h1, h2, h3, h4⟩

private theorem no01110_cons1 {xs : List (Fin 2)} (h : No01110 xs) :
    No01110 ((1 : Fin 2) :: xs) := by
  intro i hi ⟨h0, h1, h2, h3, h4⟩
  cases i with
  | zero => change (1 : Fin 2) = 0 at h0; exact absurd h0 (by decide)
  | succ j => exact h j (by simp at hi; omega) ⟨h0, h1, h2, h3, h4⟩

private theorem no01110_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No01110 xs) :
    No01110 ((([1] : List (Fin 2)) ^ n) ++ xs) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact no01110_cons1 ih

private theorem no01110_cons0 {xs : List (Fin 2)} (h : No01110 xs)
    (hns : ∀ h3 : 3 < xs.length,
      ¬ (xs[0]'(by omega) = 1 ∧ xs[1]'(by omega) = 1 ∧
         xs[2]'(by omega) = 1 ∧ xs[3]'h3 = 0)) :
    No01110 ((0 : Fin 2) :: xs) := by
  intro i hi ⟨h0, h1, h2, h3, h4⟩
  cases i with
  | zero => exact hns (by simp at hi; omega) ⟨h1, h2, h3, h4⟩
  | succ j => exact h j (by simp at hi; omega) ⟨h0, h1, h2, h3, h4⟩

private theorem no01110_pow0 (n : ℕ) {xs : List (Fin 2)} (h : No01110 xs)
    (hns : ∀ h3 : 3 < xs.length,
      ¬ (xs[0]'(by omega) = 1 ∧ xs[1]'(by omega) = 1 ∧
         xs[2]'(by omega) = 1 ∧ xs[3]'h3 = 0)) :
    No01110 ((([0] : List (Fin 2)) ^ n) ++ xs) := by
  induction n with
  | zero => exact h
  | succ m ih =>
      apply no01110_cons0 ih
      cases m with
      | zero => exact hns
      | succ _ => intro _ ⟨h0, _, _, _⟩; change (0 : Fin 2) = 1 at h0; exact absurd h0 (by decide)

private theorem takeNonTw_L_not_start_1110 : ∀ (L : List (TokL × ℕ)) (f : ℕ),
    validL L = true →
    ∀ h3 : 3 < (takeNonTwPrefix specL .L30 L f).length,
      ¬ ((takeNonTwPrefix specL .L30 L f)[0]'(by omega) = 1 ∧
         (takeNonTwPrefix specL .L30 L f)[1]'(by omega) = 1 ∧
         (takeNonTwPrefix specL .L30 L f)[2]'(by omega) = 1 ∧
         (takeNonTwPrefix specL .L30 L f)[3]'h3 = 0)
  | [], f, _, h3 => by cases f <;> simp [takeNonTwPrefix] at h3
  | (_, _) :: _, 0, _, h3 => by simp [takeNonTwPrefix] at h3
  | (.L30, d) :: rest, f + 1, _, h3 => by
      have he : takeNonTwPrefix specL .L30 ((.L30, d) :: rest) (f + 1) = [] := by
        simp [takeNonTwPrefix]
      rw [he] at h3; simp at h3
  | (.L0, d) :: rest, f + 1, _, h3 => by
      intro ⟨h0, _, _, _⟩
      simp only [takeNonTw_L0] at h0
      have hlen1 : 0 < ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length := by
        rw [List.length_take, len_pow0]; omega
      rw [List.getElem_append_left hlen1, List.getElem_take, getElem_pow0] at h0
      exact absurd h0 (by decide)
  | (.L1, d) :: rest, f + 1, hv, h3 => by
      intro ⟨_, h1, h2, h3e⟩
      simp only [takeNonTw_L1] at h1 h2 h3e h3
      have hch_len : ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = min (f + 1) (d + 1) := by
        rw [List.length_take, len_pow1]
      match d with
      | 0 =>
          have h1eq : (([1] : List (Fin 2)) ^ (0 + 1)).take (f + 1) = [1] :=
            List.take_of_length_le (by rw [len_pow1]; omega)
          simp only [h1eq, List.length_singleton, List.cons_append, List.nil_append] at h1 h3
          cases rest with
          | nil =>
              have hnil : takeNonTwPrefix specL .L30 [] (f + 1 - 1) = [] := by
                cases (f + 1 - 1) <;> rfl
              rw [hnil] at h3; simp only [List.length_cons, List.length_nil] at h3; omega
          | cons g rest2 =>
              rcases g with ⟨t2, d2⟩
              cases t2 with
              | L1 => simp [validL] at hv
              | L30 => simp [validL] at hv
              | L0 =>
                  cases f with
                  | zero =>
                      have h0 : takeNonTwPrefix specL .L30 ((.L0, d2) :: rest2) (0 + 1 - 1) = [] := rfl
                      rw [h0] at h3; simp only [List.length_cons, List.length_nil] at h3; omega
                  | succ f' =>
                      have hsub : f' + 1 + 1 - 1 = f' + 1 := by omega
                      simp only [hsub, takeNonTw_L0] at h1
                      have hpos : 0 < ((([0] : List (Fin 2)) ^ (d2 + 1)).take (f' + 1)).length := by
                        rw [List.length_take, len_pow0]; omega
                      rw [List.getElem_cons_succ, List.getElem_append_left hpos,
                        List.getElem_take, getElem_pow0] at h1
                      exact absurd h1 (by decide)
      | 1 =>
          by_cases hf1 : f = 0
          · subst hf1
            have h1t : (([1] : List (Fin 2)) ^ (1 + 1)).take 1 = [1] := rfl
            rw [h1t] at h3
            have h0 : takeNonTwPrefix specL .L30 rest (0 + 1 - [(1 : Fin 2)].length) = [] := takeNonTw_zero specL .L30 rest
            rw [h0, List.append_nil] at h3
            simp only [List.length_singleton] at h3; omega
          · have h2eq : (([1] : List (Fin 2)) ^ (1 + 1)).take (f + 1) = [1, 1] :=
              List.take_of_length_le (by rw [len_pow1]; omega)
            have h2len : ([(1 : Fin 2), 1]).length = 2 := rfl
            simp only [h2eq, h2len, List.cons_append, List.nil_append] at h2 h3
            cases rest with
            | nil =>
                have hnil : takeNonTwPrefix specL .L30 [] (f + 1 - 2) = [] := by
                  cases (f + 1 - 2) <;> rfl
                rw [hnil] at h3; simp only [List.length_cons, List.length_nil] at h3; omega
            | cons g rest2 =>
                rcases g with ⟨t2, d2⟩
                cases t2 with
                | L1 => simp [validL] at hv
                | L30 => simp [validL] at hv
                | L0 =>
                    cases hf2 : f + 1 - 2 with
                    | zero =>
                        rw [hf2] at h3
                        have h0 : takeNonTwPrefix specL .L30 ((.L0, d2) :: rest2) 0 = [] := rfl
                        rw [h0] at h3; simp only [List.length_cons, List.length_nil] at h3; omega
                    | succ f' =>
                        simp only [hf2, takeNonTw_L0] at h2
                        have hpos : 0 < ((([0] : List (Fin 2)) ^ (d2 + 1)).take (f' + 1)).length := by
                          rw [List.length_take, len_pow0]; omega
                        rw [List.getElem_cons_succ, List.getElem_cons_succ,
                          List.getElem_append_left hpos, List.getElem_take, getElem_pow0] at h2
                        exact absurd h2 (by decide)
      | 2 =>
          have hnil := validL_L1_2_nil hv
          subst hnil
          have h0 : takeNonTwPrefix specL .L30 []
              (f + 1 - ((([1] : List (Fin 2)) ^ (2 + 1)).take (f + 1)).length) = [] := by
            cases (f + 1 - ((([1] : List (Fin 2)) ^ (2 + 1)).take (f + 1)).length) <;> rfl
          rw [h0, List.append_nil, hch_len] at h3
          omega
      | k + 3 =>
          by_cases hf4 : 4 ≤ f + 1
          · have hlt3 : 3 < ((([1] : List (Fin 2)) ^ (k + 3 + 1)).take (f + 1)).length := by
              rw [hch_len]; omega
            rw [List.getElem_append_left hlt3, List.getElem_take, getElem_pow1] at h3e
            exact absurd h3e (by decide)
          · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (k + 3 + 1)).take (f + 1)).length = 0 := by
              rw [hch_len]; omega
            rw [hrem] at h3
            have h0 : takeNonTwPrefix specL .L30 rest 0 = [] := takeNonTw_zero specL .L30 rest
            rw [h0, List.append_nil, hch_len] at h3
            omega

private theorem takeNonTw_L_no01110 : ∀ (L : List (TokL × ℕ)) (f : ℕ),
    validL L = true → No01110 (takeNonTwPrefix specL .L30 L f)
  | [], f, _ => by cases f <;> (intro i hi; simp [takeNonTwPrefix] at hi)
  | _ :: _, 0, _ => fun i hi => by simp [takeNonTwPrefix] at hi
  | (.L30, d) :: rest, f + 1, _ => fun i hi => by
      have he : takeNonTwPrefix specL .L30 ((.L30, d) :: rest) (f + 1) = [] := by
        simp [takeNonTwPrefix]
      rw [he] at hi; simp at hi
  | (.L1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L1]
      by_cases hf : f + 1 ≤ d + 1
      · have hcl : ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = f + 1 := by
          rw [List.length_take, len_pow1]; omega
        have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by omega
        rw [hrem, takeNonTw_zero specL .L30 rest, List.append_nil]
        have hno := no01110_take (no01110_pow1 (d + 1) (xs := []) (fun _ hi => by simp at hi)) (f + 1)
        rw [List.append_nil] at hno; exact hno
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow1]; omega)
        rw [htk]
        exact no01110_pow1 (d + 1) (takeNonTw_L_no01110 rest _ (validL_tail hv))
  | (.L0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L0]
      by_cases hf : f + 1 ≤ d + 1
      · have hcl : ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = f + 1 := by
          rw [List.length_take, len_pow0]; omega
        have hrem : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by omega
        rw [hrem, takeNonTw_zero specL .L30 rest, List.append_nil]
        have hno := no01110_take (no01110_pow0 (d + 1) (xs := []) (fun _ hi => by simp at hi)
          (fun h3 => by simp at h3)) (f + 1)
        rw [List.append_nil] at hno; exact hno
      · have htk : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow0]; omega)
        rw [htk]
        exact no01110_pow0 (d + 1)
          (takeNonTw_L_no01110 rest _ (validL_tail hv))
          (takeNonTw_L_not_start_1110 rest _ (validL_tail hv))

private theorem coalesced_L : ∀ {L : List (TokL × ℕ)},
    validL L = true → GuardedCoalescedWord specL .L30 L
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_L (validL_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_L_no01110 (f :: rest) (3 * (specL.word .L30).length) hv
      have hpow : (specL.word .L30 ^ 2) = [(1 : Fin 2), 1, 1, 0, 1, 1, 1, 0] := rfl
      have hlen_t : (takeNonTwPrefix specL .L30 (f :: rest) (3 * (specL.word .L30).length)).length =
          p.length + 8 + q.length := by
        rw [← hpq, List.length_append, List.length_append, hpow]; rfl
      have hi : p.length + 3 + 4 <
          (takeNonTwPrefix specL .L30 (f :: rest) (3 * (specL.word .L30).length)).length := by
        rw [hlen_t]; omega
      apply hno (p.length + 3) hi
      have hget : ∀ k (hk : k < 8),
          (takeNonTwPrefix specL .L30 (f :: rest) (3 * (specL.word .L30).length))[p.length + k]'(by
            rw [hlen_t]; omega) =
          ([(1 : Fin 2), 1, 1, 0, 1, 1, 1, 0])[k]'hk := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 8; exact hk),
          List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem (by rw [hlen_t]; omega)] at hq
        exact (Option.some.inj hq).symm
      exact ⟨hget 3 (by omega),
        (getElem_idx_eq _ (by omega) (show p.length + 3 + 1 = p.length + 4 by omega)).trans
          (hget 4 (by omega)),
        (getElem_idx_eq _ (by omega) (show p.length + 3 + 2 = p.length + 5 by omega)).trans
          (hget 5 (by omega)),
        (getElem_idx_eq _ (by omega) (show p.length + 3 + 3 = p.length + 6 by omega)).trans
          (hget 6 (by omega)),
        (getElem_idx_eq _ (by omega) (show p.length + 3 + 4 = p.length + 7 by omega)).trans
          (hget 7 (by omega))⟩

-- `GuardedCoalescedWord` for `tR = .R11` via absence of `[1, 0, 1, 0, 1, 0]`
private def No101010 (xs : List (Fin 2)) : Prop :=
  ∀ i (hi : i + 5 < xs.length),
    ¬ (xs[i]'(by omega) = 1 ∧ xs[i + 1]'(by omega) = 0 ∧
       xs[i + 2]'(by omega) = 1 ∧ xs[i + 3]'(by omega) = 0 ∧
       xs[i + 4]'(by omega) = 1 ∧ xs[i + 5]'hi = 0)

private theorem no101010_take {xs : List (Fin 2)} (h : No101010 xs) (k : ℕ) :
    No101010 (xs.take k) := by
  intro i hi ⟨h0, h1, h2, h3, h4, h5⟩
  have hlt : i + 5 < xs.length := by rw [List.length_take] at hi; omega
  simp only [List.getElem_take] at h0 h1 h2 h3 h4 h5
  exact h i hlt ⟨h0, h1, h2, h3, h4, h5⟩

private theorem no101010_cons0 {xs : List (Fin 2)} (h : No101010 xs) :
    No101010 ((0 : Fin 2) :: xs) := by
  intro i hi ⟨h0, h1, h2, h3, h4, h5⟩
  cases i with
  | zero => change (0 : Fin 2) = 1 at h0; exact absurd h0 (by decide)
  | succ j => exact h j (by simp at hi; omega) ⟨h0, h1, h2, h3, h4, h5⟩

private theorem no101010_pow0 (n : ℕ) {xs : List (Fin 2)} (h : No101010 xs) :
    No101010 ((([0] : List (Fin 2)) ^ n) ++ xs) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact no101010_cons0 ih

private theorem no101010_cons110 {xs : List (Fin 2)} (h : No101010 xs)
    (hns : ∀ h3 : 3 < xs.length,
      ¬ (xs[0]'(by omega) = 1 ∧ xs[1]'(by omega) = 0 ∧
         xs[2]'(by omega) = 1 ∧ xs[3]'h3 = 0)) :
    No101010 ((1 : Fin 2) :: (1 : Fin 2) :: (0 : Fin 2) :: xs) := by
  intro i hi ⟨h0, h1, h2, h3, h4, h5⟩
  match i with
  | 0 => change (1 : Fin 2) = 0 at h1; exact absurd h1 (by decide)
  | 1 => exact hns (by simp at hi; omega) ⟨h2, h3, h4, h5⟩
  | 2 => change (0 : Fin 2) = 1 at h0; exact absurd h0 (by decide)
  | j + 3 => exact h j (by simp at hi; omega) ⟨h0, h1, h2, h3, h4, h5⟩

private theorem no101010_pow110 (n : ℕ) {xs : List (Fin 2)} (h : No101010 xs)
    (hns : ∀ h3 : 3 < xs.length,
      ¬ (xs[0]'(by omega) = 1 ∧ xs[1]'(by omega) = 0 ∧
         xs[2]'(by omega) = 1 ∧ xs[3]'h3 = 0)) :
    No101010 ((([1, 1, 0] : List (Fin 2)) ^ n) ++ xs) := by
  induction n with
  | zero => exact h
  | succ m ih =>
      apply no101010_cons110 ih
      cases m with
      | zero => exact hns
      | succ _ => intro _ ⟨_, h1, _, _⟩; change (1 : Fin 2) = 0 at h1; exact absurd h1 (by decide)

private theorem takeNonTw_R_not_start_10 {R : List (TokR × ℕ)} (f : ℕ)
    (hnoR1 : ∀ d r, R ≠ (.R1, d) :: r) :
    ∀ h1 : 1 < (takeNonTwPrefix specR .R11 R f).length,
      ¬ ((takeNonTwPrefix specR .R11 R f)[0]'(by omega) = 1 ∧
         (takeNonTwPrefix specR .R11 R f)[1]'h1 = 0) := by
  intro h1 ⟨ha, hb⟩
  cases f with
  | zero => simp [takeNonTwPrefix] at h1
  | succ f' =>
      cases R with
      | nil => simp [takeNonTwPrefix] at h1
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => exact hnoR1 d rest rfl
          | R11 =>
              have he : takeNonTwPrefix specR .R11 ((.R11, d) :: rest) (f' + 1) = [] := by
                simp [takeNonTwPrefix]
              rw [he] at h1; simp at h1
          | R0 =>
              simp only [takeNonTw_R0] at ha
              have hpos : 0 < ((([0] : List (Fin 2)) ^ (d + 1)).take (f' + 1)).length := by
                rw [List.length_take, len_pow0]; omega
              rw [List.getElem_append_left hpos, List.getElem_take, getElem_pow0] at ha
              exact absurd ha (by decide)
          | R2 =>
              simp only [takeNonTw_R2] at hb h1
              cases f' with
              | zero =>
                  have hcl : ((([1, 1, 0] : List (Fin 2)) ^ (d + 1)).take 1).length = 1 := by
                    rw [List.length_take, len_pow110]; omega
                  have htk0 : takeNonTwPrefix specR .R11 rest
                      (0 + 1 - ((([1, 1, 0] : List (Fin 2)) ^ (d + 1)).take 1).length) = [] := by
                    rw [hcl]; exact takeNonTw_zero specR .R11 rest
                  rw [htk0, List.append_nil, hcl] at h1; omega
              | succ f'' =>
                  have hpos : 1 < ((([1, 1, 0] : List (Fin 2)) ^ (d + 1)).take (f'' + 1 + 1)).length := by
                    rw [List.length_take, len_pow110]; omega
                  rw [List.getElem_append_left hpos, List.getElem_take, getElem_pow110] at hb
                  exact absurd hb (by decide)

private theorem takeNonTw_R_not_start_1010 {R : List (TokR × ℕ)} (f : ℕ)
    (hv : validR R = true) :
    ∀ h3 : 3 < (takeNonTwPrefix specR .R11 R f).length,
      ¬ ((takeNonTwPrefix specR .R11 R f)[0]'(by omega) = 1 ∧
         (takeNonTwPrefix specR .R11 R f)[1]'(by omega) = 0 ∧
         (takeNonTwPrefix specR .R11 R f)[2]'(by omega) = 1 ∧
         (takeNonTwPrefix specR .R11 R f)[3]'h3 = 0) := by
  intro h3 ⟨ha, hb, hc, hd⟩
  cases f with
  | zero => simp [takeNonTwPrefix] at h3
  | succ f' =>
      cases R with
      | nil => simp [takeNonTwPrefix] at h3
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              have hnoR1 : ∀ d' r', rest ≠ (.R1, d') :: r' := by
                intro d' r' he; subst he; simp [validR] at hv
              simp only [takeNonTw_R1] at hc hd h3
              cases f' with
              | zero =>
                  have h1t : ([(1 : Fin 2), 0]).take 1 = [1] := rfl
                  rw [h1t] at h3
                  have h0 : takeNonTwPrefix specR .R11 rest (0 + 1 - [(1 : Fin 2)].length) = [] := takeNonTw_zero specR .R11 rest
                  rw [h0, List.append_nil] at h3
                  simp only [List.length_singleton] at h3; omega
              | succ f'' =>
                  have htk : ([(1 : Fin 2), 0]).take (f'' + 1 + 1) = [1, 0] :=
                    List.take_of_length_le (by change 2 ≤ _; omega)
                  have h2l : ([(1 : Fin 2), 0]).length = 2 := rfl
                  have hsub : f'' + 1 + 1 - 2 = f'' := by omega
                  simp only [htk, h2l, hsub, List.cons_append, List.nil_append] at hc hd h3
                  exact takeNonTw_R_not_start_10 f'' hnoR1 (by simp at h3; omega) ⟨hc, hd⟩
          | R0 =>
              exact takeNonTw_R_not_start_10 (f' + 1) (fun _ _ h => by cases h) (by omega) ⟨ha, hb⟩
          | R11 =>
              exact takeNonTw_R_not_start_10 (f' + 1) (fun _ _ h => by cases h) (by omega) ⟨ha, hb⟩
          | R2 =>
              exact takeNonTw_R_not_start_10 (f' + 1) (fun _ _ h => by cases h) (by omega) ⟨ha, hb⟩

private theorem takeNonTw_R_no101010 : ∀ (R : List (TokR × ℕ)) (f : ℕ),
    validR R = true → No101010 (takeNonTwPrefix specR .R11 R f)
  | [], f, _ => by cases f <;> (intro i hi; simp [takeNonTwPrefix] at hi)
  | _ :: _, 0, _ => fun i hi => by simp [takeNonTwPrefix] at hi
  | (.R11, d) :: rest, f + 1, _ => fun i hi => by
      have he : takeNonTwPrefix specR .R11 ((.R11, d) :: rest) (f + 1) = [] := by
        simp [takeNonTwPrefix]
      rw [he] at hi; simp at hi
  | (.R0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R0]
      by_cases hf : f + 1 ≤ d + 1
      · have hcl : ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = f + 1 := by
          rw [List.length_take, len_pow0]; omega
        have hrem : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by omega
        rw [hrem, takeNonTw_zero specR .R11 rest, List.append_nil]
        have hno := no101010_take (no101010_pow0 (d + 1) (xs := []) (fun _ hi => by simp at hi)) (f + 1)
        rw [List.append_nil] at hno; exact hno
      · have htk : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow0]; omega)
        rw [htk]
        exact no101010_pow0 (d + 1) (takeNonTw_R_no101010 rest _ (validR_tail hv))
  | (.R1, _) :: rest, f + 1, hv => by
      rw [takeNonTw_R1]
      cases f with
      | zero =>
          intro i hi
          have h1t : ([(1 : Fin 2), 0]).take 1 = [1] := rfl
          rw [h1t] at hi
          have h0 : takeNonTwPrefix specR .R11 rest (0 + 1 - [(1 : Fin 2)].length) = [] := takeNonTw_zero specR .R11 rest
          rw [h0, List.append_nil] at hi
          simp only [List.length_singleton] at hi; omega
      | succ f' =>
          have htk : ([(1 : Fin 2), 0]).take (f' + 1 + 1) = [1, 0] :=
            List.take_of_length_le (by change 2 ≤ _; omega)
          rw [htk]
          rw [show ([(1 : Fin 2), 0]).length = 2 from rfl,
            show f' + 1 + 1 - 2 = f' by omega]
          simp only [List.cons_append, List.nil_append]
          intro i hi ⟨h0, h1, h2, h3, h4, h5⟩
          match i with
          | 0 =>
              exact takeNonTw_R_not_start_1010 f' (validR_tail hv)
                (by simp at hi; omega) ⟨h2, h3, h4, h5⟩
          | 1 => change (0 : Fin 2) = 1 at h0; exact absurd h0 (by decide)
          | j + 2 =>
              exact takeNonTw_R_no101010 rest f' (validR_tail hv)
                j (by simp at hi; omega) ⟨h0, h1, h2, h3, h4, h5⟩
  | (.R2, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R2]
      by_cases hf : f + 1 ≤ 3 * (d + 1)
      · have hcl : ((([1, 1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = f + 1 := by
          rw [List.length_take, len_pow110]; omega
        have hrem : f + 1 - ((([1, 1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by omega
        rw [hrem, takeNonTw_zero specR .R11 rest, List.append_nil]
        have hno := no101010_take (no101010_pow110 (d + 1) (xs := [])
          (fun _ hi => by simp at hi) (fun h3 => by simp at h3)) (f + 1)
        rw [List.append_nil] at hno; exact hno
      · have htk : (([1, 1, 0] : List (Fin 2)) ^ (d + 1)).take (f + 1) =
            ([1, 1, 0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow110]; omega)
        rw [htk]
        exact no101010_pow110 (d + 1)
          (takeNonTw_R_no101010 rest _ (validR_tail hv))
          (takeNonTw_R_not_start_1010 _ (validR_tail hv))

private theorem coalesced_R : ∀ {R : List (TokR × ℕ)},
    validR R = true → GuardedCoalescedWord specR .R11 R
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_R (validR_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_R_no101010 (f :: rest) (3 * (specR.word .R11).length) hv
      have hpow : (specR.word .R11 ^ 2) = [(1 : Fin 2), 0, 1, 0, 1, 0, 1, 0] := rfl
      have hlen_t : (takeNonTwPrefix specR .R11 (f :: rest) (3 * (specR.word .R11).length)).length =
          p.length + 8 + q.length := by
        rw [← hpq, List.length_append, List.length_append, hpow]; rfl
      have hi : p.length + 5 <
          (takeNonTwPrefix specR .R11 (f :: rest) (3 * (specR.word .R11).length)).length := by
        rw [hlen_t]; omega
      apply hno p.length hi
      have hget : ∀ k (hk : k < 8),
          (takeNonTwPrefix specR .R11 (f :: rest) (3 * (specR.word .R11).length))[p.length + k]'(by
            rw [hlen_t]; omega) =
          ([(1 : Fin 2), 0, 1, 0, 1, 0, 1, 0])[k]'hk := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 8; exact hk),
          List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem (by rw [hlen_t]; omega)] at hq
        exact (Option.some.inj hq).symm
      exact ⟨hget 0 (by omega), hget 1 (by omega), hget 2 (by omega),
        hget 3 (by omega), hget 4 (by omega), hget 5 (by omega)⟩

-- ============================================================================
-- Section 7: Inductive Sweeps & Exact Raw TM Micro-Step Lemmas
-- ============================================================================

private theorem ms_zero (cfg : Cfg (Fin 2) (Fin 6)) :
    multiStep target_tm cfg 0 = some cfg := rfl

private theorem ms_succ (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) :
    multiStep target_tm cfg (n + 1) =
      (multiStep target_tm cfg n).bind (step target_tm) := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

private theorem ms_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {m n : ℕ}
    (h1 : multiStep target_tm c₁ m = some c₂)
    (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (m + n) = some c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm m n, Function.iterate_add_apply]
  rcases h : (Option.bind · (step target_tm))^[m] (some c₁) with _ | c'
  · rw [h] at h1; nomatch h1
  · rw [h] at h1; cases h1; exact h2

private theorem gsDir_add {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {m n : ℕ} {d : Dir}
    (hn : 1 ≤ n) (h1 : multiStep target_tm c₁ m = some c₂)
    (h2 : GSFinalStepDir target_tm c₂ n d) :
    GSFinalStepDir target_tm c₁ (m + n) d := by
  rcases h2 with ⟨c_prev, hprev, hdir⟩
  refine ⟨c_prev, ?_, hdir⟩
  rw [show m + n - 1 = m + (n - 1) by omega]
  exact ms_add h1 hprev

/-- Single 4-step `mSEP` sweep across `[1, 0, 1, 0]` pushing `[1, 1, 1, 0]` onto `L`. -/
private theorem step_SEP_one_1010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l,
        (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 4 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> l, r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

/-- Local dynamically-live inductive rightward `mSEP` sweep across `m` copies of
    `[1, 0, 1, 0]` (`4 * m` raw steps on `target_tm`, directly establishing Check 8m). -/
theorem step_SEP_pow1010_local (m : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (([1, 0, 1, 0] : List (Fin 2)) ^ m) +> r⟩⟩ (4 * m) =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> ((([1, 1, 1, 0] : List (Fin 2)) ^ m) +> l), r⟩⟩ := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
      rw [list_pow_succ_left ([1, 0, 1, 0] : List (Fin 2)) m, append_assoc_lb]
      have h1 := step_SEP_one_1010 l ((([1, 0, 1, 0] : List (Fin 2)) ^ m) +> r)
      have h2 := ih ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)
      have hpow : (([1, 1, 1, 0] : List (Fin 2)) ^ m) +>
          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) =
          (([1, 1, 1, 0] : List (Fin 2)) ^ (m + 1)) +> l := by
        change (([1, 1, 1, 0] : List (Fin 2)) ^ m) +> (([1, 1, 1, 0] : List (Fin 2)) +> l) = _
        rw [← append_assoc_lb, ← list_pow_succ_right]
      rw [hpow] at h2
      rw [show 4 * (m + 1) = 4 + 4 * m by omega]
      exact ms_add h1 h2

/-- Leftward `mE1` sweep across `m` copies of `[1, 1, 1, 0]` (`6 * m` raw steps),
    lifted directly from `PriorGuarded.step_E1_pow1110`. -/
theorem step_E1_pow1110_grd (m : ℕ) (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> ((([1, 1, 1, 0] : List (Fin 2)) ^ m) +> l)) <{{4}} ((0 : Fin 2) >> r))
      (6 * m) =
      some (((1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ m) +> r))) := by
  rw [target_tm_eq_grd]
  exact PriorGuarded.step_E1_pow1110 m l r

-- Finite raw micro-step lemmas (`mC` uses `pfxL = [1]`, `pfxR = []`)
private theorem raw_C_00 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> r)) 2 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) ∧
    GSFinalStepDir target_tm
      (((1 : Fin 2) >> l) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> r)) 2 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_C_01 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> r)) 4 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_C_10 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> r)) 1 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_C_11 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) 3 =
      some (((1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> (0 : Fin 2) >> r)) ∧
    GSFinalStepDir target_tm
      (((1 : Fin 2) >> l) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> r)) 3 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> l, (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Finite raw micro-step lemmas (`mSEP`)
private theorem raw_SEP_000 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 4 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> r)) ∧
    GSFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> r⟩⟩
      4 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩,
      ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP_001 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> r⟩⟩ 6 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, (1 : Fin 2) >> r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP_010 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 3 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, r⟩⟩ := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP_011 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r⟩⟩ 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (0 : Fin 2) >> r)) ∧
    GSFinalStepDir target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r⟩⟩
      5 Dir.left := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 3, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l, (0 : Fin 2) >> r⟩⟩,
      ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP_10 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 3 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) {{2}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_SEP_110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      ⟨some 0, ⟨0, (0 : Fin 2) >> l, (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ 4 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l)
        {{2}}> r) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Finite raw micro-step lemmas (`mE1`)
private theorem raw_E1_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 4 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> r) ∧
    GSFinalStepDir target_tm
      (((1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 4 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 1, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_100_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 3 =
        some cfg_h ∧ (step target_tm cfg_h).isNone = true := by
  refine ⟨⟨some 4, ⟨0, l, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_101 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 3 =
      some (((1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{4}} ((0 : Fin 2) >> r)) 3 =
      some (((0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_E1_1111 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> r)) 5 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> l,
        (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ ∧
    GSFinalStepDir target_tm
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> r)) 5 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 2, ⟨1, l, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩,
      ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

-- Finite raw micro-step lemmas (`mF1`)
private theorem raw_F1_0 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) 5 =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) {{2}}> r) ∧
    GSFinalStepDir target_tm
      (((0 : Fin 2) >> (0 : Fin 2) >> l) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> r)) 5 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 1, ⟨0, (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l, r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_100_halt (l r : ListBlank (Fin 2)) :
    ∃ cfg_h, multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
        some cfg_h ∧ (step target_tm cfg_h).isNone = true := by
  refine ⟨⟨some 4, ⟨0, l, (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩,
    ?_, rfl⟩
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_101 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
      some (((1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 3 =
      some (((0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_1110 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 6 =
      some (((1 : Fin 2) >> l) <{{4}}
        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r)) := by
  simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
    step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem raw_F1_1111 (l r : ListBlank (Fin 2)) :
    multiStep target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 5 =
      some ⟨some 0, ⟨0, (0 : Fin 2) >> l,
        (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩ ∧
    GSFinalStepDir target_tm
      (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{5}}
        ((1 : Fin 2) >> (0 : Fin 2) >> r)) 5 Dir.right := by
  constructor
  · simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]
  · refine ⟨⟨some 2, ⟨1, l, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
      (1 : Fin 2) >> (0 : Fin 2) >> r⟩⟩, ?_, rfl⟩
    simp only [ms_succ, ms_zero, Option.bind_some, Option.map,
      step, target_tm, Tape.write, Tape.move, ListBlank.head_cons, ListBlank.tail_cons]

private theorem encR_eq_one_cons {R : List (TokR × ℕ)} (_hv : validR R = true)
    (hno0 : ∀ d r, R ≠ (.R0, d) :: r) (hne : R ≠ []) :
    ∃ r', encGuardedHalf specR R = (1 : Fin 2) >> r' := by
  cases R with
  | nil => exact (hne rfl).elim
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => exact (hno0 d rest rfl).elim
      | R1 => exact ⟨(0 : Fin 2) >> encGuardedHalf specR rest, encR_R1 d rest⟩
      | R11 =>
          exact ⟨(0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
            ((([1, 0, 1, 0] : List (Fin 2)) ^ d) +> encGuardedHalf specR rest),
            by rw [encR_R11, lb_pow_1010_succ]⟩
      | R2 =>
          exact ⟨(1 : Fin 2) >> (0 : Fin 2) >>
            ((([1, 1, 0] : List (Fin 2)) ^ d) +> encGuardedHalf specR rest),
            by rw [encR_R2, lb_pow_110_succ]⟩

-- ============================================================================
-- Section 8: `one_sided_word_stack_step_sound` (with `UnifiedJBLU` & `GSFinalStepDir`)
-- ============================================================================

private theorem jblu_mk
    {isR isR' : Bool} {cL cR cL' cR' n rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    (hn : 1 ≤ n)
    (hL : HalfUpdate specL L L' rdL wrL pL)
    (hR : HalfUpdate specR R R' rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16)
    (hwr : wrL + wrR ≤ n + 16)
    (hno2 : ¬ ((pL = true ∧ ¬ (cL + guardedStackBitLen specL L < cL' + guardedStackBitLen specL L')) ∧
               (pR = true ∧ ¬ (cR + guardedStackBitLen specR R < cR' + guardedStackBitLen specR R'))))
    (hsame : isR = isR' →
      if isR then
        (L' = [] ∨ cL + guardedStackBitLen specL L ≤ cL' + guardedStackBitLen specL L') ∧ pR = false
      else
        (R' = [] ∨ cR + guardedStackBitLen specR R ≤ cR' + guardedStackBitLen specR R') ∧ pL = false)
    (hpL : pL = true →
      cL + guardedStackBitLen specL L < cL' + guardedStackBitLen specL L' ∨
      (isR = false ∧ isR' = true ∧
        cL + cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          cL' + cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R'))
    (hpR : pR = true →
      cR + guardedStackBitLen specR R < cR' + guardedStackBitLen specR R' ∨
      (isR = true ∧ isR' = false ∧
        cL + cR + guardedStackBitLen specL L + guardedStackBitLen specR R ≤
          cL' + cR' + guardedStackBitLen specL L' + guardedStackBitLen specR R')) :
    UnifiedJBLU specL specR isR isR' cL cR cL' cR' L L' R R' n :=
  ⟨hn, rdL, wrL, rdR, wrR, pL, pR, hL, hR, hrd, hwr, hno2, hsame, hpL, hpR⟩

private theorem step_mC_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GuardedStackState StackMode TokL TokR}
    (hs : stepMC L R = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mC) L)
        (gsEffCushionLen specR (modePfxR .mC) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg ⟨.mC, L, R⟩) n Dir.left) ∧
      ((evalStackCfg ⟨.mC, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases R with
  | nil =>
      simp only [stepMC, Option.some.injEq] at hs; subst hs
      have hL_grow : guardedStackBitLen specL (pushL1_1 L) = guardedStackBitLen specL L + 1 :=
        blL_pushL1_1 hvL
      rcases hu_pushL1_1 hvL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
      have hraw := raw_C_00 (encGuardedHalf specL L) default
      have hdef : (0 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
        rw [zero_cons_default_lb, zero_cons_default_lb]
      rw [hdef] at hraw
      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_1 hvL, rfl⟩, 2, ?_, ?_, ?_⟩
      · exact jblu_mk (by omega) hhuL (halfUpdate_refl specR []) (by omega) (by omega)
          (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
          (by intro h; cases h)
          (by intro _; exact Or.inl (by simp [effCL_mC, effCL_mE1, hL_grow]))
          (by intro h; exact (Bool.false_ne_true h).elim)
      · intro _; rw [eval_mC, encR_nil]; exact hraw.2
      · rw [eval_mC, encR_nil, eval_mE1, encR_nil, encL_pushL1_1]; exact hraw.1
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          cases d with
          | zero =>
              simp only [stepMC, Option.some.injEq] at hs; subst hs
              have hne : rest ≠ [] := by intro he; subst he; simp [validR] at hvR
              have hno0 : ∀ d' r', rest ≠ (.R0, d') :: r' := by
                intro d' r' he; subst he; simp [validR] at hvR
              rcases encR_eq_one_cons (validR_tail hvR) hno0 hne with ⟨r', hr'⟩
              refine ⟨(evalValid_iff _).mpr ⟨hvL, validR_tail hvR⟩, 4, ?_, ?_, ?_⟩
              · have hhuR := halfUpdate_caseA specR [(.R0, 0)] [] rest
                refine jblu_mk (by omega) (halfUpdate_refl specL L) hhuR
                  (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0]) (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons])
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro _; refine ⟨?_, rfl⟩
                      cases L with
                      | nil => exact Or.inl rfl
                      | cons _ _ => exact Or.inr (by simp [effCL_mC, effCL_mSEP]))
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro h; simp [modeIsRight] at h
              · rw [eval_mC, encR_R0, list_pow_one, eval_mSEP]
                change multiStep target_tm (((1 : Fin 2) >> encGuardedHalf specL L) {{2}}>
                  ((0 : Fin 2) >> encGuardedHalf specR rest)) 4 = _
                rw [hr']
                exact raw_C_01 (encGuardedHalf specL L) r'
          | succ d' =>
              simp only [stepMC, Option.some.injEq] at hs; subst hs
              have hL_grow : guardedStackBitLen specL (pushL1_1 L) = guardedStackBitLen specL L + 1 :=
                blL_pushL1_1 hvL
              rcases hu_pushL1_1 hvL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
              have hraw := raw_C_00 (encGuardedHalf specL L) (encGuardedHalf specR (decR0 d' rest))
              have hhuR : ∃ rdR pR, HalfUpdate specR ((.R0, d' + 1) :: rest) (decR0 d' rest) rdR 0 pR ∧ rdR = 2 := by
                cases d' with
                | zero =>
                    refine ⟨2, false, ?_, rfl⟩
                    simpa [decR0, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0] using
                      halfUpdate_caseA specR [(.R0, 1)] [] rest
                | succ k =>
                    refine ⟨2, decide (k < k + 2 ∧ 2 ≤ k + 2), ?_, rfl⟩
                    have h := halfUpdate_caseB specR [] [] rest .R0 (k + 2) k (by decide)
                    simpa [decR0, guardedStackBitLen_nil, guardedStackBitLen_cons, specR] using h
              rcases hhuR with ⟨rdR, pR, hhuR, hrdR⟩
              have hvL' := validL_pushL1_1 hvL
              have hvalR : validR (decR0 d' rest) = true := by
                cases d' with
                | zero => exact validR_tail hvR
                | succ k =>
                    cases rest with
                    | nil => simp [validR] at hvR
                    | cons _ _ => exact hvR
              have hbits : gsEffCushionLen specL (modePfxL .mC) L +
                  gsEffCushionLen specR (modePfxR .mC) ((.R0, d' + 1) :: rest) +
                  guardedStackBitLen specL L + guardedStackBitLen specR ((.R0, d' + 1) :: rest) ≤
                  gsEffCushionLen specL (modePfxL .mE1) (pushL1_1 L) +
                  gsEffCushionLen specR (modePfxR .mE1) (decR0 d' rest) +
                  guardedStackBitLen specL (pushL1_1 L) + guardedStackBitLen specR (decR0 d' rest) := by
                cases d' with
                | zero =>
                    have hne_r : rest ≠ [] := by intro he; subst he; simp [validR] at hvR
                    dsimp only [decR0]
                    rw [effCL_mC, effCR_mC, effCL_mE1, effCR_mE1, if_neg hne_r, hL_grow]
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0]; omega
                | succ k =>
                    dsimp only [decR0]
                    rw [effCL_mC, effCR_mC, effCL_mE1, effCR_mE1, if_neg (List.cons_ne_nil _ _), hL_grow]
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0]; omega
              refine ⟨(evalValid_iff _).mpr ⟨hvL', hvalR⟩, 2, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                  (by intro ⟨⟨_, hng⟩, _⟩; exact hng (by simp [effCL_mC, effCL_mE1, hL_grow]))
                  (by intro h; cases h)
                  (by intro _; exact Or.inl (by simp [effCL_mC, effCL_mE1, hL_grow]))
                  (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
              · intro _
                rw [eval_mC, encR_R0, lb_pow_0_succ, ← encR_R0, encR_decR0]
                exact hraw.2
              · rw [eval_mC, eval_mE1, encL_pushL1_1, encR_R0, lb_pow_0_succ, ← encR_R0, encR_decR0]
                exact hraw.1
      | R1 =>
          simp only [stepMC, Option.some.injEq] at hs; subst hs
          have hL_grow := blL_pushL1_1 hvL
          rcases hu_pushL1_1 hvL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
          have hhuR := halfUpdate_caseA specR [(.R1, d)] [] rest
          have hcL' : gsEffCushionLen specL (modePfxL .mSEP) (pushL1_1 L) = 1 :=
            effL_zero_of_ne_nil (ne_nil_of_pushL1_1 L)
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_1 hvL, validR_tail hvR⟩, 1, ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) hhuL hhuR
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1]; omega)
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
              (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                  rw [effCL_mC, hcL', hL_grow]; omega)
              (by intro _; exact Or.inl (by rw [effCL_mC, hcL', hL_grow]; omega))
              (by intro h; exact (Bool.false_ne_true h).elim)
          · intro h; simp [modeIsRight] at h
          · rw [eval_mC, eval_mSEP, encR_R1, encL_pushL1_1]
            exact raw_C_10 (encGuardedHalf specL L) (encGuardedHalf specR rest)
      | R11 =>
          simp only [stepMC, Option.some.injEq] at hs; subst hs
          have hnoR1 : ∀ d' r', rest ≠ (.R1, d') :: r' := by
            intro d' r' he; subst he; simp [validR] at hvR
          have hpr1 : pushR1 rest = (.R1, 0) :: rest := pushR1_of_ne_R1 hnoR1
          rcases hu_pushL30_on_pushL1_1 d hvL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
          have hhuR : HalfUpdate specR ((.R11, d) :: rest) (pushR1 rest) (4 * (d + 1)) 2 false := by
            rw [hpr1]
            simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11, fblR_R1] using
              halfUpdate_caseA specR [(.R11, d)] [(.R1, 0)] rest
          have hL_grow : guardedStackBitLen specL (pushL30 d (pushL1_1 L)) =
              guardedStackBitLen specL L + 1 + 4 * d := by
            have hne := ne_nil_of_pushL1_1 L
            rw [blL_pushL30, if_neg hne, blL_pushL1_1 hvL]
          have hne_out : pushL30 d (pushL1_1 L) ≠ [] := by
            cases d with
            | zero => exact ne_nil_of_pushL1_1 L
            | succ d' => exact ne_nil_of_pushL30_succ d' _
          have hcL' : gsEffCushionLen specL (modePfxL .mSEP) (pushL30 d (pushL1_1 L)) = 1 :=
            effL_zero_of_ne_nil hne_out
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL30 d (validL_pushL1_1 hvL),
            validR_pushR1 (validR_tail hvR)⟩, 1 + 4 * d, ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
              (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                  rw [effCL_mC, hcL', hL_grow]; omega)
              (by intro _; exact Or.inl (by rw [effCL_mC, hcL', hL_grow]; omega))
              (by intro h; exact (Bool.false_ne_true h).elim)
          · intro h; simp [modeIsRight] at h
          · rw [eval_mC, eval_mSEP, encR_R11, lb_pow_1010_succ,
              encL_pushL30, encL_pushL1_1, encR_pushR1]
            have h1 := raw_C_10 (encGuardedHalf specL L)
              ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ d) +>
                encGuardedHalf specR rest))
            have hcomm := pow1010_comm_10 d (encGuardedHalf specR rest)
            have h2 := step_SEP_pow1010_local d ((1 : Fin 2) >> encGuardedHalf specL L)
              ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest)
            rw [hcomm] at h2
            exact ms_add h1 h2
      | R2 =>
          simp only [stepMC, Option.some.injEq] at hs; subst hs
          rcases hu_R2_pushR0_two [] d rest with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hpR_ge⟩
          simp only [List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons, Nat.zero_add] at hhuR hrdR
          have hvR' : validR (pushR0_two (decR2 d rest)) = true :=
            validR_pushR0_two (validR_decR2 hvR)
          have hraw := raw_C_11 (encGuardedHalf specL L)
            ((0 : Fin 2) >> encGuardedHalf specR (decR2 d rest))
          have hbits : pR = true →
              gsEffCushionLen specL (modePfxL .mC) L +
              gsEffCushionLen specR (modePfxR .mC) ((.R2, d) :: rest) +
              guardedStackBitLen specL L + guardedStackBitLen specR ((.R2, d) :: rest) ≤
              gsEffCushionLen specL (modePfxL .mE1) L +
              gsEffCushionLen specR (modePfxR .mE1) (pushR0_two (decR2 d rest)) +
              guardedStackBitLen specL L + guardedStackBitLen specR (pushR0_two (decR2 d rest)) := by
            intro hp
            have hd_pos := hpR_ge hp
            cases d with
            | zero => omega
            | succ d' =>
                dsimp only [decR2, pushR0_two]
                rw [effCL_mC, effCR_mC, effCL_mE1, effCR_mE1]
                simp only [List.cons_ne_nil, ↓reduceIte, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0, fblR_R2]
                omega
          refine ⟨(evalValid_iff _).mpr ⟨hvL, hvR'⟩, 3, ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) (halfUpdate_refl specL L) hhuR (by omega) (by omega)
              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
              (by intro h; cases h)
              (by intro h; exact (Bool.false_ne_true h).elim)
              (by intro hp; exact Or.inr ⟨rfl, rfl, hbits hp⟩)
          · intro _; rw [eval_mC, encR_decR2]; exact hraw.2
          · rw [eval_mC, eval_mE1, encR_decR2, encR_pushR0_two]; exact hraw.1

private theorem eff_blL_mSEP_pushL30 (m : ℕ) (hm : 1 ≤ m) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L + 4 * m =
      1 + guardedStackBitLen specL (pushL30 m L) := by
  cases L with
  | nil =>
      have hc : gsEffCushionLen specL (modePfxL .mSEP) [] = 0 := by rw [effCL_mSEP, if_pos rfl]
      have hbl : guardedStackBitLen specL [] = 0 := rfl
      have hm0 : m ≠ 0 := by omega
      have h3 : guardedStackBitLen specL (pushL30 m []) = 4 * m - 1 := by
        rw [blL_pushL30, if_pos rfl, if_neg hm0]
      rw [hc, hbl, h3]; omega
  | cons f r =>
      have hc : gsEffCushionLen specL (modePfxL .mSEP) (f :: r) = 1 := by
        rw [effCL_mSEP, if_neg (List.cons_ne_nil f r)]
      have h3 : guardedStackBitLen specL (pushL30 m (f :: r)) =
          guardedStackBitLen specL (f :: r) + 4 * m := by
        rw [blL_pushL30, if_neg (List.cons_ne_nil f r)]
      rw [hc, h3]; omega

private theorem eff_blL_mSEP_pushL_110 (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L + 3 =
      1 + guardedStackBitLen specL (pushL_110 L) := by
  cases L with
  | nil =>
      have hc : gsEffCushionLen specL (modePfxL .mSEP) [] = 0 := by rw [effCL_mSEP, if_pos rfl]
      have hbl : guardedStackBitLen specL [] = 0 := rfl
      have h3 : guardedStackBitLen specL (pushL_110 []) = 2 := by rw [blL_pushL_110, if_pos rfl]
      rw [hc, hbl, h3]
  | cons f r =>
      have hc : gsEffCushionLen specL (modePfxL .mSEP) (f :: r) = 1 := by
        rw [effCL_mSEP, if_neg (List.cons_ne_nil f r)]
      have h3 : guardedStackBitLen specL (pushL_110 (f :: r)) =
          guardedStackBitLen specL (f :: r) + 3 := by
        rw [blL_pushL_110, if_neg (List.cons_ne_nil f r)]
      rw [hc, h3]; omega

private theorem eff_blL_mSEP_pushL_10 (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L + 2 =
      1 + guardedStackBitLen specL (pushL_10 L) := by
  cases L with
  | nil =>
      have hc : gsEffCushionLen specL (modePfxL .mSEP) [] = 0 := by rw [effCL_mSEP, if_pos rfl]
      have hbl : guardedStackBitLen specL [] = 0 := rfl
      have h3 : guardedStackBitLen specL (pushL_10 []) = 1 := by rw [blL_pushL_10, if_pos rfl]
      rw [hc, hbl, h3]
  | cons f r =>
      have hc : gsEffCushionLen specL (modePfxL .mSEP) (f :: r) = 1 := by
        rw [effCL_mSEP, if_neg (List.cons_ne_nil f r)]
      have h3 : guardedStackBitLen specL (pushL_10 (f :: r)) =
          guardedStackBitLen specL (f :: r) + 2 := by
        rw [blL_pushL_10, if_neg (List.cons_ne_nil f r)]
      rw [hc, h3]; omega

private theorem step_mSEP_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GuardedStackState StackMode TokL TokR}
    (hs : stepMSEP L R = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR true (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mSEP) L)
        (gsEffCushionLen specR (modePfxR .mSEP) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg ⟨.mSEP, L, R⟩) n Dir.left) ∧
      ((evalStackCfg ⟨.mSEP, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases R with
  | nil =>
      simp only [stepMSEP, Option.some.injEq] at hs; subst hs
      rcases hu_pushL_110 L with ⟨wrL, hhuL, hwrL⟩
      have hraw := raw_SEP_000 (encGuardedHalf specL L) default
      have hdef : (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
        rw [zero_cons_default_lb, zero_cons_default_lb, zero_cons_default_lb]
      rw [hdef] at hraw
      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL_110 hvL, rfl⟩, 4, ?_, ?_, ?_⟩
      · exact jblu_mk (by omega) hhuL (halfUpdate_refl specR []) (by omega) (by omega)
          (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
          (by intro h; cases h)
          (by intro h; exact (Bool.false_ne_true h).elim)
          (by intro h; exact (Bool.false_ne_true h).elim)
      · intro _; rw [eval_mSEP, encR_nil]; exact hraw.2
      · rw [eval_mSEP, encR_nil, eval_mE1, encR_nil, encL_pushL_110]; exact hraw.1
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R11 =>
          simp only [stepMSEP, Option.some.injEq] at hs; subst hs
          rcases hu_pushL30 (d + 1) L with ⟨wrL, hhuL, hwrL⟩
          have hhuR := halfUpdate_caseA specR [(.R11, d)] [] rest
          have hne_out := ne_nil_of_pushL30_succ d L
          have hL_le : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L ≤
              gsEffCushionLen specL (modePfxL .mSEP) (pushL30 (d + 1) L) +
                guardedStackBitLen specL (pushL30 (d + 1) L) := by
            have he := eff_blL_mSEP_pushL30 (d + 1) (by omega) L
            rw [effCL_mSEP (pushL30 (d + 1) L), if_neg hne_out]; omega
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL30 (d + 1) hvL, validR_tail hvR⟩,
            4 * (d + 1), ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) hhuL hhuR
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11]; omega) (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
              (by intro _; exact ⟨Or.inr hL_le, rfl⟩)
              (by intro h; exact (Bool.false_ne_true h).elim)
              (by intro h; exact (Bool.false_ne_true h).elim)
          · intro h; simp [modeIsRight] at h
          · rw [eval_mSEP, eval_mSEP, encR_R11, encL_pushL30]
            exact step_SEP_pow1010_local (d + 1) (encGuardedHalf specL L) (encGuardedHalf specR rest)
      | R1 =>
          simp only [stepMSEP, Option.some.injEq] at hs; subst hs
          rcases hu_pushL_110 L with ⟨wrL, hhuL, hwrL⟩
          have hhuR := halfUpdate_caseA specR [(.R1, d)] [] rest
          have hL_le : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L ≤
              gsEffCushionLen specL (modePfxL .mC) (pushL_110 L) +
                guardedStackBitLen specL (pushL_110 L) := by
            have he := eff_blL_mSEP_pushL_110 L; rw [effCL_mC]; omega
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL_110 hvL, validR_tail hvR⟩, 3, ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) hhuL hhuR
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1]; omega) (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
              (by intro _; exact ⟨Or.inr hL_le, rfl⟩)
              (by intro h; exact (Bool.false_ne_true h).elim)
              (by intro h; exact (Bool.false_ne_true h).elim)
          · intro h; simp [modeIsRight] at h
          · rw [eval_mSEP, eval_mC, encR_R1, encL_pushL_110]
            exact raw_SEP_10 (encGuardedHalf specL L) (encGuardedHalf specR rest)
      | R2 =>
          cases d with
          | zero =>
              simp only [stepMSEP, Option.some.injEq] at hs; subst hs
              rcases hu_pushL30 1 L with ⟨wrL, hhuL, hwrL⟩
              have hhuR := halfUpdate_caseA specR [(.R2, 0)] [] rest
              have hL_le : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L ≤
                  gsEffCushionLen specL (modePfxL .mC) (pushL30 1 L) +
                    guardedStackBitLen specL (pushL30 1 L) := by
                have he := eff_blL_mSEP_pushL30 1 (by omega) L; rw [effCL_mC]; omega
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL30 1 hvL, validR_tail hvR⟩, 4, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro _; exact ⟨Or.inr hL_le, rfl⟩)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro h; simp [modeIsRight] at h
              · rw [eval_mSEP, eval_mC, encR_R2, list_pow_one, encL_pushL30, list_pow_one]
                exact raw_SEP_110 (encGuardedHalf specL L) (encGuardedHalf specR rest)
          | succ d' =>
              simp only [stepMSEP, Option.some.injEq] at hs; subst hs
              rcases hu_pushL30 1 L with ⟨wrL, hhuL, hwrL⟩
              have hvR' : validR (pushR0_two (decR2 d' rest)) = true :=
                validR_pushR0_two (validR_decR2 (show validR ((.R2, d') :: rest) = true by
                  cases rest with | nil => rfl | cons _ _ => exact hvR))
              have hhuR : ∃ rdR wrR pR, HalfUpdate specR ((.R2, d' + 1) :: rest)
                  (pushR0_two (decR2 d' rest)) rdR wrR pR ∧ rdR ≤ 6 ∧ wrR ≤ 2 ∧ (pR = true → 1 ≤ d') := by
                cases d' with
                | zero =>
                    cases rest with
                    | nil =>
                        refine ⟨6, 0, false, ?_, le_refl 6, by omega, fun h => (Bool.false_ne_true h).elim⟩
                        simpa [decR2, pushR0_two, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2] using
                          halfUpdate_caseA specR [(.R2, 1)] [] []
                    | cons g rest2 =>
                        rcases g with ⟨t2, e⟩
                        cases t2 with
                        | R0 =>
                            refine ⟨6, 2, false, ?_, le_refl 6, le_refl 2, fun h => (Bool.false_ne_true h).elim⟩
                            have h := halfUpdate_caseB specR [(.R2, 1)] [] rest2 .R0 e (e + 2) (by decide)
                            have hpeel : decide (e + 2 < e ∧ 2 ≤ e) = false := by
                              simp only [decide_eq_false_iff_not]; omega
                            have hs1 : (e - (e + 2)) * specR.stride .R0 * (specR.word .R0).length = 0 := by simp [specR]
                            have hs2 : (e + 2 - e) * specR.stride .R0 * (specR.word .R0).length = 2 := by simp [specR]
                            rw [hpeel, hs1, hs2] at h
                            simpa [decR2, pushR0_two, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2] using h
                        | R1 =>
                            refine ⟨6, 2, false, ?_, le_refl 6, le_refl 2, fun h => (Bool.false_ne_true h).elim⟩
                            simpa [decR2, pushR0_two, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, fblR_R0] using
                              halfUpdate_caseA specR [(.R2, 1)] [(.R0, 1)] ((.R1, e) :: rest2)
                        | R11 =>
                            refine ⟨6, 2, false, ?_, le_refl 6, le_refl 2, fun h => (Bool.false_ne_true h).elim⟩
                            simpa [decR2, pushR0_two, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, fblR_R0] using
                              halfUpdate_caseA specR [(.R2, 1)] [(.R0, 1)] ((.R11, e) :: rest2)
                        | R2 =>
                            refine ⟨6, 2, false, ?_, le_refl 6, le_refl 2, fun h => (Bool.false_ne_true h).elim⟩
                            simpa [decR2, pushR0_two, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R2, fblR_R0] using
                              halfUpdate_caseA specR [(.R2, 1)] [(.R0, 1)] ((.R2, e) :: rest2)
                | succ k =>
                    refine ⟨6, 2, decide (k < k + 2 ∧ 2 ≤ k + 2), ?_, le_refl 6, le_refl 2, fun _ => by omega⟩
                    have h := halfUpdate_caseB specR [] [(.R0, 1)] rest .R2 (k + 2) k (by decide)
                    have hs1 : (k + 2 - k) * specR.stride .R2 * (specR.word .R2).length = 6 := by simp [specR]
                    have hs2 : (k - (k + 2)) * specR.stride .R2 * (specR.word .R2).length = 0 := by simp [specR]
                    rw [hs1, hs2] at h
                    simpa [decR2, pushR0_two, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0] using h
              rcases hhuR with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hpR_ge⟩
              have hL_sum : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L + 4 =
                  gsEffCushionLen specL (modePfxL .mE1) (pushL30 1 L) +
                    guardedStackBitLen specL (pushL30 1 L) := by
                have he := eff_blL_mSEP_pushL30 1 (by omega) L; rw [effCL_mE1]; omega
              have hbits : pR = true →
                  gsEffCushionLen specL (modePfxL .mSEP) L +
                  gsEffCushionLen specR (modePfxR .mSEP) ((.R2, d' + 1) :: rest) +
                  guardedStackBitLen specL L + guardedStackBitLen specR ((.R2, d' + 1) :: rest) ≤
                  gsEffCushionLen specL (modePfxL .mE1) (pushL30 1 L) +
                  gsEffCushionLen specR (modePfxR .mE1) (pushR0_two (decR2 d' rest)) +
                  guardedStackBitLen specL (pushL30 1 L) +
                  guardedStackBitLen specR (pushR0_two (decR2 d' rest)) := by
                intro hp
                have hd_pos := hpR_ge hp
                cases d' with
                | zero => omega
                | succ k =>
                    dsimp only [decR2, pushR0_two]
                    rw [effCR_mSEP, effCR_mE1]
                    simp only [List.cons_ne_nil, ↓reduceIte, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0, fblR_R2]
                    omega
              have h1 := raw_SEP_110 (encGuardedHalf specL L)
                ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR2 d' rest))
              have h2 := raw_C_11
                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL L)
                ((0 : Fin 2) >> encGuardedHalf specR (decR2 d' rest))
              have hencR : encGuardedHalf specR ((.R2, d' + 1) :: rest) =
                  (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                    ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR2 d' rest)) := by
                rw [encR_R2, lb_pow_110_succ, ← encR_R2, encR_decR2]
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL30 1 hvL, hvR'⟩, 7, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro hp; exact Or.inr ⟨rfl, rfl, hbits hp⟩)
              · intro _
                rw [eval_mSEP, hencR]
                exact gsDir_add (by omega) h1 h2.2
              · rw [eval_mSEP, hencR, eval_mE1, encL_pushL30, encR_pushR0_two, list_pow_one]
                exact ms_add h1 h2.1
      | R0 =>
          match d with
          | 0 =>
              cases rest with
              | nil => simp [stepMSEP] at hs
              | cons g rest2 =>
                  rcases g with ⟨t2, d2⟩
                  cases t2 with
                  | R0 => simp [stepMSEP] at hs
                  | R1 =>
                      simp only [stepMSEP, Option.some.injEq] at hs; subst hs
                      rcases hu_pushL_110 L with ⟨wrL, hhuL, hwrL⟩
                      have hhuR := halfUpdate_caseA specR [(.R0, 0), (.R1, d2)] [] rest2
                      have hL_le : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L ≤
                          gsEffCushionLen specL (modePfxL .mSEP) (pushL_110 L) +
                            guardedStackBitLen specL (pushL_110 L) := by
                        have he := eff_blL_mSEP_pushL_110 L
                        rw [effCL_mSEP (pushL_110 L), if_neg (ne_nil_of_pushL_110 L)]; omega
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL_110 hvL,
                        validR_tail (validR_tail hvR)⟩, 3, ?_, ?_, ?_⟩
                      · exact jblu_mk (by omega) hhuL hhuR
                          (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0, fblR_R1]; omega)
                          (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                          (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                          (by intro _; exact ⟨Or.inr hL_le, rfl⟩)
                          (by intro h; exact (Bool.false_ne_true h).elim)
                          (by intro h; exact (Bool.false_ne_true h).elim)
                      · intro h; simp [modeIsRight] at h
                      · rw [eval_mSEP, eval_mSEP, encR_R0, list_pow_one, encR_R1, encL_pushL_110]
                        exact raw_SEP_010 (encGuardedHalf specL L) (encGuardedHalf specR rest2)
                  | R11 =>
                      simp only [stepMSEP, Option.some.injEq] at hs; subst hs
                      have hnoR1 : ∀ d' r', rest2 ≠ (.R1, d') :: r' := by
                        intro d' r' he; subst he; have ht := validR_tail hvR; simp [validR] at ht
                      have hpr1 : pushR1 rest2 = (.R1, 0) :: rest2 := pushR1_of_ne_R1 hnoR1
                      rcases hu_pushL30_on_110 d2 L with ⟨wrL, hhuL, hwrL⟩
                      have hhuR : HalfUpdate specR ((.R0, 0) :: (.R11, d2) :: rest2)
                          (pushR1 rest2) (1 + 4 * (d2 + 1)) 2 false := by
                        rw [hpr1]
                        simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0, fblR_R11, fblR_R1] using
                          halfUpdate_caseA specR [(.R0, 0), (.R11, d2)] [(.R1, 0)] rest2
                      have hne_out : pushL30 d2 (pushL_110 L) ≠ [] := by
                        cases d2 with
                        | zero => exact ne_nil_of_pushL_110 L
                        | succ k => exact ne_nil_of_pushL30_succ k _
                      have hL_le : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L ≤
                          gsEffCushionLen specL (modePfxL .mSEP) (pushL30 d2 (pushL_110 L)) +
                            guardedStackBitLen specL (pushL30 d2 (pushL_110 L)) := by
                        have he := eff_blL_mSEP_pushL_110 L
                        rw [effCL_mSEP (pushL30 d2 (pushL_110 L)), if_neg hne_out,
                          blL_pushL30, if_neg (ne_nil_of_pushL_110 L)]; omega
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL30 d2 (validL_pushL_110 hvL),
                        validR_pushR1 (validR_tail (validR_tail hvR))⟩, 3 + 4 * d2, ?_, ?_, ?_⟩
                      · exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                          (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                          (by intro _; exact ⟨Or.inr hL_le, rfl⟩)
                          (by intro h; exact (Bool.false_ne_true h).elim)
                          (by intro h; exact (Bool.false_ne_true h).elim)
                      · intro h; simp [modeIsRight] at h
                      · rw [eval_mSEP, eval_mSEP, encR_R0, list_pow_one, encR_R11, lb_pow_1010_succ,
                          encL_pushL30, encL_pushL_110, encR_pushR1]
                        have h1 := raw_SEP_010 (encGuardedHalf specL L)
                          ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 1, 0] : List (Fin 2)) ^ d2) +>
                            encGuardedHalf specR rest2))
                        have hcomm := pow1010_comm_10 d2 (encGuardedHalf specR rest2)
                        have h2 := step_SEP_pow1010_local d2
                          ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL L)
                          ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)
                        rw [hcomm] at h2
                        exact ms_add h1 h2
                  | R2 =>
                      simp only [stepMSEP, Option.some.injEq] at hs; subst hs
                      rcases hu_pushL_10 L with ⟨wrL, hhuL, hwrL⟩
                      rcases hu_R2_pushR0_two [(.R0, 0)] d2 rest2 with ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hpR_ge⟩
                      have hvR' := validR_pushR0_two (validR_decR2 (validR_tail hvR))
                      have hL_sum : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L + 2 =
                          gsEffCushionLen specL (modePfxL .mE1) (pushL_10 L) +
                            guardedStackBitLen specL (pushL_10 L) := by
                        have he := eff_blL_mSEP_pushL_10 L; rw [effCL_mE1]; omega
                      have hbits : pR = true →
                          gsEffCushionLen specL (modePfxL .mSEP) L +
                          gsEffCushionLen specR (modePfxR .mSEP) ((.R0, 0) :: (.R2, d2) :: rest2) +
                          guardedStackBitLen specL L +
                          guardedStackBitLen specR ((.R0, 0) :: (.R2, d2) :: rest2) ≤
                          gsEffCushionLen specL (modePfxL .mE1) (pushL_10 L) +
                          gsEffCushionLen specR (modePfxR .mE1) (pushR0_two (decR2 d2 rest2)) +
                          guardedStackBitLen specL (pushL_10 L) +
                          guardedStackBitLen specR (pushR0_two (decR2 d2 rest2)) := by
                        intro hp
                        have hd_pos := hpR_ge hp
                        cases d2 with
                        | zero => omega
                        | succ k =>
                            dsimp only [decR2, pushR0_two]
                            rw [effCR_mSEP, effCR_mE1]
                            simp only [List.cons_ne_nil, ↓reduceIte, guardedStackBitLen_nil, guardedStackBitLen_cons,
                              fblR_R0, fblR_R2]
                            omega
                      have hraw := raw_SEP_011 (encGuardedHalf specL L)
                        ((0 : Fin 2) >> encGuardedHalf specR (decR2 d2 rest2))
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL_10 hvL, hvR'⟩, 5, ?_, ?_, ?_⟩
                      · exact jblu_mk (by omega) hhuL hhuR
                          (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0] at hrdR; omega) (by omega)
                          (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                          (by intro h; cases h)
                          (by intro h; exact (Bool.false_ne_true h).elim)
                          (by intro hp; exact Or.inr ⟨rfl, rfl, hbits hp⟩)
                      · intro _
                        rw [eval_mSEP, encR_R0, list_pow_one, encR_decR2]
                        exact hraw.2
                      · rw [eval_mSEP, eval_mE1, encR_R0, list_pow_one, encR_decR2,
                          encL_pushL_10, encR_pushR0_two]
                        exact hraw.1
          | 1 =>
              simp only [stepMSEP, Option.some.injEq] at hs; subst hs
              have hne : rest ≠ [] := by intro he; subst he; simp [validR] at hvR
              have hno0 : ∀ d' r', rest ≠ (.R0, d') :: r' := by
                intro d' r' he; subst he; simp [validR] at hvR
              rcases encR_eq_one_cons (validR_tail hvR) hno0 hne with ⟨r', hr'⟩
              rcases hu_pushL_10 L with ⟨wrL, hhuL, hwrL⟩
              have hhuR := halfUpdate_caseA specR [(.R0, 1)] [] rest
              have hL_le : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L ≤
                  gsEffCushionLen specL (modePfxL .mSEP) (pushL_10 L) +
                    guardedStackBitLen specL (pushL_10 L) := by
                have he := eff_blL_mSEP_pushL_10 L
                rw [effCL_mSEP (pushL_10 L), if_neg (ne_nil_of_pushL_10 L)]; omega
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL_10 hvL, validR_tail hvR⟩, 6, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro _; exact ⟨Or.inr hL_le, rfl⟩)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro h; simp [modeIsRight] at h
              · rw [eval_mSEP, eval_mSEP, encR_R0, encL_pushL_10, hr']
                exact raw_SEP_001 (encGuardedHalf specL L) r'
          | d' + 2 =>
              simp only [stepMSEP, Option.some.injEq] at hs; subst hs
              rcases hu_pushL_110 L with ⟨wrL, hhuL, hwrL⟩
              have hvalR : validR (decR0 d' rest) = true := by
                cases d' with
                | zero => exact validR_tail hvR
                | succ _ =>
                    cases rest with
                    | nil => simp [validR] at hvR
                    | cons _ _ => exact hvR
              have hhuR : ∃ pR, HalfUpdate specR ((.R0, d' + 2) :: rest) (decR0 d' rest) 3 0 pR := by
                cases d' with
                | zero =>
                    exact ⟨false, by simpa [decR0, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0] using
                      halfUpdate_caseA specR [(.R0, 2)] [] rest⟩
                | succ k =>
                    have h := halfUpdate_caseB specR [] [] rest .R0 (k + 3) k (by decide)
                    exact ⟨decide (k < k + 3 ∧ 2 ≤ k + 3),
                      by simpa [decR0, guardedStackBitLen_nil, guardedStackBitLen_cons, specR] using h⟩
              rcases hhuR with ⟨pR, hhuR⟩
              have hL_sum : gsEffCushionLen specL (modePfxL .mSEP) L + guardedStackBitLen specL L + 3 =
                  gsEffCushionLen specL (modePfxL .mE1) (pushL_110 L) +
                    guardedStackBitLen specL (pushL_110 L) := by
                have he := eff_blL_mSEP_pushL_110 L; rw [effCL_mE1]; omega
              have hbits : gsEffCushionLen specL (modePfxL .mSEP) L +
                  gsEffCushionLen specR (modePfxR .mSEP) ((.R0, d' + 2) :: rest) +
                  guardedStackBitLen specL L + guardedStackBitLen specR ((.R0, d' + 2) :: rest) ≤
                  gsEffCushionLen specL (modePfxL .mE1) (pushL_110 L) +
                  gsEffCushionLen specR (modePfxR .mE1) (decR0 d' rest) +
                  guardedStackBitLen specL (pushL_110 L) + guardedStackBitLen specR (decR0 d' rest) := by
                cases d' with
                | zero =>
                    have hne_r : rest ≠ [] := by intro he; subst he; simp [validR] at hvR
                    dsimp only [decR0]
                    rw [effCR_mSEP, if_neg (List.cons_ne_nil _ _), effCR_mE1, if_neg hne_r]
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0]; omega
                | succ k =>
                    dsimp only [decR0]
                    rw [effCR_mSEP, if_neg (List.cons_ne_nil _ _),
                      effCR_mE1, if_neg (List.cons_ne_nil _ _)]
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0]; omega
              have hraw := raw_SEP_000 (encGuardedHalf specL L) (encGuardedHalf specR (decR0 d' rest))
              have hencR : encGuardedHalf specR ((.R0, d' + 2) :: rest) =
                  (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decR0 d' rest) := by
                rw [encR_R0, lb_pow_0_succ, lb_pow_0_succ, ← encR_R0, encR_decR0]
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL_110 hvL, hvalR⟩, 4, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR (by omega) (by omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
              · intro _; rw [eval_mSEP, hencR]; exact hraw.2
              · rw [eval_mSEP, hencR, eval_mE1, encL_pushL_110]; exact hraw.1

-- Shared soundness lemma for `stepTailL1_0` (`isF = false` for `mE1`, `isF = true` for `mF1`).
private theorem stepTailL1_0_sound (isF : Bool) (rest2 : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hv_rest2 : validL ((.L1, 0) :: (.L0, 0) :: rest2) = true) (hvR : validR R = true)
    {s' : GuardedStackState StackMode TokL TokR}
    (hs : stepTailL1_0 (if isF then pushR0_one (pushR2 R) else pushR0_one (pushR1 R)) rest2 = some s') :
    let m0 : StackMode := if isF then .mF1 else .mE1
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR false (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL m0) ((.L1, 0) :: (.L0, 0) :: rest2))
        (gsEffCushionLen specR (modePfxR m0) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        ((.L1, 0) :: (.L0, 0) :: rest2) s'.L R s'.R n ∧
      (modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨m0, (.L1, 0) :: (.L0, 0) :: rest2, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨m0, (.L1, 0) :: (.L0, 0) :: rest2, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  set nR := if isF then pushR0_one (pushR2 R) else pushR0_one (pushR1 R)
  have hv_nR : validR nR = true := by
    cases isF with
    | false => exact validR_pushR0_one (validR_pushR1 hvR)
    | true => exact validR_pushR0_one (validR_pushR2 hvR)
  have hne_nR : nR ≠ [] := by
    cases isF with
    | false => exact ne_nil_of_pushR0_one (ne_nil_of_pushR1 R)
    | true => exact ne_nil_of_pushR0_one (ne_nil_of_pushR2 R)
  have hbl_nR : guardedStackBitLen specR nR = guardedStackBitLen specR R + (if isF then 4 else 3) := by
    cases isF with
    | false => simp only [nR, Bool.false_eq_true, ↓reduceIte, blR_pushR0_one (ne_nil_of_pushR1 R), blR_pushR1]
    | true => simp only [nR, ↓reduceIte, blR_pushR0_one (ne_nil_of_pushR2 R), blR_pushR2]
  have hhu_pfx : ∀ (pfx : List (TokR × ℕ)),
      ∃ rd wr, HalfUpdate specR R (pfx ++ nR) rd wr false ∧
        rd ≤ 2 ∧ wr ≤ guardedStackBitLen specR pfx + 5 := by
    intro pfx
    cases isF with
    | false =>
        simp only [nR, Bool.false_eq_true, ↓reduceIte, pushR0_one_pushR1_eq]
        rcases hu_prepend_pushR1 (pfx ++ [(.R0, 0)]) R hvR with ⟨rd, wr, hhu, hrd, hwr⟩
        refine ⟨rd, wr, ?_, hrd, ?_⟩
        · simpa [List.append_assoc] using hhu
        · rw [sbl_append] at hwr; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0] at hwr; omega
    | true =>
        simp only [nR, ↓reduceIte, pushR0_one_pushR2_eq]
        rcases hu_prepend_pushR2 (pfx ++ [(.R0, 0)]) R with ⟨wr, hhu, hwr⟩
        refine ⟨0, wr, ?_, by omega, ?_⟩
        · simpa [List.append_assoc] using hhu
        · rw [sbl_append] at hwr; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R0] at hwr; omega

  have hcr0 : gsEffCushionLen specR (modePfxR (if isF then .mF1 else .mE1)) R ≤
      (if isF then 2 else 1) := by
    cases isF with
    | false => exact effR_le_one_of_zero R
    | true => exact effR_le_two_of_10 R
  have hcl0 : gsEffCushionLen specL (modePfxL (if isF then .mF1 else .mE1))
      ((.L1, 0) :: (.L0, 0) :: rest2) = 1 := by
    cases isF <;> rfl
  have h_nR_pushR1 : pushR1 nR = [(.R1, 0)] ++ nR := by
    cases isF with
    | false => simp only [nR, Bool.false_eq_true, ↓reduceIte, pushR0_one_pushR1_eq]; rfl
    | true => simp only [nR, ↓reduceIte, pushR0_one_pushR2_eq]; rfl
  have h_nR_pushR11 : pushR11 1 nR = [(.R11, 0)] ++ nR := by
    cases isF with
    | false => simp only [nR, Bool.false_eq_true, ↓reduceIte, pushR0_one_pushR1_eq]; rfl
    | true => simp only [nR, ↓reduceIte, pushR0_one_pushR2_eq]; rfl
  have h_raw3 : ∀ (l' : ListBlank (Fin 2)),
      encGuardedHalf specL rest2 = (1 : Fin 2) >> l' →
      multiStep target_tm
        (evalStackCfg ⟨if isF then .mF1 else .mE1, (.L1, 0) :: (.L0, 0) :: rest2, R⟩) 3 =
        some (((1 : Fin 2) >> l') <{{4}} ((0 : Fin 2) >> encGuardedHalf specR nR)) := by
    intro l' hl'
    cases isF with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval_mE1, encL_L1, list_pow_one, encL_L0, list_pow_one]
        change multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
          encGuardedHalf specL rest2) <{{4}} ((0 : Fin 2) >> encGuardedHalf specR R)) 3 = _
        rw [hl']
        have henc : encGuardedHalf specR nR =
            (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R := by
          simp only [nR, Bool.false_eq_true, ↓reduceIte, encR_pushR0_one, encR_pushR1]
        rw [henc]; exact raw_E1_101 l' (encGuardedHalf specR R)
    | true =>
        simp only [↓reduceIte]
        rw [eval_mF1, encL_L1, list_pow_one, encL_L0, list_pow_one]
        change multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
          encGuardedHalf specL rest2) <{{5}}
            ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R)) 3 = _
        rw [hl']
        have henc : encGuardedHalf specR nR =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R := by
          simp only [nR, ↓reduceIte, encR_pushR0_one, encR_pushR2]
        rw [henc]; exact raw_F1_101 l' (encGuardedHalf specR R)
  have hv_r2 := validL_tail (validL_tail hv_rest2)
  cases rest2 with
  | nil => simp [stepTailL1_0] at hs
  | cons f3 rest3 =>
      rcases f3 with ⟨t3, d3⟩
      cases t3 with
      | L0 => simp [stepTailL1_0] at hs
      | L1 =>
          match d3 with
          | 0 =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              rcases hhu_pfx [] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L1, 0)] [] rest3
              refine ⟨(evalValid_iff _).mpr ⟨validL_tail hv_r2, hv_nR⟩, 3, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwrR ⊢; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro _; refine ⟨Or.inr ?_, rfl⟩
                      rw [effCR_mE1, if_neg hne_nR, hbl_nR]
                      cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro h; simp [modeIsRight] at h
              · exact h_raw3 (encGuardedHalf specL rest3) (by rw [encL_L1]; rfl)
          | 1 =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              rcases hhu_pfx [] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L1, 1)] [(.L1, 0)] rest3
              have hvL' : validL ((.L1, 0) :: rest3) = true := by
                cases rest3 with
                | nil => rfl
                | cons g _ =>
                    rcases g with ⟨tg, _⟩
                    cases tg with | L0 => have ht := validL_tail hv_r2; exact ht | L1 => simp [validL] at hv_r2 | L30 => simp [validL] at hv_r2
              refine ⟨(evalValid_iff _).mpr ⟨hvL', hv_nR⟩, 3, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1] at hwrR ⊢; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro _; refine ⟨Or.inr ?_, rfl⟩
                      rw [effCR_mE1, if_neg hne_nR, hbl_nR]
                      cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro h; simp [modeIsRight] at h
              · exact h_raw3 (encGuardedHalf specL ((.L1, 0) :: rest3)) (by rw [encL_L1, encL_L1]; rfl)
          | 2 =>
              cases rest3 with
              | cons _ _ => simp [stepTailL1_0] at hs
              | nil =>
                  simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
                  rcases hhu_pfx [(.R1, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                  rw [← h_nR_pushR1] at hhuR
                  have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L1, 2)] [] []
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR1 hv_nR⟩, 6, ?_, ?_, ?_⟩
                  · exact jblu_mk (by omega) hhuL hhuR
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] at hwrR ⊢; omega)
                      (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                      (by intro _; refine ⟨Or.inr ?_, rfl⟩
                          rw [effCR_mF1, if_neg (ne_nil_of_pushR1 nR), blR_pushR1, hbl_nR]
                          cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                  · intro h; simp [modeIsRight] at h
                  · have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> default)
                      (by rw [encL_L1]; rfl)
                    have h2 := raw_E1_110 default (encGuardedHalf specR nR)
                    rw [zero_cons_default_lb] at h2
                    rw [eval_mF1, encL_nil, encR_pushR1]
                    exact ms_add h1 h2
          | 3 =>
              cases rest3 with
              | nil =>
                  simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
                  rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                  rw [← h_nR_pushR11] at hhuR
                  have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L1, 3)] [] []
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR11 1 hv_nR⟩, 9, ?_, ?_, ?_⟩
                  · exact jblu_mk (by omega) hhuL hhuR
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] at hwrR ⊢; omega)
                      (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                      (by intro _; refine ⟨Or.inr ?_, rfl⟩
                          rw [effCR_mE1, if_neg (ne_nil_of_pushR11_succ 0 nR), blR_pushR11, hbl_nR]
                          cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                  · intro h; simp [modeIsRight] at h
                  · have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default)
                      (by rw [encL_L1]; rfl)
                    have h2 := step_E1_pow1110_grd 1 default (encGuardedHalf specR nR)
                    have hdef : (([1, 1, 1, 0] : List (Fin 2)) ^ 1) +> (default : ListBlank (Fin 2)) =
                        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default := by
                      change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default = _
                      rw [zero_cons_default_lb]
                    rw [hdef] at h2
                    rw [eval_mE1, encL_nil, encR_pushR11]
                    exact ms_add h1 h2
              | cons f4 rest4 =>
                  rcases f4 with ⟨t4, e⟩
                  cases t4 with
                  | L1 | L30 => simp [stepTailL1_0] at hs
                  | L0 =>
                      match e with
                      | 0 =>
                          simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
                          rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                          rw [← h_nR_pushR11] at hhuR
                          have hhuL := halfUpdate_caseA specL
                            [(.L1, 0), (.L0, 0), (.L1, 3), (.L0, 0)] [] rest4
                          refine ⟨(evalValid_iff _).mpr ⟨validL_tail (validL_tail hv_r2),
                            validR_pushR11 1 hv_nR⟩, 9, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] at hwrR ⊢; omega)
                              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                                  rw [effCR_mE1, if_neg (ne_nil_of_pushR11_succ 0 nR), blR_pushR11, hbl_nR]
                                  cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro h; simp [modeIsRight] at h
                          · have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                              (0 : Fin 2) >> encGuardedHalf specL rest4)
                              (by rw [encL_L1, encL_L0]; rfl)
                            have h2 := step_E1_pow1110_grd 1 (encGuardedHalf specL rest4) (encGuardedHalf specR nR)
                            rw [eval_mE1, encR_pushR11]
                            exact ms_add h1 h2
                      | 1 =>
                          simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
                          rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                          rw [← h_nR_pushR11] at hhuR
                          have hhuL := halfUpdate_caseA specL
                            [(.L1, 0), (.L0, 0), (.L1, 3), (.L0, 1)] [(.L0, 0)] rest4
                          have hvL' : validL ((.L0, 0) :: rest4) = true := by
                            have ht := validL_tail hv_r2
                            cases rest4 with
                            | nil => simp [validL] at ht
                            | cons _ _ => exact ht
                          refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR11 1 hv_nR⟩, 9, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0, fblR_R11] at hwrR ⊢; omega)
                              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                                  rw [effCR_mE1, if_neg (ne_nil_of_pushR11_succ 0 nR), blR_pushR11, hbl_nR]
                                  cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro h; simp [modeIsRight] at h
                          · have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                              (0 : Fin 2) >> encGuardedHalf specL ((.L0, 0) :: rest4))
                              (by rw [encL_L1, encL_L0, encL_L0]; rfl)
                            have h2 := step_E1_pow1110_grd 1
                              (encGuardedHalf specL ((.L0, 0) :: rest4)) (encGuardedHalf specR nR)
                            rw [eval_mE1, encR_pushR11]
                            exact ms_add h1 h2
                      | e' + 2 =>
                          simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
                          rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                          rw [← h_nR_pushR11] at hhuR
                          have hvL' : validL ((.L1, 1) :: (.L0, e') :: rest4) = true := by
                            have ht := validL_tail hv_r2
                            cases rest4 with
                            | nil => simp [validL] at ht
                            | cons _ _ => exact ht
                          have hhuL := halfUpdate_caseB specL
                            [(.L1, 0), (.L0, 0), (.L1, 3)] [(.L1, 1)] rest4 .L0 (e' + 2) e' (by decide)
                          have hbits : gsEffCushionLen specL (modePfxL (if isF then .mF1 else .mE1))
                              ((.L1, 0) :: (.L0, 0) :: (.L1, 3) :: (.L0, e' + 2) :: rest4) +
                              gsEffCushionLen specR (modePfxR (if isF then .mF1 else .mE1)) R +
                              guardedStackBitLen specL ((.L1, 0) :: (.L0, 0) :: (.L1, 3) :: (.L0, e' + 2) :: rest4) +
                              guardedStackBitLen specR R ≤
                              gsEffCushionLen specL (modePfxL .mC) ((.L1, 1) :: (.L0, e') :: rest4) +
                              gsEffCushionLen specR (modePfxR .mC) (pushR11 1 nR) +
                              guardedStackBitLen specL ((.L1, 1) :: (.L0, e') :: rest4) +
                              guardedStackBitLen specR (pushR11 1 nR) := by
                            rw [hcl0, effCL_mC, effCR_mC, blR_pushR11, hbl_nR]
                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]
                            cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega
                          have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                              (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ((.L0, e') :: rest4))
                              (by rw [encL_L1, encL_L0, encL_L0, lb_pow_0_succ, lb_pow_0_succ]; rfl)
                          have h2 := step_E1_pow1110_grd 1
                            ((0 : Fin 2) >> encGuardedHalf specL ((.L0, e') :: rest4))
                            (encGuardedHalf specR nR)
                          have h3 := raw_E1_0 (encGuardedHalf specL ((.L0, e') :: rest4))
                            (encGuardedHalf specR (pushR11 1 nR))
                          rw [encR_pushR11] at h3
                          refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR11 1 hv_nR⟩, 13, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]
                                  rw [show specL.stride .L0 = 1 from rfl, show (specL.word .L0).length = 1 from rfl,
                                    Nat.mul_one, Nat.mul_one]; omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] at hwrR
                                  simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]
                                  rw [show specL.stride .L0 = 1 from rfl, show (specL.word .L0).length = 1 from rfl,
                                    Nat.mul_one, Nat.mul_one]; omega)
                              (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                              (by intro h; cases h)
                              (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro _
                            exact gsDir_add (by omega) (ms_add h1 h2) h3.2
                          · rw [eval_mC, encL_L1, encR_pushR11]
                            exact ms_add (ms_add h1 h2) h3.1
          | 4 =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              rw [← h_nR_pushR11] at hhuR
              have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L1, 4)] [] rest3
              have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                encGuardedHalf specL rest3) (by rw [encL_L1]; rfl)
              have h2 := raw_E1_1111 (encGuardedHalf specL rest3) (encGuardedHalf specR nR)
              refine ⟨(evalValid_iff _).mpr ⟨validL_tail hv_r2, validR_pushR11 1 hv_nR⟩, 8, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] at hwrR ⊢; omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; exact gsDir_add (by omega) h1 h2.2
              · rw [eval_mSEP, encR_pushR11]; exact ms_add h1 h2.1
          | 5 =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              rw [← h_nR_pushR11] at hhuR
              have hvL' : validL ((.L1, 0) :: rest3) = true := by
                cases rest3 with
                | nil => rfl
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => have ht := validL_tail hv_r2; exact ht | L1 => simp [validL] at hv_r2 | L30 => simp [validL] at hv_r2
              have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L1, 5)] [(.L1, 0)] rest3
              have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                encGuardedHalf specL ((.L1, 0) :: rest3)) (by rw [encL_L1, encL_L1]; rfl)
              have h2 := raw_E1_1111 (encGuardedHalf specL ((.L1, 0) :: rest3)) (encGuardedHalf specR nR)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR11 1 hv_nR⟩, 8, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblR_R11] at hwrR ⊢; omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; exact gsDir_add (by omega) h1 h2.2
              · rw [eval_mSEP, encR_pushR11]; exact ms_add h1 h2.1
          | 6 =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              rw [← h_nR_pushR11] at hhuR
              have hvL' : validL ((.L1, 1) :: rest3) = true := by
                cases rest3 with
                | nil => rfl
                | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => have ht := validL_tail hv_r2; exact ht | L1 => simp [validL] at hv_r2 | L30 => simp [validL] at hv_r2
              have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L1, 6)] [(.L1, 1)] rest3
              have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                encGuardedHalf specL ((.L1, 1) :: rest3)) (by rw [encL_L1, encL_L1]; rfl)
              have h2 := raw_E1_1111 (encGuardedHalf specL ((.L1, 1) :: rest3)) (encGuardedHalf specR nR)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR11 1 hv_nR⟩, 8, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblR_R11] at hwrR ⊢; omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; exact gsDir_add (by omega) h1 h2.2
              · rw [eval_mSEP, encR_pushR11]; exact ms_add h1 h2.1
          | 7 =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              rw [← h_nR_pushR11] at hhuR
              have hnoL1 : ∀ d r, rest3 ≠ (.L1, d) :: r := by
                intro d r he; subst he; simp [validL] at hv_r2
              have hnoL30 : ∀ d r, rest3 ≠ (.L30, d) :: r := by
                intro d r he; subst he; simp [validL] at hv_r2
              rcases hu_pfx_pushL1_3 [(.L1, 0), (.L0, 0), (.L1, 7)]
                (validL_tail hv_r2) hnoL1 hnoL30 with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
              have hbits : gsEffCushionLen specL (modePfxL (if isF then .mF1 else .mE1))
                  ((.L1, 0) :: (.L0, 0) :: (.L1, 7) :: rest3) +
                  gsEffCushionLen specR (modePfxR (if isF then .mF1 else .mE1)) R +
                  guardedStackBitLen specL ((.L1, 0) :: (.L0, 0) :: (.L1, 7) :: rest3) +
                  guardedStackBitLen specR R ≤
                  gsEffCushionLen specL (modePfxL .mSEP) (pushL1_3 rest3) +
                  gsEffCushionLen specR (modePfxR .mSEP) (pushR11 1 nR) +
                  guardedStackBitLen specL (pushL1_3 rest3) +
                  guardedStackBitLen specR (pushR11 1 nR) := by
                rw [hcl0, effCL_mSEP, if_neg (ne_nil_of_pushL1_3 rest3),
                  effCR_mSEP, if_neg (ne_nil_of_pushR11_succ 0 nR),
                  blL_pushL1_3 (validL_tail hv_r2), blR_pushR11, hbl_nR]
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]
                cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega
              have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                encGuardedHalf specL (pushL1_3 rest3))
                (by rw [encL_L1, encL_pushL1_3]; rfl)
              have h2 := raw_E1_1111 (encGuardedHalf specL (pushL1_3 rest3)) (encGuardedHalf specR nR)
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_3 (validL_tail hv_r2),
                validR_pushR11 1 hv_nR⟩, 8, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] at hrdL; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] at hwrR; omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; exact gsDir_add (by omega) h1 h2.2
              · rw [eval_mSEP, encR_pushR11]; exact ms_add h1 h2.1
          | k + 8 =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              rcases hhu_pfx [(.R11, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              rw [← h_nR_pushR11] at hhuR
              have hvL' : validL ((.L1, k + 3) :: rest3) = true := by
                cases rest3 with
                | nil => rfl
                | cons g _ =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | L0 =>
                        have ht := validL_tail hv_r2
                        change ((k + 3 != 2) && validL _) = true
                        have hne : (k + 3 != 2) = true := by simp only [bne_iff_ne, ne_eq]; omega
                        rw [hne, Bool.true_and]; exact ht
                    | L1 => simp [validL] at hv_r2
                    | L30 => simp [validL] at hv_r2
              have hhuL := halfUpdate_caseB specL [(.L1, 0), (.L0, 0)] [] rest3 .L1 (k + 8) (k + 3) (by decide)
              have hbits : gsEffCushionLen specL (modePfxL (if isF then .mF1 else .mE1))
                  ((.L1, 0) :: (.L0, 0) :: (.L1, k + 8) :: rest3) +
                  gsEffCushionLen specR (modePfxR (if isF then .mF1 else .mE1)) R +
                  guardedStackBitLen specL ((.L1, 0) :: (.L0, 0) :: (.L1, k + 8) :: rest3) +
                  guardedStackBitLen specR R ≤
                  gsEffCushionLen specL (modePfxL .mSEP) ((.L1, k + 3) :: rest3) +
                  gsEffCushionLen specR (modePfxR .mSEP) (pushR11 1 nR) +
                  guardedStackBitLen specL ((.L1, k + 3) :: rest3) +
                  guardedStackBitLen specR (pushR11 1 nR) := by
                rw [hcl0, effCL_mSEP, effCR_mSEP, if_neg (List.cons_ne_nil _ _),
                  if_neg (ne_nil_of_pushR11_succ 0 nR), blR_pushR11, hbl_nR]
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]
                cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega
              have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                encGuardedHalf specL ((.L1, k + 3) :: rest3))
                (by rw [encL_L1, encL_L1, lb_pow_1_succ, lb_pow_1_succ,
                  lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ])
              have h2 := raw_E1_1111 (encGuardedHalf specL ((.L1, k + 3) :: rest3)) (encGuardedHalf specR nR)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR11 1 hv_nR⟩, 8, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]
                      rw [show specL.stride .L1 = 1 from rfl, show (specL.word .L1).length = 1 from rfl,
                        Nat.mul_one, Nat.mul_one]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11] at hwrR
                      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]
                      rw [show specL.stride .L1 = 1 from rfl, show (specL.word .L1).length = 1 from rfl,
                        Nat.mul_one, Nat.mul_one]; omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; exact gsDir_add (by omega) h1 h2.2
              · rw [eval_mSEP, encR_pushR11]; exact ms_add h1 h2.1
      | L30 =>
          cases d3 with
          | zero =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              rcases hhu_pfx [(.R1, 0)] with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              rw [← h_nR_pushR1] at hhuR
              have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L30, 0)] [] rest3
              have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                encGuardedHalf specL rest3) (by rw [encL_L30]; rfl)
              have h2 := raw_E1_110 (encGuardedHalf specL rest3) (encGuardedHalf specR nR)
              refine ⟨(evalValid_iff _).mpr ⟨validL_tail hv_r2, validR_pushR1 hv_nR⟩, 6, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] at hwrR ⊢; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro _; refine ⟨Or.inr ?_, rfl⟩
                      rw [effCR_mF1, if_neg (ne_nil_of_pushR1 nR), blR_pushR1, hbl_nR]
                      cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro h; simp [modeIsRight] at h
              · rw [eval_mF1, encR_pushR1]; exact ms_add h1 h2
          | succ d3' =>
              simp only [stepTailL1_0, Option.some.injEq] at hs; subst hs
              let pfxR : List (TokR × ℕ) :=
                match d3' with
                | 0 => [(.R1, 0), (.R2, 0), (.R1, 0)]
                | m + 1 => [(.R1, 0), (.R11, m), (.R2, 0), (.R1, 0)]
              have hpfxEq : pushR11 d3' (pushR1 (pushR2 (pushR1 nR))) = pfxR ++ nR := by
                rw [h_nR_pushR1]
                cases d3' with
                | zero => rfl
                | succ m => rfl
              have hlen_pfx : guardedStackBitLen specR pfxR = 4 * d3' + 7 := by
                cases d3' with
                | zero => simp only [pfxR, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R2]
                | succ m => simp only [pfxR, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11, fblR_R2]; omega
              rcases hhu_pfx pfxR with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              rw [← hpfxEq] at hhuR
              have hhuL := halfUpdate_caseA specL [(.L1, 0), (.L0, 0), (.L30, d3' + 1)] [] rest3
              have h1 := h_raw3 ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                ((([1, 1, 1, 0] : List (Fin 2)) ^ (d3' + 1)) +> encGuardedHalf specL rest3))
                (by rw [encL_L30, lb_pow_1110_succ])
              have h2 := raw_E1_110
                ((([1, 1, 1, 0] : List (Fin 2)) ^ (d3' + 1)) +> encGuardedHalf specL rest3)
                (encGuardedHalf specR nR)
              have h3 := raw_F1_1110
                ((([1, 1, 1, 0] : List (Fin 2)) ^ d3') +> encGuardedHalf specL rest3)
                (encGuardedHalf specR (pushR1 nR))
              rw [encR_pushR1] at h3
              have h4 := step_E1_pow1110_grd d3' (encGuardedHalf specL rest3)
                (encGuardedHalf specR (pushR1 (pushR2 (pushR1 nR))))
              rw [encR_pushR1, encR_pushR2, encR_pushR1] at h4
              have hne_out : pushR11 d3' (pushR1 (pushR2 (pushR1 nR))) ≠ [] := by
                cases d3' with
                | zero => exact ne_nil_of_pushR1 _
                | succ m => exact ne_nil_of_pushR11_succ m _
              refine ⟨(evalValid_iff _).mpr ⟨validL_tail hv_r2,
                validR_pushR11 d3' (validR_pushR1 (validR_pushR2 (validR_pushR1 hv_nR)))⟩,
                6 + 6 * (d3' + 1), ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30]; omega)
                  (by rw [hlen_pfx] at hwrR; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro _; refine ⟨Or.inr ?_, rfl⟩
                      rw [effCR_mE1, if_neg hne_out, blR_pushR11, blR_pushR1, blR_pushR2, blR_pushR1, hbl_nR]
                      cases isF with | false => simp only [Bool.false_eq_true, ↓reduceIte] at hcr0 ⊢; omega | true => simp only [↓reduceIte] at hcr0 ⊢; omega)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro h; simp [modeIsRight] at h
              · rw [eval_mE1, encR_pushR11, encR_pushR1, encR_pushR2, encR_pushR1]
                have h23 : multiStep target_tm
                    (((0 : Fin 2) >> ((([1, 1, 1, 0] : List (Fin 2)) ^ (d3' + 1)) +> encGuardedHalf specL rest3))
                      <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR nR)) 6 =
                    some (((1 : Fin 2) >> ((([1, 1, 1, 0] : List (Fin 2)) ^ d3') +> encGuardedHalf specL rest3))
                      <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                        (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR nR)) := by
                  rw [lb_pow_1110_succ]; exact h3
                rw [show 6 + 6 * (d3' + 1) = (3 + 3 + 6) + 6 * d3' by omega]
                exact ms_add (ms_add (ms_add h1 h2) h23) h4

private theorem step_mE1_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GuardedStackState StackMode TokL TokR}
    (hs : stepME1 L R = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR false (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mE1) L)
        (gsEffCushionLen specR (modePfxR .mE1) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg ⟨.mE1, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mE1, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases L with
  | nil =>
      simp only [stepME1, Option.some.injEq] at hs; subst hs
      have hraw := raw_E1_0 default (encGuardedHalf specR R)
      rw [zero_cons_default_lb] at hraw
      refine ⟨(evalValid_iff _).mpr ⟨rfl, hvR⟩, 4, ?_, ?_, ?_⟩
      · exact jblu_mk (by omega)
          (halfUpdate_caseA specL [] [(.L1, 1)] []) (halfUpdate_refl specR R)
          (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega) (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
          (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
          (by intro h; cases h)
          (by intro h; exact (Bool.false_ne_true h).elim)
          (by intro h; exact (Bool.false_ne_true h).elim)
      · intro _; rw [eval_mE1, encL_nil]; exact hraw.2
      · rw [eval_mE1, encL_nil, eval_mC, encL_L1]; exact hraw.1
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [stepME1, Option.some.injEq] at hs; subst hs
          rcases hu_L0_pushL1_2 hvL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
          have hbl : guardedStackBitLen specL (pushL1_2 (decL0 d rest)) =
              guardedStackBitLen specL ((.L0, d) :: rest) + 1 := by
            rw [blL_pushL1_2 (validL_decL0 hvL), blL_decL0]
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0]; omega
          have hraw := raw_E1_0 (encGuardedHalf specL (decL0 d rest)) (encGuardedHalf specR R)
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_2 (validL_decL0 hvL), hvR⟩, 4, ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) hhuL (halfUpdate_refl specR R) (by omega) (by omega)
              (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
              (by intro h; cases h)
              (by intro _; exact Or.inl (by rw [effCL_mE1, effCL_mC, hbl]; omega))
              (by intro h; exact (Bool.false_ne_true h).elim)
          · intro _; rw [eval_mE1, encL_decL0]; exact hraw.2
          · rw [eval_mE1, encL_decL0, eval_mC, encL_pushL1_2]; exact hraw.1
      | L30 =>
          simp only [stepME1, Option.some.injEq] at hs; subst hs
          rcases hu_pushR11 (d + 1) R with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
          have hhuL := halfUpdate_caseA specL [(.L30, d)] [] rest
          have hcr0 := effCR_mE1_le R
          refine ⟨(evalValid_iff _).mpr ⟨validL_tail hvL, validR_pushR11 (d + 1) hvR⟩,
            6 * (d + 1), ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) hhuL hhuR
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30]; omega)
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                  rw [effCR_mE1 (pushR11 (d + 1) R), if_neg (ne_nil_of_pushR11_succ d R), blR_pushR11]
                  omega)
              (by intro h; exact (Bool.false_ne_true h).elim)
              (by intro h; exact (Bool.false_ne_true h).elim)
          · intro h; simp [modeIsRight] at h
          · rw [eval_mE1, eval_mE1, encL_L30, encR_pushR11]
            exact step_E1_pow1110_grd (d + 1) (encGuardedHalf specL rest) (encGuardedHalf specR R)
      | L1 =>
          match d with
          | 0 =>
              cases rest with
              | nil => simp [stepME1] at hs
              | cons g rest2 =>
                  rcases g with ⟨t2, d2⟩
                  cases t2 with
                  | L1 | L30 => simp [stepME1] at hs
                  | L0 =>
                      cases d2 with
                      | succ _ => simp [stepME1] at hs
                      | zero =>
                          exact stepTailL1_0_sound false rest2 R hvL hvR hs
          | 1 =>
              cases rest with
              | nil =>
                  simp only [stepME1, Option.some.injEq] at hs; subst hs
                  rcases hu_prepend_pushR1 [] R hvR with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                  have hhuL := halfUpdate_caseA specL [(.L1, 1)] [] []
                  have hcr0 := effCR_mE1_le R
                  have hraw := raw_E1_110 default (encGuardedHalf specR R)
                  rw [zero_cons_default_lb] at hraw
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR1 hvR⟩, 3, ?_, ?_, ?_⟩
                  · exact jblu_mk (by omega) hhuL hhuR
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwrR ⊢; omega)
                      (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                      (by intro _; refine ⟨Or.inr ?_, rfl⟩
                          rw [effCR_mF1, if_neg (ne_nil_of_pushR1 R), blR_pushR1]
                          omega)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                  · intro h; simp [modeIsRight] at h
                  · rw [eval_mE1, eval_mF1, encL_L1, encL_nil, encR_pushR1]; exact hraw
              | cons g rest2 =>
                  rcases g with ⟨t2, d2⟩
                  cases t2 with
                  | L1 | L30 => simp [stepME1] at hs
                  | L0 =>
                      match d2 with
                      | 0 =>
                          simp only [stepME1, Option.some.injEq] at hs; subst hs
                          rcases hu_prepend_pushR1 [] R hvR with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                          have hhuL := halfUpdate_caseA specL [(.L1, 1), (.L0, 0)] [] rest2
                          have hcr0 := effCR_mE1_le R
                          refine ⟨(evalValid_iff _).mpr ⟨validL_tail (validL_tail hvL), validR_pushR1 hvR⟩,
                            3, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwrR ⊢; omega)
                              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                                  rw [effCR_mF1, if_neg (ne_nil_of_pushR1 R), blR_pushR1]
                                  omega)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro h; simp [modeIsRight] at h
                          · rw [eval_mE1, eval_mF1, encL_L1, encL_L0, encR_pushR1]
                            exact raw_E1_110 (encGuardedHalf specL rest2) (encGuardedHalf specR R)
                      | 1 =>
                          simp only [stepME1, Option.some.injEq] at hs; subst hs
                          rcases hu_prepend_pushR1 [] R hvR with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                          have hhuL := halfUpdate_caseA specL [(.L1, 1), (.L0, 1)] [(.L0, 0)] rest2
                          have hvL' : validL ((.L0, 0) :: rest2) = true := by
                            have ht := validL_tail hvL
                            cases rest2 with | nil => simp [validL] at ht | cons _ _ => exact ht
                          have hcr0 := effCR_mE1_le R
                          refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR1 hvR⟩, 3, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0] at hwrR ⊢; omega)
                              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                                  rw [effCR_mF1, if_neg (ne_nil_of_pushR1 R), blR_pushR1]
                                  omega)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro h; simp [modeIsRight] at h
                          · rw [eval_mE1, eval_mF1, encL_L1, encL_L0, encL_L0, encR_pushR1]
                            have he := raw_E1_110 (encGuardedHalf specL ((.L0, 0) :: rest2)) (encGuardedHalf specR R)
                            rw [encL_L0] at he; exact he
                      | d2' + 2 =>
                          simp only [stepME1, Option.some.injEq] at hs; subst hs
                          rcases hu_prepend_pushR1 [] R hvR with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                          have hvt : validL ((.L0, d2') :: rest2) = true := by
                            have ht := validL_tail hvL
                            cases rest2 with | nil => simp [validL] at ht | cons _ _ => exact ht
                          have hhuL : ∃ rdL wrL pL, HalfUpdate specL ((.L1, 1) :: (.L0, d2' + 2) :: rest2)
                              (pushL1_3 ((.L0, d2') :: rest2)) rdL wrL pL ∧ rdL ≤ 5 ∧ wrL ≤ 4 := by
                            cases d2' with
                            | zero =>
                                cases rest2 with
                                | nil => simp [validL] at hvt
                                | cons h rest3 =>
                                    rcases h with ⟨th, dh⟩
                                    cases th with
                                    | L0 => simp [validL] at hvt
                                    | L30 =>
                                        refine ⟨5, 4, false, ?_, le_refl 5, le_refl 4⟩
                                        have hh := halfUpdate_caseB specL [(.L1, 1), (.L0, 2)] [] rest3 .L30 dh (dh + 1) (by decide)
                                        have hpeel : decide (dh + 1 < dh ∧ 2 ≤ dh) = false := by
                                          simp only [decide_eq_false_iff_not]; omega
                                        have hs1 : (dh - (dh + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul, Nat.zero_mul]
                                        have hs2 : (dh + 1 - dh) * specL.stride .L30 * (specL.word .L30).length = 4 := by rw [show dh + 1 - dh = 1 by omega]; rfl
                                        rw [hpeel, hs1, hs2] at hh
                                        simpa [pushL1_3, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using hh
                                    | L1 =>
                                        refine ⟨5, 4, false, ?_, le_refl 5, le_refl 4⟩
                                        simpa [pushL1_3, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30] using
                                          halfUpdate_caseA specL [(.L1, 1), (.L0, 2)] [(.L30, 0)] ((.L1, dh) :: rest3)
                            | succ e' =>
                                refine ⟨5, 4, decide (e' < e' + 3 ∧ 2 ≤ e' + 3), ?_, le_refl 5, le_refl 4⟩
                                have hh := halfUpdate_caseB specL [(.L1, 1)] [(.L30, 0)] rest2 .L0 (e' + 3) e' (by decide)
                                have hs1 : (e' + 3 - e') * specL.stride .L0 * (specL.word .L0).length = 3 := by rw [show e' + 3 - e' = 3 by omega]; rfl
                                have hs2 : (e' - (e' + 3)) * specL.stride .L0 * (specL.word .L0).length = 0 := by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul, Nat.zero_mul]
                                rw [hs1, hs2] at hh
                                simpa [pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L30] using hh
                          rcases hhuL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
                          have hcr0 := effCR_mE1_le R
                          have hbits : gsEffCushionLen specL (modePfxL .mE1) ((.L1, 1) :: (.L0, d2' + 2) :: rest2) +
                              gsEffCushionLen specR (modePfxR .mE1) R +
                              guardedStackBitLen specL ((.L1, 1) :: (.L0, d2' + 2) :: rest2) +
                              guardedStackBitLen specR R ≤
                              gsEffCushionLen specL (modePfxL .mC) (pushL1_3 ((.L0, d2') :: rest2)) +
                              gsEffCushionLen specR (modePfxR .mC) (pushR1 R) +
                              guardedStackBitLen specL (pushL1_3 ((.L0, d2') :: rest2)) +
                              guardedStackBitLen specR (pushR1 R) := by
                            rw [effCL_mE1, effCL_mC, effCR_mC, blL_pushL1_3 hvt, blR_pushR1]
                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]
                            omega
                          have h1 := raw_E1_110 ((0 : Fin 2) >> encGuardedHalf specL ((.L0, d2') :: rest2))
                            (encGuardedHalf specR R)
                          have h2 := raw_F1_0 (encGuardedHalf specL ((.L0, d2') :: rest2))
                            (encGuardedHalf specR (pushR1 R))
                          rw [encR_pushR1] at h2
                          have hL_enc : encGuardedHalf specL ((.L1, 1) :: (.L0, d2' + 2) :: rest2) =
                              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                                encGuardedHalf specL ((.L0, d2') :: rest2) := by
                            rw [encL_L1, encL_L0, encL_L0, lb_pow_0_succ, lb_pow_0_succ]; rfl
                          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_3 hvt, validR_pushR1 hvR⟩,
                            8, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR (by omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwrR; omega)
                              (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                              (by intro h; cases h)
                              (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro _; rw [eval_mE1, hL_enc]; exact gsDir_add (by omega) h1 h2.2
                          · rw [eval_mE1, hL_enc, eval_mC, encL_pushL1_3, encR_pushR1]
                            exact ms_add h1 h2.1
          | 2 =>
              cases rest with
              | cons _ _ => simp [stepME1] at hs
              | nil =>
                  simp only [stepME1, Option.some.injEq] at hs; subst hs
                  rcases hu_pushR11 1 R with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
                  have hhuL := halfUpdate_caseA specL [(.L1, 2)] [] []
                  have hcr0 := effCR_mE1_le R
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR11 1 hvR⟩, 6, ?_, ?_, ?_⟩
                  · exact jblu_mk (by omega) hhuL hhuR
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                      (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                      (by intro _; refine ⟨Or.inr ?_, rfl⟩
                          rw [effCR_mE1 (pushR11 1 R), if_neg (ne_nil_of_pushR11_succ 0 R), blR_pushR11]
                          omega)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                  · intro h; simp [modeIsRight] at h
                  · have h2 := step_E1_pow1110_grd 1 default (encGuardedHalf specR R)
                    have hdef : (([1, 1, 1, 0] : List (Fin 2)) ^ 1) +> (default : ListBlank (Fin 2)) =
                        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default := by
                      change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> default = _
                      rw [zero_cons_default_lb]
                    rw [eval_mE1, eval_mE1, encL_L1, encL_nil, encR_pushR11]
                    rw [hdef] at h2; exact h2
          | 3 =>
              simp only [stepME1, Option.some.injEq] at hs; subst hs
              rcases hu_pushR11 1 R with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              have hhuL := halfUpdate_caseA specL [(.L1, 3)] [] rest
              have hraw := raw_E1_1111 (encGuardedHalf specL rest) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨validL_tail hvL, validR_pushR11 1 hvR⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; rw [eval_mE1, encL_L1]; exact hraw.2
              · rw [eval_mE1, eval_mSEP, encL_L1, encR_pushR11]; exact hraw.1
          | 4 =>
              simp only [stepME1, Option.some.injEq] at hs; subst hs
              rcases hu_pushR11 1 R with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              have hvL' : validL ((.L1, 0) :: rest) = true := by
                cases rest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => have ht := validL_tail hvL; exact ht | L1 => simp [validL] at hvL | L30 => simp [validL] at hvL
              have hhuL := halfUpdate_caseA specL [(.L1, 4)] [(.L1, 0)] rest
              have hraw := raw_E1_1111 (encGuardedHalf specL ((.L1, 0) :: rest)) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR11 1 hvR⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; rw [eval_mE1, encL_L1]; have h2 := hraw.2; rw [encL_L1] at h2; exact h2
              · rw [eval_mE1, eval_mSEP, encL_L1, encL_L1, encR_pushR11]
                have h1 := hraw.1; rw [encL_L1] at h1; exact h1
          | 5 =>
              simp only [stepME1, Option.some.injEq] at hs; subst hs
              rcases hu_pushR11 1 R with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              have hvL' : validL ((.L1, 1) :: rest) = true := by
                cases rest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => have ht := validL_tail hvL; exact ht | L1 => simp [validL] at hvL | L30 => simp [validL] at hvL
              have hhuL := halfUpdate_caseA specL [(.L1, 5)] [(.L1, 1)] rest
              have hraw := raw_E1_1111 (encGuardedHalf specL ((.L1, 1) :: rest)) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR11 1 hvR⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; rw [eval_mE1, encL_L1]; have h2 := hraw.2; rw [encL_L1] at h2; exact h2
              · rw [eval_mE1, eval_mSEP, encL_L1, encL_L1, encR_pushR11]
                have h1 := hraw.1; rw [encL_L1] at h1; exact h1
          | 6 =>
              simp only [stepME1, Option.some.injEq] at hs; subst hs
              rcases hu_pushR11 1 R with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              have hnoL1 : ∀ d' r', rest ≠ (.L1, d') :: r' := by
                intro d' r' he; subst he; simp [validL] at hvL
              have hnoL30 : ∀ d' r', rest ≠ (.L30, d') :: r' := by
                intro d' r' he; subst he; simp [validL] at hvL
              rcases hu_pfx_pushL1_3 [(.L1, 6)] (validL_tail hvL) hnoL1 hnoL30 with
                ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
              have hcr0 := effCR_mE1_le R
              have hbits : gsEffCushionLen specL (modePfxL .mE1) ((.L1, 6) :: rest) +
                  gsEffCushionLen specR (modePfxR .mE1) R +
                  guardedStackBitLen specL ((.L1, 6) :: rest) + guardedStackBitLen specR R ≤
                  gsEffCushionLen specL (modePfxL .mSEP) (pushL1_3 rest) +
                  gsEffCushionLen specR (modePfxR .mSEP) (pushR11 1 R) +
                  guardedStackBitLen specL (pushL1_3 rest) +
                  guardedStackBitLen specR (pushR11 1 R) := by
                rw [effCL_mE1, effCL_mSEP, if_neg (ne_nil_of_pushL1_3 rest),
                  effCR_mSEP, if_neg (ne_nil_of_pushR11_succ 0 R),
                  blL_pushL1_3 (validL_tail hvL), blR_pushR11]
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega
              have hraw := raw_E1_1111 (encGuardedHalf specL (pushL1_3 rest)) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_3 (validL_tail hvL),
                validR_pushR11 1 hvR⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1] at hrdL; omega) (by omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; rw [eval_mE1, encL_L1]; have h2 := hraw.2; rw [encL_pushL1_3] at h2; exact h2
              · rw [eval_mE1, eval_mSEP, encL_L1, encR_pushR11, encL_pushL1_3]
                have h1 := hraw.1; rw [encL_pushL1_3] at h1; exact h1
          | k + 7 =>
              simp only [stepME1, Option.some.injEq] at hs; subst hs
              rcases hu_pushR11 1 R with ⟨rdR, wrR, hhuR, hrdR, hwrR⟩
              have hvL' : validL ((.L1, k + 3) :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons g _ =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | L0 =>
                        have ht := validL_tail hvL
                        change ((k + 3 != 2) && validL _) = true
                        have hne : (k + 3 != 2) = true := by simp only [bne_iff_ne, ne_eq]; omega
                        rw [hne, Bool.true_and]; exact ht
                    | L1 => simp [validL] at hvL
                    | L30 => simp [validL] at hvL
              have hhuL := halfUpdate_caseB specL [] [] rest .L1 (k + 7) (k + 3) (by decide)
              have hcr0 := effCR_mE1_le R
              have hbits : gsEffCushionLen specL (modePfxL .mE1) ((.L1, k + 7) :: rest) +
                  gsEffCushionLen specR (modePfxR .mE1) R +
                  guardedStackBitLen specL ((.L1, k + 7) :: rest) + guardedStackBitLen specR R ≤
                  gsEffCushionLen specL (modePfxL .mSEP) ((.L1, k + 3) :: rest) +
                  gsEffCushionLen specR (modePfxR .mSEP) (pushR11 1 R) +
                  guardedStackBitLen specL ((.L1, k + 3) :: rest) +
                  guardedStackBitLen specR (pushR11 1 R) := by
                rw [effCL_mE1, effCL_mSEP, if_neg (List.cons_ne_nil _ _),
                  effCR_mSEP, if_neg (ne_nil_of_pushR11_succ 0 R), blR_pushR11]
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega
              have hraw := raw_E1_1111 (encGuardedHalf specL ((.L1, k + 3) :: rest)) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR11 1 hvR⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]
                      rw [show specL.stride .L1 = 1 from rfl, show (specL.word .L1).length = 1 from rfl,
                        Nat.mul_one, Nat.mul_one]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]
                      rw [show specL.stride .L1 = 1 from rfl, show (specL.word .L1).length = 1 from rfl,
                        Nat.mul_one, Nat.mul_one]; omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _
                rw [eval_mE1, encL_L1, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, ← encL_L1]
                exact hraw.2
              · rw [eval_mE1, eval_mSEP, encR_pushR11,
                  encL_L1, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, ← encL_L1]
                exact hraw.1

private theorem step_mF1_sound (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (hvL : validL L = true) (hvR : validR R = true)
    {s' : GuardedStackState StackMode TokL TokR}
    (hs : stepMF1 L R = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR false (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mF1) L)
        (gsEffCushionLen specR (modePfxR .mF1) R)
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L)
        (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        L s'.L R s'.R n ∧
      (modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg ⟨.mF1, L, R⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mF1, L, R⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases L with
  | nil =>
      simp only [stepMF1, Option.some.injEq] at hs; subst hs
      have hraw := raw_F1_0 default (encGuardedHalf specR R)
      rw [zero_cons_default_lb] at hraw
      refine ⟨(evalValid_iff _).mpr ⟨rfl, hvR⟩, 5, ?_, ?_, ?_⟩
      · exact jblu_mk (by omega)
          (halfUpdate_caseA specL [] [(.L1, 2)] []) (halfUpdate_refl specR R)
          (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega) (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
          (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
          (by intro h; cases h)
          (by intro h; exact (Bool.false_ne_true h).elim)
          (by intro h; exact (Bool.false_ne_true h).elim)
      · intro _; rw [eval_mF1, encL_nil]; exact hraw.2
      · rw [eval_mF1, encL_nil, eval_mC, encL_L1]; exact hraw.1
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [stepMF1, Option.some.injEq] at hs; subst hs
          rcases hu_L0_pushL1_3 hvL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
          have hbl : guardedStackBitLen specL (pushL1_3 (decL0 d rest)) =
              guardedStackBitLen specL ((.L0, d) :: rest) + 2 := by
            rw [blL_pushL1_3 (validL_decL0 hvL), blL_decL0]
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0]; omega
          have hraw := raw_F1_0 (encGuardedHalf specL (decL0 d rest)) (encGuardedHalf specR R)
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_3 (validL_decL0 hvL), hvR⟩, 5, ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) hhuL (halfUpdate_refl specR R) (by omega) (by omega)
              (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
              (by intro h; cases h)
              (by intro _; exact Or.inl (by
                rw [effCL_mF1, effCL_mC, if_neg (List.cons_ne_nil _ _), hbl]; omega))
              (by intro h; exact (Bool.false_ne_true h).elim)
          · intro _; rw [eval_mF1, encL_decL0]; exact hraw.2
          · rw [eval_mF1, encL_decL0, eval_mC, encL_pushL1_3]; exact hraw.1
      | L30 =>
          simp only [stepMF1, Option.some.injEq] at hs; subst hs
          let pfxR : List (TokR × ℕ) :=
            match d with | 0 => [(.R1, 0)] | m + 1 => [(.R1, 0), (.R11, m)]
          have hpfxEq : pushR11 d (pushR1 (pushR2 R)) = pfxR ++ pushR2 R := by
            have h1 : pushR1 (pushR2 R) = (.R1, 0) :: pushR2 R := by
              cases R with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
            rw [h1]
            cases d with
            | zero => rfl
            | succ m => exact pushR11_eq_pfx_cons_R1 (m + 1) R
          have hlen_pfx : guardedStackBitLen specR pfxR = 4 * d + 2 := by
            cases d with
            | zero => simp only [pfxR, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1]
            | succ m => simp only [pfxR, guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1, fblR_R11]; omega
          rcases hu_prepend_pushR2 pfxR R with ⟨wrR, hhuR, hwrR⟩
          rw [← hpfxEq] at hhuR
          have hhuL := halfUpdate_caseA specL [(.L30, d)] [] rest
          have hcr0 := effCR_mF1_le R
          have hne_out : pushR11 d (pushR1 (pushR2 R)) ≠ [] := by
            cases d with
            | zero => exact ne_nil_of_pushR1 _
            | succ m => exact ne_nil_of_pushR11_succ m _
          have h1 := raw_F1_1110 ((([1, 1, 1, 0] : List (Fin 2)) ^ d) +> encGuardedHalf specL rest)
            (encGuardedHalf specR R)
          have h2 := step_E1_pow1110_grd d (encGuardedHalf specL rest)
            (encGuardedHalf specR (pushR1 (pushR2 R)))
          rw [encR_pushR1, encR_pushR2] at h2
          refine ⟨(evalValid_iff _).mpr ⟨validL_tail hvL,
            validR_pushR11 d (validR_pushR1 (validR_pushR2 hvR))⟩, 6 * (d + 1), ?_, ?_, ?_⟩
          · exact jblu_mk (by omega) hhuL hhuR
              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L30]; omega)
              (by rw [hlen_pfx] at hwrR; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                  rw [effCR_mE1, if_neg hne_out, blR_pushR11, blR_pushR1, blR_pushR2]
                  omega)
              (by intro h; exact (Bool.false_ne_true h).elim)
              (by intro h; exact (Bool.false_ne_true h).elim)
          · intro h; simp [modeIsRight] at h
          · rw [eval_mF1, eval_mE1, encL_L30, lb_pow_1110_succ,
              encR_pushR11, encR_pushR1, encR_pushR2,
              show 6 * (d + 1) = 6 + 6 * d by omega]
            exact ms_add h1 h2
      | L1 =>
          match d with
          | 0 =>
              cases rest with
              | nil => simp [stepMF1] at hs
              | cons g rest2 =>
                  rcases g with ⟨t2, d2⟩
                  cases t2 with
                  | L1 | L30 => simp [stepMF1] at hs
                  | L0 =>
                      cases d2 with
                      | succ _ => simp [stepMF1] at hs
                      | zero => exact stepTailL1_0_sound true rest2 R hvL hvR hs
          | 1 =>
              cases rest with
              | nil =>
                  simp only [stepMF1, Option.some.injEq] at hs; subst hs
                  rcases hu_prepend_pushR2 [] R with ⟨wrR, hhuR, hwrR⟩
                  have hhuL := halfUpdate_caseA specL [(.L1, 1)] [] []
                  have hcr0 := effCR_mF1_le R
                  have hraw := raw_F1_110 default (encGuardedHalf specR R)
                  rw [zero_cons_default_lb] at hraw
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR2 hvR⟩, 3, ?_, ?_, ?_⟩
                  · exact jblu_mk (by omega) hhuL hhuR
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwrR ⊢; omega)
                      (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                      (by intro _; refine ⟨Or.inr ?_, rfl⟩
                          rw [effCR_mF1 (pushR2 R), if_neg (ne_nil_of_pushR2 R), blR_pushR2]
                          omega)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                  · intro h; simp [modeIsRight] at h
                  · rw [eval_mF1, eval_mF1, encL_L1, encL_nil, encR_pushR2]; exact hraw
              | cons g rest2 =>
                  rcases g with ⟨t2, d2⟩
                  cases t2 with
                  | L1 | L30 => simp [stepMF1] at hs
                  | L0 =>
                      match d2 with
                      | 0 =>
                          simp only [stepMF1, Option.some.injEq] at hs; subst hs
                          rcases hu_prepend_pushR2 [] R with ⟨wrR, hhuR, hwrR⟩
                          have hhuL := halfUpdate_caseA specL [(.L1, 1), (.L0, 0)] [] rest2
                          have hcr0 := effCR_mF1_le R
                          refine ⟨(evalValid_iff _).mpr ⟨validL_tail (validL_tail hvL), validR_pushR2 hvR⟩,
                            3, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwrR ⊢; omega)
                              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                                  rw [effCR_mF1 (pushR2 R), if_neg (ne_nil_of_pushR2 R), blR_pushR2]
                                  omega)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro h; simp [modeIsRight] at h
                          · rw [eval_mF1, eval_mF1, encL_L1, encL_L0, encR_pushR2]
                            exact raw_F1_110 (encGuardedHalf specL rest2) (encGuardedHalf specR R)
                      | 1 =>
                          simp only [stepMF1, Option.some.injEq] at hs; subst hs
                          rcases hu_prepend_pushR2 [] R with ⟨wrR, hhuR, hwrR⟩
                          have hhuL := halfUpdate_caseA specL [(.L1, 1), (.L0, 1)] [(.L0, 0)] rest2
                          have hvL' : validL ((.L0, 0) :: rest2) = true := by
                            have ht := validL_tail hvL
                            cases rest2 with | nil => simp [validL] at ht | cons _ _ => exact ht
                          have hcr0 := effCR_mF1_le R
                          refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR2 hvR⟩, 3, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L0] at hwrR ⊢; omega)
                              (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                              (by intro _; refine ⟨Or.inr ?_, rfl⟩
                                  rw [effCR_mF1 (pushR2 R), if_neg (ne_nil_of_pushR2 R), blR_pushR2]
                                  omega)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro h; simp [modeIsRight] at h
                          · rw [eval_mF1, eval_mF1, encL_L1, encL_L0, encL_L0, encR_pushR2]
                            have he := raw_F1_110 (encGuardedHalf specL ((.L0, 0) :: rest2)) (encGuardedHalf specR R)
                            rw [encL_L0] at he; exact he
                      | d2' + 2 =>
                          simp only [stepMF1, Option.some.injEq] at hs; subst hs
                          rcases hu_prepend_pushR2 [] R with ⟨wrR, hhuR, hwrR⟩
                          have hvt : validL ((.L0, d2') :: rest2) = true := by
                            have ht := validL_tail hvL
                            cases rest2 with | nil => simp [validL] at ht | cons _ _ => exact ht
                          have hhuL : ∃ rdL wrL pL, HalfUpdate specL ((.L1, 1) :: (.L0, d2' + 2) :: rest2)
                              (pushL1_3 ((.L0, d2') :: rest2)) rdL wrL pL ∧ rdL ≤ 5 ∧ wrL ≤ 4 := by
                            cases d2' with
                            | zero =>
                                cases rest2 with
                                | nil => simp [validL] at hvt
                                | cons h rest3 =>
                                    rcases h with ⟨th, dh⟩
                                    cases th with
                                    | L0 => simp [validL] at hvt
                                    | L30 =>
                                        refine ⟨5, 4, false, ?_, le_refl 5, le_refl 4⟩
                                        have hh := halfUpdate_caseB specL [(.L1, 1), (.L0, 2)] [] rest3 .L30 dh (dh + 1) (by decide)
                                        have hpeel : decide (dh + 1 < dh ∧ 2 ≤ dh) = false := by
                                          simp only [decide_eq_false_iff_not]; omega
                                        have hs1 : (dh - (dh + 1)) * specL.stride .L30 * (specL.word .L30).length = 0 := by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul, Nat.zero_mul]
                                        have hs2 : (dh + 1 - dh) * specL.stride .L30 * (specL.word .L30).length = 4 := by rw [show dh + 1 - dh = 1 by omega]; rfl
                                        rw [hpeel, hs1, hs2] at hh
                                        simpa [pushL1_3, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0] using hh
                                    | L1 =>
                                        refine ⟨5, 4, false, ?_, le_refl 5, le_refl 4⟩
                                        simpa [pushL1_3, pushL30, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0, fblL_L30] using
                                          halfUpdate_caseA specL [(.L1, 1), (.L0, 2)] [(.L30, 0)] ((.L1, dh) :: rest3)
                            | succ e' =>
                                refine ⟨5, 4, decide (e' < e' + 3 ∧ 2 ≤ e' + 3), ?_, le_refl 5, le_refl 4⟩
                                have hh := halfUpdate_caseB specL [(.L1, 1)] [(.L30, 0)] rest2 .L0 (e' + 3) e' (by decide)
                                have hs1 : (e' + 3 - e') * specL.stride .L0 * (specL.word .L0).length = 3 := by rw [show e' + 3 - e' = 3 by omega]; rfl
                                have hs2 : (e' - (e' + 3)) * specL.stride .L0 * (specL.word .L0).length = 0 := by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul, Nat.zero_mul]
                                rw [hs1, hs2] at hh
                                simpa [pushL1_3, guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L30] using hh
                          rcases hhuL with ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
                          have hcr0 := effCR_mF1_le R
                          have hbits : gsEffCushionLen specL (modePfxL .mF1) ((.L1, 1) :: (.L0, d2' + 2) :: rest2) +
                              gsEffCushionLen specR (modePfxR .mF1) R +
                              guardedStackBitLen specL ((.L1, 1) :: (.L0, d2' + 2) :: rest2) +
                              guardedStackBitLen specR R ≤
                              gsEffCushionLen specL (modePfxL .mC) (pushL1_3 ((.L0, d2') :: rest2)) +
                              gsEffCushionLen specR (modePfxR .mC) (pushR2 R) +
                              guardedStackBitLen specL (pushL1_3 ((.L0, d2') :: rest2)) +
                              guardedStackBitLen specR (pushR2 R) := by
                            rw [effCL_mF1, if_neg (List.cons_ne_nil _ _), effCL_mC, effCR_mC,
                              blL_pushL1_3 hvt, blR_pushR2]
                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblL_L0]; omega
                          have h1 := raw_F1_110 ((0 : Fin 2) >> encGuardedHalf specL ((.L0, d2') :: rest2))
                            (encGuardedHalf specR R)
                          have h2 := raw_F1_0 (encGuardedHalf specL ((.L0, d2') :: rest2))
                            (encGuardedHalf specR (pushR2 R))
                          rw [encR_pushR2] at h2
                          have hL_enc : encGuardedHalf specL ((.L1, 1) :: (.L0, d2' + 2) :: rest2) =
                              (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                                encGuardedHalf specL ((.L0, d2') :: rest2) := by
                            rw [encL_L1, encL_L0, encL_L0, lb_pow_0_succ, lb_pow_0_succ]; rfl
                          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_3 hvt, validR_pushR2 hvR⟩,
                            8, ?_, ?_, ?_⟩
                          · exact jblu_mk (by omega) hhuL hhuR (by omega)
                              (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwrR; omega)
                              (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                              (by intro h; cases h)
                              (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                              (by intro h; exact (Bool.false_ne_true h).elim)
                          · intro _; rw [eval_mF1, hL_enc]; exact gsDir_add (by omega) h1 h2.2
                          · rw [eval_mF1, hL_enc, eval_mC, encL_pushL1_3, encR_pushR2]
                            exact ms_add h1 h2.1
          | 2 =>
              cases rest with
              | cons _ _ => simp [stepMF1] at hs
              | nil =>
                  simp only [stepMF1, Option.some.injEq] at hs; subst hs
                  have hpr : pushR1 (pushR2 R) = [(.R1, 0)] ++ pushR2 R := by
                    cases R with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
                  rcases hu_prepend_pushR2 [(.R1, 0)] R with ⟨wrR, hhuR, hwrR⟩
                  rw [← hpr] at hhuR
                  have hhuL := halfUpdate_caseA specL [(.L1, 2)] [] []
                  have hcr0 := effCR_mF1_le R
                  have hraw := raw_F1_1110 default (encGuardedHalf specR R)
                  rw [zero_cons_default_lb] at hraw
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR1 (validR_pushR2 hvR)⟩, 6, ?_, ?_, ?_⟩
                  · exact jblu_mk (by omega) hhuL hhuR
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                      (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] at hwrR ⊢; omega)
                      (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                      (by intro _; refine ⟨Or.inr ?_, rfl⟩
                          rw [effCR_mE1, if_neg (ne_nil_of_pushR1 _), blR_pushR1, blR_pushR2]
                          omega)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                      (by intro h; exact (Bool.false_ne_true h).elim)
                  · intro h; simp [modeIsRight] at h
                  · rw [eval_mF1, eval_mE1, encL_L1, encL_nil, encR_pushR1, encR_pushR2]; exact hraw
          | 3 =>
              simp only [stepMF1, Option.some.injEq] at hs; subst hs
              have hpr : pushR1 (pushR2 R) = [(.R1, 0)] ++ pushR2 R := by
                cases R with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
              rcases hu_prepend_pushR2 [(.R1, 0)] R with ⟨wrR, hhuR, hwrR⟩
              rw [← hpr] at hhuR
              have hhuL := halfUpdate_caseA specL [(.L1, 3)] [] rest
              have hraw := raw_F1_1111 (encGuardedHalf specL rest) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨validL_tail hvL, validR_pushR1 (validR_pushR2 hvR)⟩,
                5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] at hwrR ⊢; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; rw [eval_mF1, encL_L1]; exact hraw.2
              · rw [eval_mF1, eval_mSEP, encL_L1, encR_pushR1, encR_pushR2]; exact hraw.1
          | 4 =>
              simp only [stepMF1, Option.some.injEq] at hs; subst hs
              have hpr : pushR1 (pushR2 R) = [(.R1, 0)] ++ pushR2 R := by
                cases R with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
              rcases hu_prepend_pushR2 [(.R1, 0)] R with ⟨wrR, hhuR, hwrR⟩
              rw [← hpr] at hhuR
              have hvL' : validL ((.L1, 0) :: rest) = true := by
                cases rest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => have ht := validL_tail hvL; exact ht | L1 => simp [validL] at hvL | L30 => simp [validL] at hvL
              have hhuL := halfUpdate_caseA specL [(.L1, 4)] [(.L1, 0)] rest
              have hraw := raw_F1_1111 (encGuardedHalf specL ((.L1, 0) :: rest)) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR1 (validR_pushR2 hvR)⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblR_R1] at hwrR ⊢; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; rw [eval_mF1, encL_L1]; have h2 := hraw.2; rw [encL_L1] at h2; exact h2
              · rw [eval_mF1, eval_mSEP, encL_L1, encL_L1, encR_pushR1, encR_pushR2]
                have h1 := hraw.1; rw [encL_L1] at h1; exact h1
          | 5 =>
              simp only [stepMF1, Option.some.injEq] at hs; subst hs
              have hpr : pushR1 (pushR2 R) = [(.R1, 0)] ++ pushR2 R := by
                cases R with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
              rcases hu_prepend_pushR2 [(.R1, 0)] R with ⟨wrR, hhuR, hwrR⟩
              rw [← hpr] at hhuR
              have hvL' : validL ((.L1, 1) :: rest) = true := by
                cases rest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => have ht := validL_tail hvL; exact ht | L1 => simp [validL] at hvL | L30 => simp [validL] at hvL
              have hhuL := halfUpdate_caseA specL [(.L1, 5)] [(.L1, 1)] rest
              have hraw := raw_F1_1111 (encGuardedHalf specL ((.L1, 1) :: rest)) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR1 (validR_pushR2 hvR)⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1, fblR_R1] at hwrR ⊢; omega)
                  (by intro ⟨⟨h, _⟩, _⟩; exact Bool.false_ne_true h)
                  (by intro h; cases h)
                  (by intro h; exact (Bool.false_ne_true h).elim)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; rw [eval_mF1, encL_L1]; have h2 := hraw.2; rw [encL_L1] at h2; exact h2
              · rw [eval_mF1, eval_mSEP, encL_L1, encL_L1, encR_pushR1, encR_pushR2]
                have h1 := hraw.1; rw [encL_L1] at h1; exact h1
          | 6 =>
              simp only [stepMF1, Option.some.injEq] at hs; subst hs
              have hpr : pushR1 (pushR2 R) = [(.R1, 0)] ++ pushR2 R := by
                cases R with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
              rcases hu_prepend_pushR2 [(.R1, 0)] R with ⟨wrR, hhuR, hwrR⟩
              rw [← hpr] at hhuR
              have hnoL1 : ∀ d' r', rest ≠ (.L1, d') :: r' := by
                intro d' r' he; subst he; simp [validL] at hvL
              have hnoL30 : ∀ d' r', rest ≠ (.L30, d') :: r' := by
                intro d' r' he; subst he; simp [validL] at hvL
              rcases hu_pfx_pushL1_3 [(.L1, 6)] (validL_tail hvL) hnoL1 hnoL30 with
                ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩
              have hcr0 := effCR_mF1_le R
              have hbits : gsEffCushionLen specL (modePfxL .mF1) ((.L1, 6) :: rest) +
                  gsEffCushionLen specR (modePfxR .mF1) R +
                  guardedStackBitLen specL ((.L1, 6) :: rest) + guardedStackBitLen specR R ≤
                  gsEffCushionLen specL (modePfxL .mSEP) (pushL1_3 rest) +
                  gsEffCushionLen specR (modePfxR .mSEP) (pushR1 (pushR2 R)) +
                  guardedStackBitLen specL (pushL1_3 rest) +
                  guardedStackBitLen specR (pushR1 (pushR2 R)) := by
                rw [effCL_mF1, if_neg (List.cons_ne_nil _ _),
                  effCL_mSEP, if_neg (ne_nil_of_pushL1_3 rest),
                  effCR_mSEP, if_neg (ne_nil_of_pushR1 _),
                  blL_pushL1_3 (validL_tail hvL), blR_pushR1, blR_pushR2]
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega
              have hraw := raw_F1_1111 (encGuardedHalf specL (pushL1_3 rest)) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1_3 (validL_tail hvL),
                validR_pushR1 (validR_pushR2 hvR)⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1] at hrdL; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] at hwrR; omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _; rw [eval_mF1, encL_L1]; have h2 := hraw.2; rw [encL_pushL1_3] at h2; exact h2
              · rw [eval_mF1, eval_mSEP, encL_L1, encR_pushR1, encR_pushR2, encL_pushL1_3]
                have h1 := hraw.1; rw [encL_pushL1_3] at h1; exact h1
          | k + 7 =>
              simp only [stepMF1, Option.some.injEq] at hs; subst hs
              have hpr : pushR1 (pushR2 R) = [(.R1, 0)] ++ pushR2 R := by
                cases R with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
              rcases hu_prepend_pushR2 [(.R1, 0)] R with ⟨wrR, hhuR, hwrR⟩
              rw [← hpr] at hhuR
              have hvL' : validL ((.L1, k + 3) :: rest) = true := by
                cases rest with
                | nil => rfl
                | cons g _ =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | L0 =>
                        have ht := validL_tail hvL
                        change ((k + 3 != 2) && validL _) = true
                        have hne : (k + 3 != 2) = true := by simp only [bne_iff_ne, ne_eq]; omega
                        rw [hne, Bool.true_and]; exact ht
                    | L1 => simp [validL] at hvL
                    | L30 => simp [validL] at hvL
              have hhuL := halfUpdate_caseB specL [] [] rest .L1 (k + 7) (k + 3) (by decide)
              have hcr0 := effCR_mF1_le R
              have hbits : gsEffCushionLen specL (modePfxL .mF1) ((.L1, k + 7) :: rest) +
                  gsEffCushionLen specR (modePfxR .mF1) R +
                  guardedStackBitLen specL ((.L1, k + 7) :: rest) + guardedStackBitLen specR R ≤
                  gsEffCushionLen specL (modePfxL .mSEP) ((.L1, k + 3) :: rest) +
                  gsEffCushionLen specR (modePfxR .mSEP) (pushR1 (pushR2 R)) +
                  guardedStackBitLen specL ((.L1, k + 3) :: rest) +
                  guardedStackBitLen specR (pushR1 (pushR2 R)) := by
                rw [effCL_mF1, if_neg (List.cons_ne_nil _ _),
                  effCL_mSEP, if_neg (List.cons_ne_nil _ _),
                  effCR_mSEP, if_neg (ne_nil_of_pushR1 _), blR_pushR1, blR_pushR2]
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblL_L1]; omega
              have hraw := raw_F1_1111 (encGuardedHalf specL ((.L1, k + 3) :: rest)) (encGuardedHalf specR R)
              refine ⟨(evalValid_iff _).mpr ⟨hvL', validR_pushR1 (validR_pushR2 hvR)⟩, 5, ?_, ?_, ?_⟩
              · exact jblu_mk (by omega) hhuL hhuR
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]
                      rw [show specL.stride .L1 = 1 from rfl, show (specL.word .L1).length = 1 from rfl,
                        Nat.mul_one, Nat.mul_one]; omega)
                  (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R1] at hwrR
                      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]
                      rw [show specL.stride .L1 = 1 from rfl, show (specL.word .L1).length = 1 from rfl,
                        Nat.mul_one, Nat.mul_one]; omega)
                  (by intro ⟨_, hR, _⟩; exact Bool.false_ne_true hR)
                  (by intro h; cases h)
                  (by intro _; exact Or.inr ⟨rfl, rfl, hbits⟩)
                  (by intro h; exact (Bool.false_ne_true h).elim)
              · intro _
                rw [eval_mF1, encL_L1, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, ← encL_L1]
                exact hraw.2
              · rw [eval_mF1, eval_mSEP, encR_pushR1, encR_pushR2,
                  encL_L1, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, ← encL_L1]
                exact hraw.1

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
  intro s s' hv hs
  rcases s with ⟨m, L, R⟩
  have ⟨hvL, hvR⟩ := (evalValid_iff ⟨m, L, R⟩).mp hv
  cases m with
  | mSEP =>
      rcases step_mSEP_sound L R hvL hvR hs with ⟨hv', n, hj, hd, hms⟩
      exact ⟨hv', n, hj, fun _ hf => hd hf, fun h _ => by simp [modeIsRight] at h, hms⟩
  | mC =>
      rcases step_mC_sound L R hvL hvR hs with ⟨hv', n, hj, hd, hms⟩
      exact ⟨hv', n, hj, fun _ hf => hd hf, fun h _ => by simp [modeIsRight] at h, hms⟩
  | mE1 =>
      rcases step_mE1_sound L R hvL hvR hs with ⟨hv', n, hj, hd, hms⟩
      exact ⟨hv', n, hj, fun h _ => by simp [modeIsRight] at h, fun _ ht => hd ht, hms⟩
  | mF1 =>
      rcases step_mF1_sound L R hvL hvR hs with ⟨hv', n, hj, hd, hms⟩
      exact ⟨hv', n, hj, fun h _ => by simp [modeIsRight] at h, fun _ ht => hd ht, hms⟩


-- ============================================================================
-- Section 9: Halting Exit-Gate Soundness (`one_sided_word_stack_halt_sound`)
-- ============================================================================

private theorem stepTailL1_0_ne_none (nR : List (TokR × ℕ)) :
    ∀ {L : List (TokL × ℕ)}, validL ((.L0, 0) :: L) = true →
      stepTailL1_0 nR L = none → False
  | [], hv, _ => by simp [validL] at hv
  | (.L0, _) :: _, hv, _ => by simp [validL] at hv
  | (.L30, 0) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L30, _ + 1) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 0) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 1) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 2) :: rest, hv, hs => by
      have hnil := validL_L1_2_nil (validL_tail hv)
      subst hnil
      simp [stepTailL1_0] at hs
  | (.L1, 3) :: [], _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 3) :: (.L0, 0) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 3) :: (.L0, 1) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 3) :: (.L0, _ + 2) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 3) :: (.L1, _) :: _, hv, _ => by
      have ht := validL_tail hv
      simp [validL] at ht
  | (.L1, 3) :: (.L30, _) :: _, hv, _ => by
      have ht := validL_tail hv
      simp [validL] at ht
  | (.L1, 4) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 5) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 6) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, 7) :: _, _, hs => by simp [stepTailL1_0] at hs
  | (.L1, _ + 8) :: _, _, hs => by simp [stepTailL1_0] at hs

theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧
        (step target_tm cfg_h).isNone := by
  intro s hv hs
  rcases s with ⟨m, L, R⟩
  have ⟨hvL, hvR⟩ := (evalValid_iff ⟨m, L, R⟩).mp hv
  cases m with
  | mC =>
      cases R with
      | nil => simp [stepStack, stepMC] at hs
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => cases d <;> simp [stepStack, stepMC] at hs
          | R1 => simp [stepStack, stepMC] at hs
          | R11 => simp [stepStack, stepMC] at hs
          | R2 => simp [stepStack, stepMC] at hs
  | mSEP =>
      cases R with
      | nil => simp [stepStack, stepMSEP] at hs
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R11 => simp [stepStack, stepMSEP] at hs
          | R1 => simp [stepStack, stepMSEP] at hs
          | R2 => cases d <;> simp [stepStack, stepMSEP] at hs
          | R0 =>
              match d with
              | 0 =>
                  cases rest with
                  | nil => simp [validR] at hvR
                  | cons g rest2 =>
                      rcases g with ⟨t2, d2⟩
                      cases t2 with
                      | R0 => simp [validR] at hvR
                      | R1 | R11 | R2 => simp [stepStack, stepMSEP] at hs
              | 1 => simp [stepStack, stepMSEP] at hs
              | _ + 2 => simp [stepStack, stepMSEP] at hs
  | mE1 =>
      match L with
      | [] => simp [stepStack, stepME1] at hs
      | (.L0, _) :: _ => simp [stepStack, stepME1] at hs
      | (.L30, _) :: _ => simp [stepStack, stepME1] at hs
      | (.L1, 0) :: [] =>
          obtain ⟨cfg_h, hms, hhalt⟩ := raw_E1_100_halt default (encGuardedHalf specR R)
          refine ⟨3, cfg_h, by omega, ?_, hhalt⟩
          rw [eval_mE1, encL_L1, encL_nil, lb_pow_1_succ]
          have hdef : (default : ListBlank (Fin 2)) =
              (0 : Fin 2) >> (0 : Fin 2) >> default := by
            rw [zero_cons_default_lb, zero_cons_default_lb]
          change multiStep target_tm
            (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{4}}
              ((0 : Fin 2) >> encGuardedHalf specR R)) 3 = some cfg_h
          rw [hdef]
          exact hms
      | (.L1, 0) :: (.L0, 0) :: rest2 =>
          exact (stepTailL1_0_ne_none (pushR0_one (pushR1 R)) (validL_tail hvL) hs).elim
      | (.L1, 0) :: (.L0, d2 + 1) :: rest2 =>
          obtain ⟨cfg_h, hms, hhalt⟩ :=
            raw_E1_100_halt (encGuardedHalf specL (decL0 d2 rest2)) (encGuardedHalf specR R)
          refine ⟨3, cfg_h, by omega, ?_, hhalt⟩
          rw [eval_mE1, encL_L1, lb_pow_1_succ, encL_L0, lb_pow_0_succ, ← encL_L0, encL_decL0]
          exact hms
      | (.L1, 0) :: (.L1, _) :: _ => simp [validL] at hvL
      | (.L1, 0) :: (.L30, _) :: _ => simp [validL] at hvL
      | (.L1, 1) :: [] => simp [stepStack, stepME1] at hs
      | (.L1, 1) :: (.L0, 0) :: _ => simp [stepStack, stepME1] at hs
      | (.L1, 1) :: (.L0, 1) :: _ => simp [stepStack, stepME1] at hs
      | (.L1, 1) :: (.L0, _ + 2) :: _ => simp [stepStack, stepME1] at hs
      | (.L1, 1) :: (.L1, _) :: _ => simp [validL] at hvL
      | (.L1, 1) :: (.L30, _) :: _ => simp [validL] at hvL
      | (.L1, 2) :: rest =>
          have hnil := validL_L1_2_nil hvL
          subst hnil
          simp [stepStack, stepME1] at hs
      | (.L1, 3) :: _ => simp [stepStack, stepME1] at hs
      | (.L1, 4) :: _ => simp [stepStack, stepME1] at hs
      | (.L1, 5) :: _ => simp [stepStack, stepME1] at hs
      | (.L1, 6) :: _ => simp [stepStack, stepME1] at hs
      | (.L1, _ + 7) :: _ => simp [stepStack, stepME1] at hs
  | mF1 =>
      match L with
      | [] => simp [stepStack, stepMF1] at hs
      | (.L0, _) :: _ => simp [stepStack, stepMF1] at hs
      | (.L30, _) :: _ => simp [stepStack, stepMF1] at hs
      | (.L1, 0) :: [] =>
          obtain ⟨cfg_h, hms, hhalt⟩ := raw_F1_100_halt default (encGuardedHalf specR R)
          refine ⟨3, cfg_h, by omega, ?_, hhalt⟩
          rw [eval_mF1, encL_L1, encL_nil, lb_pow_1_succ]
          have hdef : (default : ListBlank (Fin 2)) =
              (0 : Fin 2) >> (0 : Fin 2) >> default := by
            rw [zero_cons_default_lb, zero_cons_default_lb]
          change multiStep target_tm
            (((0 : Fin 2) >> (1 : Fin 2) >> default) <{{5}}
              ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR R)) 3 = some cfg_h
          rw [hdef]
          exact hms
      | (.L1, 0) :: (.L0, 0) :: rest2 =>
          exact (stepTailL1_0_ne_none (pushR0_one (pushR2 R)) (validL_tail hvL) hs).elim
      | (.L1, 0) :: (.L0, d2 + 1) :: rest2 =>
          obtain ⟨cfg_h, hms, hhalt⟩ :=
            raw_F1_100_halt (encGuardedHalf specL (decL0 d2 rest2)) (encGuardedHalf specR R)
          refine ⟨3, cfg_h, by omega, ?_, hhalt⟩
          rw [eval_mF1, encL_L1, lb_pow_1_succ, encL_L0, lb_pow_0_succ, ← encL_L0, encL_decL0]
          exact hms
      | (.L1, 0) :: (.L1, _) :: _ => simp [validL] at hvL
      | (.L1, 0) :: (.L30, _) :: _ => simp [validL] at hvL
      | (.L1, 1) :: [] => simp [stepStack, stepMF1] at hs
      | (.L1, 1) :: (.L0, 0) :: _ => simp [stepStack, stepMF1] at hs
      | (.L1, 1) :: (.L0, 1) :: _ => simp [stepStack, stepMF1] at hs
      | (.L1, 1) :: (.L0, _ + 2) :: _ => simp [stepStack, stepMF1] at hs
      | (.L1, 1) :: (.L1, _) :: _ => simp [validL] at hvL
      | (.L1, 1) :: (.L30, _) :: _ => simp [validL] at hvL
      | (.L1, 2) :: rest =>
          have hnil := validL_L1_2_nil hvL
          subst hnil
          simp [stepStack, stepMF1] at hs
      | (.L1, 3) :: _ => simp [stepStack, stepMF1] at hs
      | (.L1, 4) :: _ => simp [stepStack, stepMF1] at hs
      | (.L1, 5) :: _ => simp [stepStack, stepMF1] at hs
      | (.L1, 6) :: _ => simp [stepStack, stepMF1] at hs
      | (.L1, _ + 7) :: _ => simp [stepStack, stepMF1] at hs

-- ============================================================================
-- Section 10: Structural Audits, Unbounded Depth/Sweep, & Blank-Tape Orbit
-- ============================================================================

private theorem specL_word_inj : Function.Injective specL.word := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | (simp [specL] at h)

private theorem specR_word_inj : Function.Injective specR.word := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | (simp [specR] at h)

private theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧
        ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mSEP, .mC, .mE1, .mF1], by decide, by decide, by decide, ?_⟩
  intro m; cases m <;> decide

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
  refine ⟨[.L0, .L1, .L30], [.R0, .R1, .R11, .R2],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L0 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => by simp [specL] at h⟩
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => by simp [specL] at h⟩
    | L30 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩
  · intro t
    cases t with
    | R0 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => by simp [specR] at h⟩
    | R1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun h => by simp [specR] at h,
          fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩
    | R11 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩
    | R2 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩

private theorem audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mSEP => exact ⟨0, [0], [0], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mC => exact ⟨2, [1], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mE1 => exact ⟨4, [1], [0], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mF1 => exact ⟨5, [0], [1, 0], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_frame_hygiene :
    ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hv
  have ⟨hvL, hvR⟩ := (evalValid_iff s).mp hv
  exact ⟨merged_L hvL, merged_R hvR, noAdjStride0_L s.L, noAdjStride0_R hvR,
    noTripleCommute_L hvL, noTripleCommute_R hvR, noAdjNonPrim_L hvL, noAdjNonPrim_R hvR,
    no3Distinct_L s.L, no3Distinct_R s.R, anchored_L hvL, anchored_R hvR⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨1, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mSEP => change (some (0 : Fin 6) ≠ some 1); decide
  | mC => change (some (2 : Fin 6) ≠ some 1); decide
  | mE1 => change (some (4 : Fin 6) ≠ some 1); decide
  | mF1 => change (some (5 : Fin 6) ≠ some 1); decide

private def depthRPair : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.R0, 0) :: (.R2, 0) :: depthRPair k

private theorem validR_depthRPair : ∀ k : ℕ, validR (depthRPair k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => validR_depthRPair (k + 1)

private theorem length_depthRPair : ∀ k : ℕ, (depthRPair k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp only [depthRPair, List.length_cons, length_depthRPair k]; omega

private theorem audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mSEP, [], depthRPair D⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_depthRPair D⟩, ?_⟩
  simp only [List.length_nil, length_depthRPair D]; omega

private theorem audit_unbounded_sweep :
    ∃ s_sweep : ℕ → GuardedStackState StackMode TokL TokR,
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
  refine ⟨fun D => ⟨.mSEP, [], [(.R11, D)]⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, rfl⟩,
    ⟨.mSEP, pushL30 (D + 1) [], []⟩, 4 * (D + 1), rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have hhuL : HalfUpdate specL [] (pushL30 (D + 1) [])
        0 (guardedStackBitLen specL (pushL30 (D + 1) [])) false := by
      have h := halfUpdate_caseA specL [] (pushL30 (D + 1) []) []
      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons] using h
    have hhuR : HalfUpdate specR [(.R11, D)] []
        (guardedStackBitLen specR [(.R11, D)]) 0 false := by
      have h := halfUpdate_caseA specR [(.R11, D)] [] []
      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons] using h
    have hblL : guardedStackBitLen specL (pushL30 (D + 1) []) = 4 * (D + 1) - 1 := by
      rw [blL_pushL30, if_pos rfl, if_neg (Nat.succ_ne_zero D)]
    have hblR : guardedStackBitLen specR [(.R11, D)] = 4 * (D + 1) := by
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11]; omega
    exact jblu_mk (by omega) hhuL hhuR
      (by omega)
      (by omega)
      (by intro ⟨⟨hL, _⟩, _⟩; exact Bool.false_ne_true hL)
      (by intro _; refine ⟨Or.inr ?_, rfl⟩
          rw [effCL_mSEP [], if_pos rfl, effCL_mSEP (pushL30 (D + 1) []),
            if_neg (ne_nil_of_pushL30_succ D [])]
          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
      (by intro h; exact (Bool.false_ne_true h).elim)
      (by intro h; exact (Bool.false_ne_true h).elim)
  · intro _ h; cases h
  · intro h _; cases h
  · rw [eval_mSEP, eval_mSEP, encL_nil, encR_R11, encR_nil, encL_pushL30, encL_nil]
    exact step_SEP_pow1010_local (D + 1) default default
  · refine Or.inr ⟨[(.R11, D)], [], [], rfl, rfl, ?_⟩
    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, fblR_R11]; omega

theorem init_reaches_one_sided_word_stack_system :
    ((init []) [target_tm]⊢⁺ evalStackCfg s₀) := by
  refine ⟨4, by omega, ?_⟩
  have h := (raw_SEP_000 default default).1
  simp only [zero_cons_default_lb] at h
  have hinit : (init [] : Cfg (Fin 2) (Fin 6)) = ⟨some 0, ⟨0, default, default⟩⟩ := rfl
  have hs0 : evalStackCfg s₀ =
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> default) <{{4}} default) := by
    dsimp only [s₀]
    rw [eval_mE1, encL_L1, encL_nil, encR_nil, zero_cons_default_lb]
    rfl
  rw [hinit, hs0]
  exact h

private theorem iterGuardedStack_add {S : Type*} (f : S → Option S) :
    ∀ (a b : ℕ) (s s₁ s₂ : S),
      iterGuardedStack f a s = some s₁ →
      iterGuardedStack f b s₁ = some s₂ →
      iterGuardedStack f (a + b) s = some s₂
  | 0, _, _, _, _, h1, h2 => by
      simp only [GuardedStack.iterGuardedStack_zero, GuardedStack.iterGuardedStack_succ, Option.some.injEq] at h1
      subst h1; rw [Nat.zero_add]; exact h2
  | a + 1, b, s, s₁, s₂, h1, h2 => by
      simp only [GuardedStack.iterGuardedStack_zero, GuardedStack.iterGuardedStack_succ] at h1
      cases hst : f s with
      | none => rw [hst] at h1; nomatch h1
      | some s' =>
          rw [hst] at h1
          rw [show (a + 1) + b = (a + b) + 1 by omega]
          simp only [GuardedStack.iterGuardedStack_zero, GuardedStack.iterGuardedStack_succ, hst]
          exact iterGuardedStack_add f a b s' s₁ s₂ h1 h2

-- Chained blank-tape orbit snapshots from `s₀` (every step verified by kernel `rfl`)
private def s_1 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [], [(.R1, 0)]⟩
private def s_2 : GuardedStackState StackMode TokL TokR :=
  ⟨.mC, [(.L1, 2)], [(.R1, 0)]⟩
private def s_3 : GuardedStackState StackMode TokL TokR :=
  ⟨.mSEP, [(.L1, 3)], []⟩
private def s_17 : GuardedStackState StackMode TokL TokR :=
  ⟨.mC, [(.L1, 1)], [(.R11, 0), (.R0, 0), (.R1, 0), (.R11, 0)]⟩
private def s_27 : GuardedStackState StackMode TokL TokR :=
  ⟨.mE1, [], [(.R1, 0), (.R2, 0), (.R1, 0), (.R11, 1)]⟩
private def s_45 : GuardedStackState StackMode TokL TokR :=
  ⟨.mSEP, [(.L30, 0), (.L1, 5)], [(.R2, 0), (.R1, 0), (.R0, 1), (.R1, 0)]⟩
private def s_64 : GuardedStackState StackMode TokL TokR :=
  ⟨.mC, [(.L1, 2)], [(.R11, 2), (.R2, 0), (.R11, 0), (.R2, 0), (.R1, 0)]⟩
private def s_89 : GuardedStackState StackMode TokL TokR :=
  ⟨.mE1, [], [(.R11, 2), (.R0, 0), (.R1, 0), (.R11, 1), (.R2, 0), (.R1, 0)]⟩
private def s_110 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L30, 0), (.L1, 3), (.L0, 0), (.L30, 1), (.L1, 2)],
    [(.R1, 0), (.R0, 1), (.R1, 0), (.R0, 1), (.R1, 0)]⟩
private def s_128 : GuardedStackState StackMode TokL TokR :=
  ⟨.mSEP, [(.L1, 1), (.L0, 0), (.L30, 0), (.L1, 2)],
    [(.R11, 1), (.R0, 0), (.R11, 1), (.R0, 1), (.R1, 0)]⟩
private def s_145 : GuardedStackState StackMode TokL TokR :=
  ⟨.mE1, [(.L1, 1), (.L0, 0), (.L30, 0), (.L1, 3), (.L0, 0), (.L30, 0), (.L1, 2)],
    [(.R0, 1), (.R11, 2)]⟩
private def s_166 : GuardedStackState StackMode TokL TokR :=
  ⟨.mSEP, [(.L1, 1), (.L0, 0), (.L30, 1), (.L1, 1), (.L0, 0), (.L1, 2)], [(.R11, 3)]⟩
private def s_167 : GuardedStackState StackMode TokL TokR :=
  ⟨.mSEP, [(.L30, 3), (.L1, 1), (.L0, 0), (.L30, 1), (.L1, 1), (.L0, 0), (.L1, 2)], []⟩
private def s_169 : GuardedStackState StackMode TokL TokR :=
  ⟨.mF1, [(.L30, 3), (.L1, 1), (.L0, 0), (.L30, 1), (.L1, 1), (.L0, 0), (.L1, 2)], [(.R1, 0)]⟩
private def s_170 : GuardedStackState StackMode TokL TokR :=
  ⟨.mE1, [(.L1, 1), (.L0, 0), (.L30, 1), (.L1, 1), (.L0, 0), (.L1, 2)],
    [(.R1, 0), (.R11, 2), (.R2, 0), (.R1, 0)]⟩

private theorem orb_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := rfl
private theorem orb_0_2 : iterGuardedStack stepStack 2 s₀ = some s_2 := rfl
private theorem orb_0_3 : iterGuardedStack stepStack 3 s₀ = some s_3 := rfl
private theorem orb_3_17 : iterGuardedStack stepStack 14 s_3 = some s_17 := rfl
private theorem orb_17_27 : iterGuardedStack stepStack 10 s_17 = some s_27 := rfl
private theorem orb_27_45 : iterGuardedStack stepStack 18 s_27 = some s_45 := rfl
private theorem orb_45_64 : iterGuardedStack stepStack 19 s_45 = some s_64 := rfl
private theorem orb_64_89 : iterGuardedStack stepStack 25 s_64 = some s_89 := rfl
private theorem orb_89_110 : iterGuardedStack stepStack 21 s_89 = some s_110 := rfl
private theorem orb_110_128 : iterGuardedStack stepStack 18 s_110 = some s_128 := rfl
private theorem orb_128_145 : iterGuardedStack stepStack 17 s_128 = some s_145 := rfl
private theorem orb_145_166 : iterGuardedStack stepStack 21 s_145 = some s_166 := rfl
private theorem orb_166_169 : iterGuardedStack stepStack 3 s_166 = some s_169 := rfl

private theorem orb_17 : iterGuardedStack stepStack 17 s₀ = some s_17 :=
  iterGuardedStack_add stepStack 3 14 s₀ s_3 s_17 orb_0_3 orb_3_17
private theorem orb_27 : iterGuardedStack stepStack 27 s₀ = some s_27 :=
  iterGuardedStack_add stepStack 17 10 s₀ s_17 s_27 orb_17 orb_17_27
private theorem orb_45 : iterGuardedStack stepStack 45 s₀ = some s_45 :=
  iterGuardedStack_add stepStack 27 18 s₀ s_27 s_45 orb_27 orb_27_45
private theorem orb_64 : iterGuardedStack stepStack 64 s₀ = some s_64 :=
  iterGuardedStack_add stepStack 45 19 s₀ s_45 s_64 orb_45 orb_45_64
private theorem orb_89 : iterGuardedStack stepStack 89 s₀ = some s_89 :=
  iterGuardedStack_add stepStack 64 25 s₀ s_64 s_89 orb_64 orb_64_89
private theorem orb_110 : iterGuardedStack stepStack 110 s₀ = some s_110 :=
  iterGuardedStack_add stepStack 89 21 s₀ s_89 s_110 orb_89 orb_89_110
private theorem orb_128 : iterGuardedStack stepStack 128 s₀ = some s_128 :=
  iterGuardedStack_add stepStack 110 18 s₀ s_110 s_128 orb_110 orb_110_128
private theorem orb_145 : iterGuardedStack stepStack 145 s₀ = some s_145 :=
  iterGuardedStack_add stepStack 128 17 s₀ s_128 s_145 orb_128 orb_128_145
private theorem orb_166 : iterGuardedStack stepStack 166 s₀ = some s_166 :=
  iterGuardedStack_add stepStack 145 21 s₀ s_145 s_166 orb_145 orb_145_166
private theorem orb_169 : iterGuardedStack stepStack 169 s₀ = some s_169 :=
  iterGuardedStack_add stepStack 166 3 s₀ s_166 s_169 orb_166 orb_166_169

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨17, 64, s_17, s_64, by decide, by decide, by decide, orb_17, orb_64,
    by decide, by decide, by decide⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.R.length ∧
       12 ≤ guardedStackBitLen specR s_nd1.R ∧
       guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) :=
  ⟨27, 89, s_27, s_89, by decide, by decide, by decide, orb_27, orb_89,
    by decide, by decide, by decide⟩

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L30, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨169, s_169, s_170, by decide, orb_169, rfl,
    3, [(.L1, 1), (.L0, 0), (.L30, 1), (.L1, 1), (.L0, 0), (.L1, 2)],
    rfl, by decide, ⟨(.L30, 3), rfl⟩⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R11, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨166, s_166, s_167, by decide, orb_166, rfl,
    3, [], rfl, by decide, ⟨(.R11, 3), rfl⟩⟩

private theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mE1 => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mF1 => exact ⟨1, s_1, by decide, orb_0_1, rfl⟩
  | mC => exact ⟨2, s_2, by decide, orb_0_2, rfl⟩
  | mSEP => exact ⟨3, s_3, by decide, orb_0_3, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L30, .R11,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    right_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_L ((evalValid_iff s).mp hv).1⟩,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_R ((evalValid_iff s).mp hv).2⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    audit_unbounded_depth,
    audit_unbounded_sweep,
    s₀, (evalValid_iff s₀).mpr ⟨rfl, rfl⟩, by decide,
    init_reaches_one_sided_word_stack_system,
    orbit_growth_witness,
    orbit_nd_growth_witness,
    orbit_word_sweep_L_witness,
    orbit_word_sweep_R_witness,
    orbit_modes_visited⟩

end BusyBeaver.M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC
