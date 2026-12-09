/- 
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_HHH0LC

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 5, 0 => none
  | 5, 1 => some (some 2, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` (`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`) — Official One-Sided Word-Stack Reduction

Standalone, self-contained pure-kernel `HasOneSidedWordStackReduction target_tm` (`Option B`)
for E1 Group 69 (`E1-149`), with ZERO dependency on `PriorGuarded` and ZERO `set_option`:
- **4 nullary control modes (`StackMode`, `4 ≤ 6`):** `mA` (`2`), `mB` (`0`),
  `mC` (`1`), `mD` (`3`), eliminating 2 raw TM states (`4` and `5`; `q_elim = 4`).
- **Nowhere-dense `L` alphabet (`TokL`, `3 ≤ 5`, `NoFactor [0, 0, 1]` on `.leftSide`):**
  `L1 = [1]`, `L01 = [0, 1]`, `L5 = [0, 1, 1, 1, 1, 1]`. All `stride = 1, offset = 1, base = []`.
- **Dense `R` alphabet (`TokR`, `3 ≤ 5`):**
  `R0 = [0]`, `R1 = [1]`, `RW = [0, 0, 1, 1, 1, 1]`. All `stride = 1, offset = 1, base = []`.
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47` on `.leftSide`):**
  every structural invariant is purely local (`winOkL`/`winOkR`/`tailOkL`/`tailOkR`).
- **Bilateral `PopsTop` multi-cell sweeps on the real blank-tape orbit:**
  - `orbit_word_sweep_L` (`tL = .L5`, `d = 3 ≥ 3`): `k_orbL = 12401`.
  - `orbit_word_sweep_R` (`tR = .RW`, `d = 4 ≥ 3`): `k_orbR = 7505`.
- **Exact halting exit-gate soundness (`one_sided_word_stack_halt_sound`):** `n_h ∈ {1, 2} ≤ 64`.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- (Strictly isolated for ComparatorMain Check 8l: `guardSpec` and `stepStack`
--  do not reference each other, `target_tm`, TM semantics, `ListBlank`, or `Classical`.)
-- ============================================================================

inductive StackMode
  | mA
  | mB
  | mC
  | mD
  deriving DecidableEq, Repr

inductive TokL
  | L1
  | L01
  | L5
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | RW
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L1, _), (.L1, _), _ => false
  | (.L01, _), (.L01, _), _ => false
  | (.L5, _), (.L5, _), _ => false
  | (.L01, _), (.L1, (c₂, _)), _ => decide (c₂.val < 3)
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R0, _), (.R0, _), _ => false
  | (.R1, _), (.R1, _), _ => false
  | (.RW, _), (.RW, _), _ => false
  | (.R0, (c₁, _)), (.R1, (c₂, _)), _ => decide (c₁.val = 0 ∨ c₂.val < 3)
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.R0, _) => false
  | _ => true

def trivialDfaND : OneSidedWordStackDfa StackMode TokL TokR 0 where
  topDown := true
  seed := fun _ _ _ => ⟨0, Nat.zero_lt_one⟩
  step := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  acc := fun _ _ => true

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 0 where
  headOkL := fun _ _ => true
  headOkR := fun _ _ => true
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .leftSide trivialDfaND

-- ----- Isolated `stepStack` subtree (ZERO reference to `guardSpec` helpers) -----

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, xs => (.R1, n) :: xs

def pushRW : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.RW, d) :: rest => (.RW, d + n + 1) :: rest
  | n + 1, xs => (.RW, n) :: xs

def pushR0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | _, [] => []
  | n + 1, (.R0, 0) :: (.R1, k + 3) :: tail =>
      let body := pushRW 1 (pushR1 k tail)
      match n with
      | 0 => body
      | m + 1 => (.R0, m) :: body
  | n + 1, (.R0, d) :: rest => (.R0, d + n + 1) :: rest
  | n + 1, (.RW, d) :: rest => (.R0, n) :: (.RW, d) :: rest
  | 1, (.R1, d) :: rest => (.R0, 0) :: (.R1, d) :: rest
  | n + 2, (.R1, k + 3) :: rest =>
      let body := pushRW 1 (pushR1 k rest)
      match n with
      | 0 => body
      | m + 1 => (.R0, m) :: body
  | n + 2, (.R1, d) :: rest => (.R0, n + 1) :: (.R1, d) :: rest

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, xs => (.L1, n) :: xs

def pushL5 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L5, d) :: rest => (.L5, d + n + 1) :: rest
  | n + 1, xs => (.L5, n) :: xs

def pushL01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L01, d) :: rest => (.L01, d + n + 1) :: rest
  | n + 1, (.L1, k + 3) :: rest =>
      let body := pushL5 1 (pushL1 k rest)
      match n with
      | 0 => body
      | m + 1 => (.L01, m) :: body
  | n + 1, xs => (.L01, n) :: xs

def pushL011 (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushL01 1 (pushL1 1 xs)

def pushL011Rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | q + 1, xs => pushL011 (pushL011Rep q xs)

def pushL101 (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushL1 1 (pushL01 1 xs)

def pushL101Rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | q + 1, xs => pushL101 (pushL101Rep q xs)

def pushR10_00_rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | m + 1, xs => pushR1 10 (pushR0 2 (pushR10_00_rep m xs))

def pushL101111_rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, xs => pushL1 1 (pushL5 k (pushL01 1 (pushL1 3 xs)))

def consR1Rem (rem : ℕ) (rest : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match rem with
  | 0 => rest
  | r + 1 => (.R1, r) :: rest

def decTail {Tok : Type*} (t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) : List (Tok × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mA =>
      match s.L with
      | [] => some ⟨.mB, [], pushR1 1 s.R⟩
      | (.L1, d) :: restN => some ⟨.mA, restN, pushR1 (d + 1) s.R⟩
      | (.L01, 0) :: restN => some ⟨.mB, restN, pushR1 1 (pushR0 1 s.R)⟩
      | (.L01, d + 1) :: restN =>
          let tail := decTail .L01 d restN
          match s.R with
          | [] => some ⟨.mC, pushL1 5 tail, []⟩
          | _ :: _ => some ⟨.mC, pushL1 2 tail, pushR1 1 (pushR0 1 s.R)⟩
      | (.L5, d) :: restN =>
          let k := d + 1
          let half := k / 2
          if k % 2 == 0 then
            some ⟨.mA, restN, pushR10_00_rep half s.R⟩
          else
            some ⟨.mB, restN, pushR1 1 (pushR0 5 (pushR10_00_rep half s.R))⟩
  | .mB =>
      match s.L with
      | [] => some ⟨.mC, [(.L1, 0)], s.R⟩
      | (.L01, d) :: restN =>
          some ⟨.mC, pushL1 2 (decTail .L01 d restN), s.R⟩
      | (.L5, d) :: restN =>
          some ⟨.mC, pushL1 6 (decTail .L5 d restN), s.R⟩
      | (.L1, d) :: restN =>
          match s.R with
          | [] => none
          | (.R0, _) :: _ => none
          | (.RW, _) :: _ => none
          | (.R1, 0) :: restD =>
              some ⟨.mB, restN, pushR1 1 (pushR0 (d + 1) restD)⟩
          | (.R1, k + 1) :: restD =>
              some ⟨.mB, restN, pushR1 1 (pushR0 (d + 1) ((.R1, k) :: restD))⟩
  | .mC =>
      match s.R with
      | [] => some ⟨.mA, s.L, [(.R1, 0)]⟩
      | (.R0, d) :: restD =>
          some ⟨.mA, s.L, pushR1 1 (decTail .R0 d restD)⟩
      | (.RW, d) :: restD =>
          some ⟨.mA, s.L, pushR1 1 (pushR0 1 (pushR1 4 (decTail .RW d restD)))⟩
      | (.R1, 0) :: restD => some ⟨.mD, pushL1 1 s.L, restD⟩
      | (.R1, 1) :: restD => some ⟨.mD, pushL1 1 s.L, (.R1, 0) :: restD⟩
      | (.R1, d + 2) :: restD =>
          let q := (d + 3) / 3
          let rem := (d + 3) % 3
          some ⟨.mC, pushL011Rep q s.L, consR1Rem rem restD⟩
  | .mD =>
      match s.R with
      | [] => some ⟨.mA, pushL1 2 s.L, [(.R1, 0)]⟩
      | (.RW, d) :: restD =>
          some ⟨.mD, pushL101111_rep (d + 1) s.L, restD⟩
      | (.R1, d + 2) :: restD =>
          let q := (d + 3) / 3
          let rem := (d + 3) % 3
          some ⟨.mD, pushL101Rep q s.L, consR1Rem rem restD⟩
      | (.R1, 0) :: [] => some ⟨.mA, pushL1 2 s.L, [(.R1, 0)]⟩
      | (.R1, 0) :: (.RW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 2 s.L, pushR1 5 (decTail .RW d₂ rest₂)⟩
      | (.R1, 0) :: (.R0, 0) :: (.R1, k₁) :: rest₃ =>
          some ⟨.mD, pushL101Rep (k₁ / 3) (pushL1 3 s.L), consR1Rem (k₁ % 3) rest₃⟩
      | (.R1, 0) :: (.R0, 0) :: (.RW, d₃) :: rest₃ =>
          some ⟨.mA, pushL1 2 s.L, pushR1 1 (pushR0 1 (pushR1 4 (decTail .RW d₃ rest₃)))⟩
      | (.R1, 0) :: (.R0, e + 1) :: rest₂ =>
          some ⟨.mA, pushL1 2 s.L, pushR1 1 (decTail .R0 e rest₂)⟩
      | (.R1, 0) :: _ => none
      | (.R1, 1) :: [] => some ⟨.mA, pushL01 1 s.L, [(.R1, 0)]⟩
      | (.R1, 1) :: (.R0, e) :: rest₂ =>
          some ⟨.mA, pushL01 1 s.L, pushR1 1 (decTail .R0 e rest₂)⟩
      | (.R1, 1) :: (.RW, d₂) :: rest₂ =>
          some ⟨.mA, pushL01 1 s.L, pushR1 1 (pushR0 1 (pushR1 4 (decTail .RW d₂ rest₂)))⟩
      | (.R1, 1) :: _ => none
      | (.R0, d + 2) :: restD =>
          some ⟨.mA, pushL1 2 s.L, pushR1 1 (decTail .R0 d restD)⟩
      | (.R0, 1) :: (.R1, k₁) :: rest₂ =>
          some ⟨.mD, pushL101Rep (k₁ / 3) (pushL1 3 s.L), consR1Rem (k₁ % 3) rest₂⟩
      | (.R0, 1) :: (.RW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 2 s.L, pushR1 1 (pushR0 1 (pushR1 4 (decTail .RW d₂ rest₂)))⟩
      | (.R0, 0) :: (.R1, 0) :: _ => none
      | (.R0, 0) :: (.R1, k₁ + 1) :: rest₂ =>
          some ⟨.mB, pushL1 1 s.L, pushR1 1 (pushR0 1 (decTail .R1 k₁ rest₂))⟩
      | (.R0, 0) :: (.RW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 2 s.L, pushR1 5 (decTail .RW d₂ rest₂)⟩
      | (.R0, _) :: _ => none

-- ----- Stack Specifications, Evaluator & Membership Predicate -----

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L5 => [0, 1, 1, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0 => [0]
    | .R1 => [1]
    | .RW => [0, 0, 1, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mA => false
  | .mB => false
  | .mC => true
  | .mD => true

def modePfxL (_ : StackMode) : List (Fin 2) := []
def modePfxR (_ : StackMode) : List (Fin 2) := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mA => (l) <{{(2 : Fin 6)}} (r)
  | .mB => (l) <{{(0 : Fin 6)}} (r)
  | .mC => (l) {{(1 : Fin 6)}}> (r)
  | .mD => (l) {{(3 : Fin 6)}}> (r)

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mC, [(.L1, 0)], []⟩

-- ============================================================================
-- Section 2: `evalOneSidedValid` Equivalence, Tape & Bit-Length Algebra
-- ============================================================================

private def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, _)] => true
  | [(.RW, _)] => true
  | (.R0, d₁) :: (.R1, d₂) :: rest =>
      decide (d₁ = 0 ∨ d₂ < 3) && validR ((.R1, d₂) :: rest)
  | (t₁, _) :: (t₂, d₂) :: rest =>
      decide (t₁ ≠ t₂) && validR ((t₂, d₂) :: rest)

private def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [_] => true
  | (.L01, _) :: (.L1, d₂) :: rest =>
      decide (d₂ < 3) && validL ((.L1, d₂) :: rest)
  | (t₁, _) :: (t₂, d₂) :: rest =>
      decide (t₁ ≠ t₂) && validL ((t₂, d₂) :: rest)

private theorem min4_eq_zero (d : ℕ) : min d 4 = 0 ↔ d = 0 := by
  simp only [Nat.min_def]
  split <;> omega

private theorem min4_lt_three (d : ℕ) : min d 4 < 3 ↔ d < 3 := by
  simp only [Nat.min_def]
  split <;> omega

private theorem winOkR_pair (t₁ t₂ : TokR) (d₁ d₂ : ℕ) (o : Option (TokR × WordStackCountTag)) :
    winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) o =
      match t₁, t₂ with
      | .R0, .R1 => decide (d₁ = 0 ∨ d₂ < 3)
      | _, _ => decide (t₁ ≠ t₂) := by
  cases t₁ <;> cases t₂
  · rfl
  · refine Bool.eq_iff_iff.mpr ?_
    simp only [winOkR, tagWordStackCount, decide_eq_true_eq, min4_eq_zero, min4_lt_three]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem winOkL_pair (t₁ t₂ : TokL) (d₁ d₂ : ℕ) (o : Option (TokL × WordStackCountTag)) :
    winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) o =
      match t₁, t₂ with
      | .L01, .L1 => decide (d₂ < 3)
      | _, _ => decide (t₁ ≠ t₂) := by
  cases t₁ <;> cases t₂
  · rfl
  · rfl
  · rfl
  · refine Bool.eq_iff_iff.mpr ?_
    simp only [winOkL, tagWordStackCount, decide_eq_true_eq, min4_lt_three]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem checkTailL_true : ∀ xs : List (TokL × ℕ),
    checkWordStackTail tailOkL xs = true
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => checkTailL_true (y :: rest)

private theorem tailOkR_eq_validR (t : TokR) (d : ℕ) :
    tailOkR (t, tagWordStackCount d) = validR [(t, d)] := by
  cases t <;> rfl

private theorem validR_iff_win_tail : ∀ xs : List (TokR × ℕ),
    validR xs = true ↔
      checkWordStackWindows winOkR xs = true ∧ checkWordStackTail tailOkR xs = true
  | [] => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | [(t, d)] => by
      simp only [checkWordStackWindows, checkWordStackTail, tailOkR_eq_validR, true_and]
  | [(t₁, d₁), (t₂, d₂)] => by
      have hw := winOkR_pair t₁ t₂ d₁ d₂ none
      simp only [checkWordStackWindows, checkWordStackTail, hw, tailOkR_eq_validR]
      cases t₁ <;> cases t₂ <;> simp only [validR, Bool.and_eq_true]
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := validR_iff_win_tail ((t₂, d₂) :: (t₃, d₃) :: rest)
      have hw := winOkR_pair t₁ t₂ d₁ d₂ (some (t₃, tagWordStackCount d₃))
      have hwin : checkWordStackWindows winOkR ((t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest) =
          (winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) (some (t₃, tagWordStackCount d₃)) &&
            checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) := rfl
      have htail : checkWordStackTail tailOkR ((t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest) =
          checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest) := rfl
      rw [hwin, htail, hw]
      cases t₁ <;> cases t₂
      · change (decide (TokR.R0 ≠ TokR.R0) && validR ((.R0, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (d₁ = 0 ∨ d₂ < 3) && validR ((.R1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokR.R0 ≠ TokR.RW) && validR ((.RW, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokR.R1 ≠ TokR.R0) && validR ((.R0, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokR.R1 ≠ TokR.R1) && validR ((.R1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokR.R1 ≠ TokR.RW) && validR ((.RW, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokR.RW ≠ TokR.R0) && validR ((.R0, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokR.RW ≠ TokR.R1) && validR ((.R1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokR.RW ≠ TokR.RW) && validR ((.RW, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]

private theorem validL_iff_win : ∀ xs : List (TokL × ℕ),
    validL xs = true ↔ checkWordStackWindows winOkL xs = true
  | [] => Iff.rfl
  | [(_, _)] => Iff.rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      have hw := winOkL_pair t₁ t₂ d₁ d₂ none
      simp only [checkWordStackWindows, hw]
      cases t₁ <;> cases t₂ <;> simp only [validL, Bool.and_true]
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := validL_iff_win ((t₂, d₂) :: (t₃, d₃) :: rest)
      have hw := winOkL_pair t₁ t₂ d₁ d₂ (some (t₃, tagWordStackCount d₃))
      have hwin : checkWordStackWindows winOkL ((t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest) =
          (winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) (some (t₃, tagWordStackCount d₃)) &&
            checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) := rfl
      rw [hwin, hw]
      cases t₁ <;> cases t₂
      · change (decide (TokL.L1 ≠ TokL.L1) && validL ((.L1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokL.L1 ≠ TokL.L01) && validL ((.L01, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokL.L1 ≠ TokL.L5) && validL ((.L5, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (d₂ < 3) && validL ((.L1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokL.L01 ≠ TokL.L01) && validL ((.L01, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokL.L01 ≠ TokL.L5) && validL ((.L5, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokL.L5 ≠ TokL.L1) && validL ((.L1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokL.L5 ≠ TokL.L01) && validL ((.L01, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokL.L5 ≠ TokL.L5) && validL ((.L5, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]

private theorem evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ validL s.L = true ∧ validR s.R = true := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  simp only [guardSpec, evalOneSidedDfa, trivialDfaND, ite_true, true_and, and_true]
  constructor
  · rintro ⟨hwL, hwR, htL, htR⟩
    exact ⟨(validL_iff_win s.L).mpr hwL, (validR_iff_win_tail s.R).mpr ⟨hwR, htR⟩⟩
  · rintro ⟨hL, hR⟩
    rcases (validR_iff_win_tail s.R).mp hR with ⟨hwR, htR⟩
    exact ⟨(validL_iff_win s.L).mp hL, hwR, checkTailL_true s.L, htR⟩

private theorem validR_tail {a : TokR × ℕ} {xs : List (TokR × ℕ)}
    (h : validR (a :: xs) = true) : validR xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest =>
      rcases a with ⟨t₁, d₁⟩; rcases b with ⟨t₂, d₂⟩
      cases t₁ <;> cases t₂ <;> simp only [validR, Bool.and_eq_true] at h
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2

private theorem validL_tail {a : TokL × ℕ} {xs : List (TokL × ℕ)}
    (h : validL (a :: xs) = true) : validL xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest =>
      rcases a with ⟨t₁, d₁⟩; rcases b with ⟨t₂, d₂⟩
      cases t₁ <;> cases t₂ <;> simp only [validL, Bool.and_eq_true] at h
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2
      · exact h.2

private theorem validR_ne_head {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  cases t₁ <;> cases t₂ <;> simp [validR] at h ⊢

private theorem validL_ne_head {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  cases t₁ <;> cases t₂ <;> simp [validL] at h ⊢

private theorem validR_D0_D1_bound {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R0, d₁) :: (.R1, d₂) :: rest) = true) : d₁ = 0 ∨ d₂ < 3 := by
  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem validL_N01_N1_bound {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L01, d₁) :: (.L1, d₂) :: rest) = true) : d₂ < 3 := by
  simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem validR_dec {t : TokR} {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t, d + 1) :: rest) = true) : validR ((t, d) :: rest) = true := by
  cases rest with
  | nil => cases t <;> exact h
  | cons b rs =>
      rcases b with ⟨t₂, d₂⟩
      cases t <;> cases t₂
      · exact h
      · simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨Or.inr (by omega), h.2⟩
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h

private theorem validL_dec {t : TokL} {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t, d + 1) :: rest) = true) : validL ((t, d) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons b rs =>
      rcases b with ⟨t₂, d₂⟩
      cases t <;> cases t₂ <;> exact h

private theorem list_pow_zero (w : List (Fin 2)) : w ^ 0 = [] := rfl
private theorem list_pow_one (w : List (Fin 2)) : w ^ 1 = w := List.append_nil w
private theorem list_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl

private theorem list_pow_add (w : List (Fin 2)) (a b : ℕ) : w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => simp only [Nat.zero_add, list_pow_zero, List.nil_append]
  | succ a ih => rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

private theorem len_list_pow (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp only [list_pow_zero, List.length_nil, Nat.zero_mul]
  | succ n ih =>
      rw [list_pow_succ_left, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private theorem zero_cons_default_lb :
    ((0 : Fin 2) >> (default : ListBlank (Fin 2))) = default := by
  ext i; cases i <;> rfl

private theorem zeros_pow_default_lb (n : ℕ) :
    ((([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2))) = default := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      simp only [ListBlank.append, ih, zero_cons_default_lb]

private theorem cons_inj_lb {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : (a >> t₁) = (b >> t₂)) : a = b ∧ t₁ = t₂ := by
  refine ⟨?_, ?_⟩
  · have h0 := congrArg ListBlank.head h
    simpa only [ListBlank.head_cons] using h0
  · have ht := congrArg ListBlank.tail h
    simpa only [ListBlank.tail_cons] using ht

private theorem listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private theorem default_head : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem default_tail : (default : ListBlank (Fin 2)).tail = default := rfl
private theorem encR_nil : encGuardedHalf specR [] = default := rfl
private theorem encL_nil : encGuardedHalf specL [] = default := rfl

private theorem lb_pow_0_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_1_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_01_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_W_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_N5_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl

private theorem encR_R0 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: xs) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  simp only [encGuardedHalf, specR, Nat.one_mul]

private theorem encR_R1 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: xs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  simp only [encGuardedHalf, specR, Nat.one_mul]

private theorem encR_RW (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RW, d) :: xs) =
      (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  simp only [encGuardedHalf, specR, Nat.one_mul]

private theorem encL_L1 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: xs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  simp only [encGuardedHalf, specL, Nat.one_mul]

private theorem encL_L01 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: xs) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  simp only [encGuardedHalf, specL, Nat.one_mul]

private theorem encL_L5 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L5, d) :: xs) =
      (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  simp only [encGuardedHalf, specL, Nat.one_mul]

private theorem frameLenR_R0 (d : ℕ) : guardedFrameBitLen specR (.R0, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem frameLenR_R1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem frameLenR_RW (d : ℕ) : guardedFrameBitLen specR (.RW, d) = 6 * (d + 1) := by
  change 6 * (1 * d + 1) = 6 * (d + 1); omega
private theorem frameLenL_L1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem frameLenL_L01 (d : ℕ) : guardedFrameBitLen specL (.L01, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega
private theorem frameLenL_L5 (d : ℕ) : guardedFrameBitLen specL (.L5, d) = 6 * (d + 1) := by
  change 6 * (1 * d + 1) = 6 * (d + 1); omega

private theorem stackLen_append {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) :
    guardedStackBitLen spec (u ++ v) = guardedStackBitLen spec u + guardedStackBitLen spec v := by
  induction u with
  | nil => simp only [List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, guardedStackBitLen_nil, guardedStackBitLen_cons, ih, Nat.add_assoc]

-- ============================================================================
-- Section 3: Validity, Encoding, Bit-Length & `HalfUpdate` for Push Helpers
-- ============================================================================

private theorem hu_refl {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_prepend_u {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (u₀ : List (Tok × ℕ))
    (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec (u₀ ++ xs) xs' (guardedStackBitLen spec u₀ + rd) wr p := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, hp⟩ |
    ⟨u, v, t, d, d', rest, rfl, rfl, hst, rfl, rfl, hp⟩
  · refine Or.inl ⟨u₀ ++ u, v, rest, by rw [List.append_assoc], rfl, ?_, rfl, hp⟩
    rw [stackLen_append]
  · refine Or.inr ⟨u₀ ++ u, v, t, d, d', rest, by rw [List.append_assoc], rfl, hst, ?_, rfl, hp⟩
    rw [stackLen_append, Nat.add_assoc]

private theorem hu_prepend_v {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool} (v₀ : List (Tok × ℕ))
    (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec xs (v₀ ++ xs') rd (guardedStackBitLen spec v₀ + wr) p := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, hp⟩ |
    ⟨u, v, t, d, d', rest, rfl, rfl, hst, rfl, rfl, hp⟩
  · refine Or.inl ⟨u, v₀ ++ v, rest, rfl, by rw [List.append_assoc], rfl, ?_, hp⟩
    rw [stackLen_append]
  · refine Or.inr ⟨u, v₀ ++ v, t, d, d', rest, rfl, by rw [List.append_assoc], hst, rfl, ?_, hp⟩
    rw [stackLen_append, Nat.add_assoc]

-- ----- Dense side `R` push helpers -----

private theorem validR_pushR1 (n : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR1 n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              simp only [pushR1, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | RW =>
              simp only [pushR1, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | R1 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simpa only [pushR1, validR] using h

private theorem enc_pushR1 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR1 n xs) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushR1, encR_R1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 => simp only [pushR1, encR_R1]
          | RW => simp only [pushR1, encR_R1]
          | R1 =>
              simp only [pushR1, encR_R1]
              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d + 1) = d + n + 1 + 1 by omega]

private theorem bitlen_pushR1 (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR1 n xs) = n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp only [pushR1, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => simp only [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 => simp only [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]
          | RW => simp only [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]
          | R1 => simp only [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]; omega

private theorem halfUpdate_pushR1 (n : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushR1 n xs) 0 n false := by
  cases n with
  | zero => exact hu_refl specR xs
  | succ n =>
      cases xs with
      | nil =>
          exact Or.inl ⟨[], [(.R1, n)], [], rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              exact Or.inl ⟨[], [(.R1, n)], (.R0, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl⟩
          | RW =>
              exact Or.inl ⟨[], [(.R1, n)], (.RW, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl⟩
          | R1 =>
              exact Or.inr ⟨[], [], .R1, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem validR_pushRW (n : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushRW n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              simp only [pushRW, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | R1 =>
              simp only [pushRW, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | RW =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simpa only [pushRW, validR] using h

private theorem enc_pushRW (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRW n xs) =
      (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushRW, encR_RW]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 => simp only [pushRW, encR_RW]
          | R1 => simp only [pushRW, encR_RW]
          | RW =>
              simp only [pushRW, encR_RW]
              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d + 1) = d + n + 1 + 1 by omega]

private theorem bitlen_pushRW (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushRW n xs) = 6 * n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp only [pushRW, Nat.mul_zero, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => simp only [pushRW, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 => simp only [pushRW, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW]
          | R1 => simp only [pushRW, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW]
          | RW => simp only [pushRW, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW]; omega

private theorem halfUpdate_pushRW (n : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushRW n xs) 0 (6 * n) false := by
  cases n with
  | zero => exact hu_refl specR xs
  | succ n =>
      cases xs with
      | nil =>
          exact Or.inl ⟨[], [(.RW, n)], [], rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW, Nat.add_zero], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              exact Or.inl ⟨[], [(.RW, n)], (.R0, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW, Nat.add_zero], rfl⟩
          | R1 =>
              exact Or.inl ⟨[], [(.RW, n)], (.R1, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW, Nat.add_zero], rfl⟩
          | RW =>
              exact Or.inr ⟨[], [], .RW, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem pushRW_head_is_RW (n : ℕ) (xs : List (TokR × ℕ)) :
    ∃ d rest, pushRW (n + 1) xs = (.RW, d) :: rest := by
  cases xs with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 => exact ⟨n, (.R0, d) :: rest, rfl⟩
      | R1 => exact ⟨n, (.R1, d) :: rest, rfl⟩
      | RW => exact ⟨d + n + 1, rest, rfl⟩

private theorem validR_cons_R0_before_body (n : ℕ) {body : List (TokR × ℕ)}
    (hb : validR body = true) (hhead : ∃ d rest, body = (.RW, d) :: rest) :
    validR (match n with | 0 => body | m + 1 => (.R0, m) :: body) = true := by
  cases n with
  | zero => exact hb
  | succ m =>
      rcases hhead with ⟨d, rest, rfl⟩
      simp only [validR, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, hb⟩

private theorem enc_cons_R0_before_body (n : ℕ) (body : List (TokR × ℕ)) :
    encGuardedHalf specR (match n with | 0 => body | m + 1 => (.R0, m) :: body) =
      (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specR body := by
  cases n with
  | zero => rfl
  | succ m => simp only [encR_R0]

private theorem bitlen_cons_R0_before_body (n : ℕ) (body : List (TokR × ℕ)) :
    guardedStackBitLen specR (match n with | 0 => body | m + 1 => (.R0, m) :: body) =
      n + guardedStackBitLen specR body := by
  cases n with
  | zero => simp only [Nat.zero_add]
  | succ m => simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]

private theorem validR_pushR0 (n : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR0 n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              cases rest with
              | nil => simp only [validR] at h; cases h
              | cons r₂ tail =>
                  rcases r₂ with ⟨t₂, k₂⟩
                  cases t₂ with
                  | R0 => exfalso; exact validR_ne_head h rfl
                  | RW =>
                      cases d <;> simpa only [pushR0, validR] using h
                  | R1 =>
                      cases d with
                      | zero =>
                          match k₂ with
                          | 0 | 1 | 2 =>
                              simp only [pushR0, validR, Bool.and_eq_true, decide_eq_true_eq]
                              exact ⟨Or.inr (by omega), validR_tail h⟩
                          | k + 3 =>
                              simp only [pushR0]
                              exact validR_cons_R0_before_body n
                                (validR_pushRW 1 (validR_pushR1 k (validR_tail (validR_tail h))))
                                (pushRW_head_is_RW 0 _)
                      | succ d' =>
                          have hbd := validR_D0_D1_bound h
                          have hk3 : k₂ < 3 := by omega
                          simp only [pushR0, validR, Bool.and_eq_true, decide_eq_true_eq]
                          exact ⟨Or.inr hk3, validR_tail h⟩
          | RW =>
              simp only [pushR0, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | R1 =>
              cases n with
              | zero =>
                  simp only [pushR0, validR, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨Or.inl trivial, h⟩
              | succ n' =>
                  match d with
                  | 0 | 1 | 2 =>
                      simp only [pushR0, validR, Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨Or.inr (by omega), h⟩
                  | k + 3 =>
                      simp only [pushR0]
                      exact validR_cons_R0_before_body n'
                        (validR_pushRW 1 (validR_pushR1 k (validR_tail h)))
                        (pushRW_head_is_RW 0 _)

private theorem enc_pushR0 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR0 n xs) =
      (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushR0, encR_nil, zeros_pow_default_lb]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              cases d with
              | zero =>
                  cases rest with
                  | nil =>
                      simp only [pushR0, encR_R0]
                      rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + 1 = 0 + n + 1 + 1 by omega]
                  | cons r₂ tail =>
                      rcases r₂ with ⟨t₂, k₂⟩
                      cases t₂ with
                      | R0 =>
                          simp only [pushR0]
                          rw [encR_R0 (0 + n + 1), encR_R0 0, ← append_assoc_lb, ← list_pow_add,
                            show (n + 1) + (0 + 1) = 0 + n + 1 + 1 by omega]
                      | RW =>
                          simp only [pushR0, encR_R0]
                          rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + 1 = 0 + n + 1 + 1 by omega]
                      | R1 =>
                          match k₂ with
                          | 0 | 1 | 2 =>
                              simp only [pushR0, encR_R0]
                              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + 1 = 0 + n + 1 + 1 by omega]
                          | k + 3 =>
                              simp only [pushR0, enc_cons_R0_before_body, enc_pushRW, enc_pushR1,
                                encR_R0, encR_R1, list_pow_one]
                              rw [show k + 3 + 1 = 4 + k by omega, list_pow_add ([1] : List (Fin 2)) 4 k,
                                ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb,
                                ← list_pow_add, show (n + 1) + (0 + 1) = n + 2 by omega,
                                list_pow_add ([0] : List (Fin 2)) n 2]
                              simp only [List.append_assoc]; rfl
              | succ d' =>
                  simp only [pushR0, encR_R0]
                  rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d' + 1 + 1) = d' + 1 + n + 1 + 1 by omega]
          | RW => simp only [pushR0, encR_R0]
          | R1 =>
              cases n with
              | zero => simp only [pushR0, encR_R0]
              | succ n' =>
                  match d with
                  | 0 | 1 | 2 => simp only [pushR0, encR_R0]
                  | k + 3 =>
                      simp only [pushR0, enc_cons_R0_before_body, enc_pushRW, enc_pushR1,
                        encR_R1, list_pow_one]
                      rw [show k + 3 + 1 = 4 + k by omega, list_pow_add ([1] : List (Fin 2)) 4 k,
                        list_pow_add ([0] : List (Fin 2)) n' 2,
                        ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb]
                      simp only [List.append_assoc]; rfl

private theorem bitlen_pushR0_ne_nil (n : ℕ) {xs : List (TokR × ℕ)} (hne : xs ≠ []) :
    guardedStackBitLen specR (pushR0 n xs) = n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp only [pushR0, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => exact absurd rfl hne
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              cases d with
              | zero =>
                  cases rest with
                  | nil => simp only [pushR0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]; omega
                  | cons r₂ tail =>
                      rcases r₂ with ⟨t₂, k₂⟩
                      cases t₂ with
                      | R0 => simp only [pushR0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]; omega
                      | RW => simp only [pushR0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]; omega
                      | R1 =>
                          match k₂ with
                          | 0 | 1 | 2 => simp only [pushR0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]; omega
                          | k + 3 =>
                              simp only [pushR0, bitlen_cons_R0_before_body, bitlen_pushRW, bitlen_pushR1,
                                guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, frameLenR_R1]
                              omega
              | succ d' => simp only [pushR0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]; omega
          | RW => simp only [pushR0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]
          | R1 =>
              cases n with
              | zero => simp only [pushR0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]
              | succ n' =>
                  match d with
                  | 0 | 1 | 2 => simp only [pushR0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]
                  | k + 3 =>
                      simp only [pushR0, bitlen_cons_R0_before_body, bitlen_pushRW, bitlen_pushR1,
                        guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]
                      omega

private theorem hu_cons_R0_body (n : ℕ) (body : List (TokR × ℕ))
    {xs : List (TokR × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate specR xs body rd wr p) :
    HalfUpdate specR xs (match n with | 0 => body | m + 1 => (.R0, m) :: body) rd (n + wr) p := by
  cases n with
  | zero => simpa only [Nat.zero_add] using h
  | succ m =>
      have h' := hu_prepend_v specR [(.R0, m)] h
      simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero] using h'

private theorem pushR0_not_head_R1 (n : ℕ) (xs : List (TokR × ℕ)) :
    ∀ k r, pushR0 (n + 1) xs ≠ (.R1, k) :: r := by
  intro k r h
  cases xs with
  | nil => simp only [pushR0] at h; cases h
  | cons a rest =>
      rcases a with ⟨t, d⟩
      cases t with
      | R0 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp only [pushR0] at h; cases h
              | cons a₂ tail =>
                  rcases a₂ with ⟨t₂, k₂⟩
                  cases t₂ with
                  | R0 => simp only [pushR0] at h; cases h
                  | RW => simp only [pushR0] at h; cases h
                  | R1 =>
                      match k₂ with
                      | 0 | 1 | 2 => simp only [pushR0] at h; cases h
                      | j + 3 =>
                          simp only [pushR0] at h
                          cases n with
                          | zero =>
                              rcases pushRW_head_is_RW 0 (pushR1 j tail) with ⟨dw, rw', hdw⟩
                              rw [hdw] at h; cases h
                          | succ m => cases h
          | succ d' => simp only [pushR0] at h; cases h
      | RW => simp only [pushR0] at h; cases h
      | R1 =>
          cases n with
          | zero => simp only [pushR0] at h; cases h
          | succ n' =>
              match d with
              | 0 | 1 | 2 => simp only [pushR0] at h; cases h
              | j + 3 =>
                  simp only [pushR0] at h
                  cases n' with
                  | zero =>
                      rcases pushRW_head_is_RW 0 (pushR1 j rest) with ⟨dw, rw', hdw⟩
                      rw [hdw] at h; cases h
                  | succ m => cases h

private theorem halfUpdate_pushR0 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ n + 5 ∧
      HalfUpdate specR xs (pushR0 n xs) rd wr peel ∧
      (peel = true → 1 ≤ n ∧ xs ≠ []) := by
  cases n with
  | zero => exact ⟨0, 0, false, by omega, by omega, hu_refl specR xs, by simp⟩
  | succ n =>
      cases xs with
      | nil => exact ⟨0, 0, false, by omega, by omega, hu_refl specR [], by simp⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 =>
              cases d with
              | zero =>
                  cases rest with
                  | nil => simp only [validR] at hv; cases hv
                  | cons r₂ tail =>
                      rcases r₂ with ⟨t₂, k₂⟩
                      cases t₂ with
                      | R0 => exfalso; exact validR_ne_head hv rfl
                      | RW =>
                          refine ⟨0, n + 1, false, by omega, by omega,
                            Or.inr ⟨[], [], .R0, 0, 0 + n + 1, (.RW, k₂) :: tail, rfl, rfl, by decide,
                              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                              by symm; simp only [decide_eq_false_iff_not]; omega⟩, by simp⟩
                      | R1 =>
                          match k₂ with
                          | 0 | 1 | 2 =>
                              refine ⟨0, n + 1, false, by omega, by omega,
                                Or.inr ⟨[], [], .R0, 0, 0 + n + 1, (.R1, _) :: tail, rfl, rfl, by decide,
                                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                                  by symm; simp only [decide_eq_false_iff_not]; omega⟩, by simp⟩
                          | 3 =>
                              have hbody : HalfUpdate specR ((.R0, 0) :: (.R1, 3) :: tail)
                                  (pushRW 1 tail) 5 6 false := by
                                have h1 := hu_prepend_u specR [(.R0, 0), (.R1, 3)] (halfUpdate_pushRW 1 tail)
                                simpa only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                  frameLenR_R0, frameLenR_R1, Nat.add_zero] using h1
                              refine ⟨5, n + 6, false, by omega, by omega, ?_, by simp⟩
                              simp only [pushR0, pushR1]
                              exact hu_cons_R0_body n (pushRW 1 tail) hbody
                          | k + 4 =>
                              have hno : ∀ k' r', tail ≠ (.R1, k') :: r' := by
                                intro k' r' heq; subst heq; exact validR_ne_head (validR_tail hv) rfl
                              have hpush1 : pushR1 (k + 1) tail = (.R1, k) :: tail := by
                                cases tail with
                                | nil => rfl
                                | cons a as =>
                                    rcases a with ⟨ta, da⟩
                                    cases ta with
                                    | R1 => exact absurd rfl (hno da as)
                                    | R0 => rfl
                                    | RW => rfl
                              have hbody : HalfUpdate specR ((.R0, 0) :: (.R1, k + 4) :: tail)
                                  ((.RW, 0) :: (.R1, k) :: tail) 5 6 true :=
                                Or.inr ⟨[(.R0, 0)], [(.RW, 0)], .R1, k + 4, k, tail, rfl, rfl, by decide,
                                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                                    List.length_cons, List.length_nil]; omega,
                                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                                    List.length_cons, List.length_nil]; omega,
                                  by symm; simp only [decide_eq_true_eq]; omega⟩
                              refine ⟨5, n + 6, true, by omega, by omega, ?_, fun _ => ⟨by omega, by simp⟩⟩
                              simp only [pushR0]; rw [hpush1]; simp only [pushRW]
                              exact hu_cons_R0_body n ((.RW, 0) :: (.R1, k) :: tail) hbody
              | succ d' =>
                  refine ⟨0, n + 1, false, by omega, by omega,
                    Or.inr ⟨[], [], .R0, d' + 1, d' + 1 + n + 1, rest, rfl, rfl, by decide,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                      by symm; simp only [decide_eq_false_iff_not]; omega⟩, by simp⟩
          | RW =>
              refine ⟨0, n + 1, false, by omega, by omega,
                Or.inl ⟨[], [(.R0, n)], (.RW, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero], rfl⟩, by simp⟩
          | R1 =>
              cases n with
              | zero =>
                  refine ⟨0, 1, false, by omega, by omega,
                    Or.inl ⟨[], [(.R0, 0)], (.R1, d) :: rest, rfl, rfl, rfl,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero], rfl⟩, by simp⟩
              | succ n' =>
                  match d with
                  | 0 | 1 | 2 =>
                      refine ⟨0, n' + 2, false, by omega, by omega,
                        Or.inl ⟨[], [(.R0, n' + 1)], (.R1, _) :: rest, rfl, rfl, rfl,
                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero], rfl⟩, by simp⟩
                  | 3 =>
                      have hbody : HalfUpdate specR ((.R1, 3) :: rest) (pushRW 1 rest) 4 6 false := by
                        have h1 := hu_prepend_u specR [(.R1, 3)] (halfUpdate_pushRW 1 rest)
                        simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using h1
                      refine ⟨4, n' + 6, false, by omega, by omega, ?_, by simp⟩
                      simp only [pushR0, pushR1]
                      exact hu_cons_R0_body n' (pushRW 1 rest) hbody
                  | k + 4 =>
                      have hno : ∀ k' r', rest ≠ (.R1, k') :: r' := by
                        intro k' r' heq; subst heq; exact validR_ne_head hv rfl
                      have hpush1 : pushR1 (k + 1) rest = (.R1, k) :: rest := by
                        cases rest with
                        | nil => rfl
                        | cons a as =>
                            rcases a with ⟨ta, da⟩
                            cases ta with
                            | R1 => exact absurd rfl (hno da as)
                            | R0 => rfl
                            | RW => rfl
                      have hbody : HalfUpdate specR ((.R1, k + 4) :: rest)
                          ((.RW, 0) :: (.R1, k) :: rest) 4 6 true :=
                        Or.inr ⟨[], [(.RW, 0)], .R1, k + 4, k, rest, rfl, rfl, by decide,
                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                            List.length_cons, List.length_nil]; omega,
                          by symm; simp only [decide_eq_true_eq]; omega⟩
                      refine ⟨4, n' + 6, true, by omega, by omega, ?_, fun _ => ⟨by omega, by simp⟩⟩
                      simp only [pushR0]; rw [hpush1]; simp only [pushRW]
                      exact hu_cons_R0_body n' ((.RW, 0) :: (.R1, k) :: rest) hbody

private theorem pushR1_pushR0_eq (a b : ℕ) (xs : List (TokR × ℕ)) :
    pushR1 (a + 1) (pushR0 (b + 1) xs) = (.R1, a) :: pushR0 (b + 1) xs := by
  have hno := pushR0_not_head_R1 b xs
  cases h : pushR0 (b + 1) xs with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => exact absurd h (hno d rest)
      | R0 => rfl
      | RW => rfl

private theorem halfUpdate_pushR1_pushR0 (a b : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ a + 1 + (b + 1) + 5 ∧
      HalfUpdate specR xs (pushR1 (a + 1) (pushR0 (b + 1) xs)) rd wr peel ∧
      (peel = true → xs ≠ []) := by
  rcases halfUpdate_pushR0 (b + 1) hv with ⟨rd, wr, peel, hrd, hwr, hu, hpeel⟩
  rw [pushR1_pushR0_eq]
  have hu' := hu_prepend_v specR [(.R1, a)] hu
  refine ⟨rd, a + 1 + wr, peel, hrd, by omega, ?_, fun hp => (hpeel hp).2⟩
  simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using hu'

private theorem validR_pushR10_00_rep (m : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR10_00_rep m xs) = true := by
  induction m with
  | zero => exact h
  | succ m ih => exact validR_pushR1 10 (validR_pushR0 2 ih)

private theorem enc_pushR10_00_rep (m : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR10_00_rep m xs) =
      (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ m) +> encGuardedHalf specR xs := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [pushR10_00_rep, enc_pushR1, enc_pushR0, ih]
      rw [list_pow_succ_left, append_assoc_lb, ← append_assoc_lb]
      rfl

private def repRW1 : ℕ → List (TokR × ℕ)
  | 0 => []
  | m + 1 => (.RW, 0) :: (.R1, 5) :: repRW1 m

private theorem bitlen_repRW1 (m : ℕ) :
    guardedStackBitLen specR (repRW1 m) = 12 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [repRW1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW, frameLenR_R1, ih]
      omega

private theorem pushR1_repRW1_pushR0 (a m : ℕ) (xs : List (TokR × ℕ)) :
    pushR1 (a + 1) (repRW1 m ++ pushR0 2 xs) = (.R1, a) :: (repRW1 m ++ pushR0 2 xs) := by
  cases m with
  | zero => exact pushR1_pushR0_eq a 1 xs
  | succ _ => rfl

private theorem pushR10_00_rep_closed (m : ℕ) (xs : List (TokR × ℕ)) :
    pushR10_00_rep (m + 1) xs = (.R1, 9) :: (repRW1 m ++ pushR0 2 xs) := by
  induction m with
  | zero =>
      simp only [pushR10_00_rep, repRW1, List.nil_append]
      exact pushR1_pushR0_eq 9 1 xs
  | succ m ih =>
      change pushR1 10 (pushR0 2 (pushR10_00_rep (m + 1) xs)) = _
      rw [ih]
      change pushR1 10 (pushRW 1 (pushR1 6 (repRW1 m ++ pushR0 2 xs))) = _
      rw [pushR1_repRW1_pushR0 5 m xs]
      rfl

private theorem halfUpdate_pushR10_00_rep (m : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ 12 * (m + 1) + 5 ∧
      HalfUpdate specR xs (pushR10_00_rep (m + 1) xs) rd wr peel ∧
      (peel = true → xs ≠ []) := by
  rcases halfUpdate_pushR0 2 hv with ⟨rd, wr, peel, hrd, hwr, hu, hpeel⟩
  rw [pushR10_00_rep_closed]
  have hu' := hu_prepend_v specR ((.R1, 9) :: repRW1 m) hu
  refine ⟨rd, 10 + 12 * m + wr, peel, hrd, by omega, ?_, fun hp => (hpeel hp).2⟩
  simpa only [List.cons_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, bitlen_repRW1] using hu'

private theorem bitlen_pushR10_00_rep_ne_nil (m : ℕ) {xs : List (TokR × ℕ)} (hne : xs ≠ []) :
    guardedStackBitLen specR (pushR10_00_rep m xs) = 12 * m + guardedStackBitLen specR xs := by
  cases m with
  | zero => simp only [pushR10_00_rep, Nat.mul_zero, Nat.zero_add]
  | succ m =>
      rw [pushR10_00_rep_closed]
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, stackLen_append, bitlen_repRW1,
        bitlen_pushR0_ne_nil 2 hne]
      omega

private theorem halfUpdate_pushR10_00_rep_odd (m : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ 12 * m + 11 ∧
      HalfUpdate specR xs (pushR1 1 (pushR0 5 (pushR10_00_rep m xs))) rd wr peel ∧
      (peel = true → xs ≠ []) := by
  cases m with
  | zero =>
      rcases halfUpdate_pushR1_pushR0 0 4 hv with ⟨rd, wr, peel, hrd, hwr, hu, hp⟩
      exact ⟨rd, wr, peel, hrd, by omega, hu, hp⟩
  | succ m' =>
      rcases halfUpdate_pushR0 2 hv with ⟨rd, wr, peel, hrd, hwr, hu, hp⟩
      have heq : pushR1 1 (pushR0 5 (pushR10_00_rep (m' + 1) xs)) =
          [(.R1, 0), (.R0, 2), (.RW, 0), (.R1, 5)] ++ (repRW1 m' ++ pushR0 2 xs) := by
        rw [pushR10_00_rep_closed]
        change pushR1 1 ((.R0, 2) :: pushRW 1 (pushR1 6 (repRW1 m' ++ pushR0 2 xs))) = _
        rw [pushR1_repRW1_pushR0 5 m' xs]
        rfl
      rw [heq, ← List.append_assoc]
      have hu' := hu_prepend_v specR ([(.R1, 0), (.R0, 2), (.RW, 0), (.R1, 5)] ++ repRW1 m') hu
      refine ⟨rd, 16 + 12 * m' + wr, peel, hrd, by omega, ?_, fun h => (hp h).2⟩
      simpa only [stackLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R0,
        frameLenR_RW, bitlen_repRW1, Nat.add_zero] using hu'

private theorem validR_consR1Rem (rem : ℕ) {rest : List (TokR × ℕ)}
    (hrest : validR rest = true) (hno : ∀ d r, rest ≠ (.R1, d) :: r) :
    validR (consR1Rem rem rest) = true := by
  cases rem with
  | zero => exact hrest
  | succ r =>
      cases rest with
      | nil => rfl
      | cons a rest' =>
          rcases a with ⟨t, k⟩
          cases t with
          | R1 => exact absurd rfl (hno k rest')
          | R0 =>
              simp only [consR1Rem, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, hrest⟩
          | RW =>
              simp only [consR1Rem, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, hrest⟩

private theorem enc_consR1Rem (rem : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR (consR1Rem rem rest) =
      (([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest := by
  cases rem with
  | zero => rfl
  | succ r => simp only [consR1Rem, encR_R1]

private theorem pushR1_pushR0_pushR1_eq (a : ℕ) (xs : List (TokR × ℕ)) :
    pushR1 1 (pushR0 1 (pushR1 (a + 1) xs)) = (.R1, 0) :: (.R0, 0) :: pushR1 (a + 1) xs := by
  cases xs with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t <;> rfl

-- ----- Nowhere-dense side `L` push helpers -----

private theorem validL_pushL1 (n : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL1 n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              simp only [pushL1, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | L5 =>
              simp only [pushL1, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | L1 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simpa only [pushL1, validL] using h

private theorem enc_pushL1 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL1 n xs) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushL1, encL_L1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 => simp only [pushL1, encL_L1]
          | L5 => simp only [pushL1, encL_L1]
          | L1 =>
              simp only [pushL1, encL_L1]
              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d + 1) = d + n + 1 + 1 by omega]

private theorem bitlen_pushL1 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL1 n xs) = n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp only [pushL1, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => simp only [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 => simp only [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]
          | L5 => simp only [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]
          | L1 => simp only [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]; omega

private theorem halfUpdate_pushL1 (n : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushL1 n xs) 0 n false := by
  cases n with
  | zero => exact hu_refl specL xs
  | succ n =>
      cases xs with
      | nil =>
          exact Or.inl ⟨[], [(.L1, n)], [], rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              exact Or.inl ⟨[], [(.L1, n)], (.L01, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl⟩
          | L5 =>
              exact Or.inl ⟨[], [(.L1, n)], (.L5, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl⟩
          | L1 =>
              exact Or.inr ⟨[], [], .L1, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem validL_pushL5 (n : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL5 n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushL5, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | L01 =>
              simp only [pushL5, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | L5 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simpa only [pushL5, validL] using h

private theorem enc_pushL5 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL5 n xs) =
      (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushL5, encL_L5]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 => simp only [pushL5, encL_L5]
          | L01 => simp only [pushL5, encL_L5]
          | L5 =>
              simp only [pushL5, encL_L5]
              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d + 1) = d + n + 1 + 1 by omega]

private theorem bitlen_pushL5 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL5 n xs) = 6 * n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp only [pushL5, Nat.mul_zero, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => simp only [pushL5, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 => simp only [pushL5, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5]
          | L01 => simp only [pushL5, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5]
          | L5 => simp only [pushL5, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5]; omega

private theorem halfUpdate_pushL5 (n : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushL5 n xs) 0 (6 * n) false := by
  cases n with
  | zero => exact hu_refl specL xs
  | succ n =>
      cases xs with
      | nil =>
          exact Or.inl ⟨[], [(.L5, n)], [], rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5, Nat.add_zero], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 =>
              exact Or.inl ⟨[], [(.L5, n)], (.L1, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5, Nat.add_zero], rfl⟩
          | L01 =>
              exact Or.inl ⟨[], [(.L5, n)], (.L01, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5, Nat.add_zero], rfl⟩
          | L5 =>
              exact Or.inr ⟨[], [], .L5, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem pushL5_head_is_L5 (n : ℕ) (xs : List (TokL × ℕ)) :
    ∃ d rest, pushL5 (n + 1) xs = (.L5, d) :: rest := by
  cases xs with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact ⟨n, (.L1, d) :: rest, rfl⟩
      | L01 => exact ⟨n, (.L01, d) :: rest, rfl⟩
      | L5 => exact ⟨d + n + 1, rest, rfl⟩

private theorem validL_cons_L01_before_body (n : ℕ) {body : List (TokL × ℕ)}
    (hb : validL body = true) (hhead : ∃ d rest, body = (.L5, d) :: rest) :
    validL (match n with | 0 => body | m + 1 => (.L01, m) :: body) = true := by
  cases n with
  | zero => exact hb
  | succ m =>
      rcases hhead with ⟨d, rest, rfl⟩
      simp only [validL, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, hb⟩

private theorem enc_cons_L01_before_body (n : ℕ) (body : List (TokL × ℕ)) :
    encGuardedHalf specL (match n with | 0 => body | m + 1 => (.L01, m) :: body) =
      (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL body := by
  cases n with
  | zero => rfl
  | succ m => simp only [encL_L01]

private theorem bitlen_cons_L01_before_body (n : ℕ) (body : List (TokL × ℕ)) :
    guardedStackBitLen specL (match n with | 0 => body | m + 1 => (.L01, m) :: body) =
      2 * n + guardedStackBitLen specL body := by
  cases n with
  | zero => simp only [Nat.mul_zero, Nat.zero_add]
  | succ m => simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]

private theorem validL_pushL01 (n : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL01 n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simpa only [pushL01, validL] using h
          | L5 =>
              simp only [pushL01, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | L1 =>
              match d with
              | 0 | 1 | 2 =>
                  simp only [pushL01, validL, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by omega, h⟩
              | k + 3 =>
                  simp only [pushL01]
                  exact validL_cons_L01_before_body n
                    (validL_pushL5 1 (validL_pushL1 k (validL_tail h)))
                    (pushL5_head_is_L5 0 _)

private theorem enc_pushL01 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL01 n xs) =
      (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushL01, encL_L01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              simp only [pushL01, encL_L01]
              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d + 1) = d + n + 1 + 1 by omega]
          | L5 => simp only [pushL01, encL_L01]
          | L1 =>
              match d with
              | 0 | 1 | 2 => simp only [pushL01, encL_L01]
              | k + 3 =>
                  simp only [pushL01, enc_cons_L01_before_body, enc_pushL5, enc_pushL1,
                    encL_L1, list_pow_one]
                  rw [show k + 3 + 1 = 4 + k by omega, list_pow_add ([1] : List (Fin 2)) 4 k,
                    list_pow_add ([0, 1] : List (Fin 2)) n 1, list_pow_one,
                    ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb]
                  simp only [List.append_assoc]; rfl

private theorem bitlen_pushL01 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL01 n xs) = 2 * n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp only [pushL01, Nat.mul_zero, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => simp only [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 => simp only [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]; omega
          | L5 => simp only [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]
          | L1 =>
              match d with
              | 0 | 1 | 2 => simp only [pushL01, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]
              | k + 3 =>
                  simp only [pushL01, bitlen_cons_L01_before_body, bitlen_pushL5, bitlen_pushL1,
                    guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]
                  omega

private theorem hu_cons_L01_body (n : ℕ) (body : List (TokL × ℕ))
    {xs : List (TokL × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate specL xs body rd wr p) :
    HalfUpdate specL xs (match n with | 0 => body | m + 1 => (.L01, m) :: body) rd (2 * n + wr) p := by
  cases n with
  | zero => simpa only [Nat.mul_zero, Nat.zero_add] using h
  | succ m =>
      have h' := hu_prepend_v specL [(.L01, m)] h
      simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, Nat.add_zero] using h'

private theorem pushL01_not_head_L1 (n : ℕ) (xs : List (TokL × ℕ)) :
    ∀ k r, pushL01 (n + 1) xs ≠ (.L1, k) :: r := by
  intro k r h
  cases xs with
  | nil => simp only [pushL01] at h; cases h
  | cons a rest =>
      rcases a with ⟨t, d⟩
      cases t with
      | L01 => simp only [pushL01] at h; cases h
      | L5 => simp only [pushL01] at h; cases h
      | L1 =>
          match d with
          | 0 | 1 | 2 => simp only [pushL01] at h; cases h
          | j + 3 =>
              simp only [pushL01] at h
              cases n with
              | zero =>
                  rcases pushL5_head_is_L5 0 (pushL1 j rest) with ⟨d5, r5, hd5⟩
                  rw [hd5] at h; cases h
              | succ m => cases h

private theorem halfUpdate_pushL01 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 4 ∧ wr ≤ 2 * n + 4 ∧
      HalfUpdate specL xs (pushL01 n xs) rd wr peel ∧
      (peel = true → 1 ≤ n) := by
  cases n with
  | zero => exact ⟨0, 0, false, by omega, by omega, hu_refl specL xs, by simp⟩
  | succ n =>
      cases xs with
      | nil =>
          exact ⟨0, 2 * (n + 1), false, by omega, by omega,
            Or.inl ⟨[], [(.L01, n)], [], rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, Nat.add_zero], rfl⟩, by simp⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 =>
              exact ⟨0, 2 * (n + 1), false, by omega, by omega,
                Or.inr ⟨[], [], .L01, d, d + n + 1, rest, rfl, rfl, by decide,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                  by symm; simp only [decide_eq_false_iff_not]; omega⟩, by simp⟩
          | L5 =>
              exact ⟨0, 2 * (n + 1), false, by omega, by omega,
                Or.inl ⟨[], [(.L01, n)], (.L5, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, Nat.add_zero], rfl⟩, by simp⟩
          | L1 =>
              match d with
              | 0 | 1 | 2 =>
                  exact ⟨0, 2 * (n + 1), false, by omega, by omega,
                    Or.inl ⟨[], [(.L01, n)], (.L1, _) :: rest, rfl, rfl, rfl,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, Nat.add_zero], rfl⟩, by simp⟩
              | 3 =>
                  have hbody : HalfUpdate specL ((.L1, 3) :: rest) (pushL5 1 rest) 4 6 false := by
                    have h1 := hu_prepend_u specL [(.L1, 3)] (halfUpdate_pushL5 1 rest)
                    simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using h1
                  refine ⟨4, 2 * n + 6, false, by omega, by omega, ?_, by simp⟩
                  simp only [pushL01, pushL1]
                  exact hu_cons_L01_body n (pushL5 1 rest) hbody
              | k + 4 =>
                  have hno : ∀ k' r', rest ≠ (.L1, k') :: r' := by
                    intro k' r' heq; subst heq; exact validL_ne_head hv rfl
                  have hpush1 : pushL1 (k + 1) rest = (.L1, k) :: rest := by
                    cases rest with
                    | nil => rfl
                    | cons a as =>
                        rcases a with ⟨ta, da⟩
                        cases ta with
                        | L1 => exact absurd rfl (hno da as)
                        | L01 => rfl
                        | L5 => rfl
                  have hbody : HalfUpdate specL ((.L1, k + 4) :: rest)
                      ((.L5, 0) :: (.L1, k) :: rest) 4 6 true :=
                    Or.inr ⟨[], [(.L5, 0)], .L1, k + 4, k, rest, rfl, rfl, by decide,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                        List.length_cons, List.length_nil]; omega,
                      by symm; simp only [decide_eq_true_eq]; omega⟩
                  refine ⟨4, 2 * n + 6, true, by omega, by omega, ?_, fun _ => by omega⟩
                  simp only [pushL01]; rw [hpush1]; simp only [pushL5]
                  exact hu_cons_L01_body n ((.L5, 0) :: (.L1, k) :: rest) hbody

private theorem validL_pushL011 {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL011 xs) = true :=
  validL_pushL01 1 (validL_pushL1 1 h)

private theorem validL_pushL011Rep (q : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL011Rep q xs) = true := by
  induction q with
  | zero => exact h
  | succ _ ih => exact validL_pushL011 ih

private theorem enc_pushL011 (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL011 xs) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs := by
  simp only [pushL011, enc_pushL01, enc_pushL1, list_pow_one]
  rfl

private theorem enc_pushL011Rep (q : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL011Rep q xs) =
      (([0, 1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specL xs := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [pushL011Rep, enc_pushL011, ih]
      rw [list_pow_succ_left, append_assoc_lb]; rfl

private theorem bitlen_pushL011Rep (q : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL011Rep q xs) = 3 * q + guardedStackBitLen specL xs := by
  induction q with
  | zero => simp only [pushL011Rep, Nat.mul_zero, Nat.zero_add]
  | succ q ih =>
      simp only [pushL011Rep, pushL011, bitlen_pushL01, bitlen_pushL1, ih]
      omega

private def repL011 : ℕ → List (TokL × ℕ)
  | 0 => []
  | m + 1 => (.L01, 0) :: (.L1, 0) :: repL011 m

private theorem bitlen_repL011 (m : ℕ) :
    guardedStackBitLen specL (repL011 m) = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [repL011, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, frameLenL_L1, ih]
      omega

private theorem pushL011_not_head_L1 (xs : List (TokL × ℕ)) :
    ∀ k r, pushL011 xs ≠ (.L1, k) :: r :=
  pushL01_not_head_L1 0 (pushL1 1 xs)

private theorem pushL011Rep_closed (m : ℕ) (xs : List (TokL × ℕ)) :
    pushL011Rep (m + 1) xs = repL011 m ++ pushL011 xs := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change pushL011 (pushL011Rep (m + 1) xs) = _
      rw [ih]
      cases m with
      | zero =>
          simp only [repL011, List.nil_append]
          have hno := pushL011_not_head_L1 xs
          cases h : pushL011 xs with
          | nil => rfl
          | cons a as =>
              rcases a with ⟨t, d⟩
              cases t with
              | L1 => exact absurd h (hno d as)
              | L01 => rfl
              | L5 => rfl
      | succ m' => rfl

private theorem halfUpdate_pushL011 {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 3 ∧ wr ≤ 6 ∧
      HalfUpdate specL xs (pushL011 xs) rd wr peel := by
  cases xs with
  | nil =>
      exact ⟨0, 3, false, by omega, by omega,
        Or.inl ⟨[], [(.L01, 0), (.L1, 0)], [], rfl, rfl, rfl,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, frameLenL_L1, Nat.add_zero], rfl⟩⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 =>
          exact ⟨0, 3, false, by omega, by omega,
            Or.inl ⟨[], [(.L01, 0), (.L1, 0)], (.L01, d) :: rest, rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, frameLenL_L1, Nat.add_zero], rfl⟩⟩
      | L5 =>
          exact ⟨0, 3, false, by omega, by omega,
            Or.inl ⟨[], [(.L01, 0), (.L1, 0)], (.L5, d) :: rest, rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, frameLenL_L1, Nat.add_zero], rfl⟩⟩
      | L1 =>
          match d with
          | 0 =>
              exact ⟨0, 3, false, by omega, by omega,
                Or.inr ⟨[], [(.L01, 0)], .L1, 0, 1, rest, rfl, rfl, by decide,
                  by decide, by decide, by decide⟩⟩
          | 1 =>
              exact ⟨0, 3, false, by omega, by omega,
                Or.inr ⟨[], [(.L01, 0)], .L1, 1, 2, rest, rfl, rfl, by decide,
                  by decide, by decide, by decide⟩⟩
          | 2 =>
              have h1 := hu_prepend_u specL [(.L1, 2)] (halfUpdate_pushL5 1 rest)
              refine ⟨3, 6, false, by omega, by omega, ?_⟩
              simpa only [pushL011, pushL1, pushL01, List.singleton_append,
                guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using h1
          | k + 3 =>
              have hno : ∀ k' r', rest ≠ (.L1, k') :: r' := by
                intro k' r' heq; subst heq; exact validL_ne_head hv rfl
              have hpush1 : pushL1 (k + 1) rest = (.L1, k) :: rest := by
                cases rest with
                | nil => rfl
                | cons a as =>
                    rcases a with ⟨ta, da⟩
                    cases ta with
                    | L1 => exact absurd rfl (hno da as)
                    | L01 => rfl
                    | L5 => rfl
              refine ⟨3, 6, true, by omega, by omega, ?_⟩
              change HalfUpdate specL ((.L1, k + 3) :: rest) (pushL01 1 ((.L1, k + 4) :: rest)) 3 6 true
              simp only [pushL01]; rw [hpush1]; simp only [pushL5]
              exact Or.inr ⟨[], [(.L5, 0)], .L1, k + 3, k, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                  List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_true_eq]; omega⟩

private theorem halfUpdate_pushL011Rep (q : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 3 ∧ wr ≤ 3 * q + 3 ∧
      HalfUpdate specL xs (pushL011Rep q xs) rd wr peel ∧
      (peel = true → 1 ≤ q) := by
  cases q with
  | zero => exact ⟨0, 0, false, by omega, by omega, hu_refl specL xs, by simp⟩
  | succ m =>
      rcases halfUpdate_pushL011 hv with ⟨rd, wr, peel, hrd, hwr, hu⟩
      rw [pushL011Rep_closed]
      have hu' := hu_prepend_v specL (repL011 m) hu
      rw [bitlen_repL011] at hu'
      exact ⟨rd, 3 * m + wr, peel, hrd, by omega, hu', fun _ => by omega⟩

private theorem validL_pushL101 {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL101 xs) = true :=
  validL_pushL1 1 (validL_pushL01 1 h)

private theorem validL_pushL101Rep (q : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL101Rep q xs) = true := by
  induction q with
  | zero => exact h
  | succ _ ih => exact validL_pushL101 ih

private theorem enc_pushL101 (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL101 xs) =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs := by
  simp only [pushL101, enc_pushL1, enc_pushL01, list_pow_one]
  rfl

private theorem enc_pushL101Rep (q : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL101Rep q xs) =
      (([1, 0, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specL xs := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [pushL101Rep, enc_pushL101, ih]
      rw [list_pow_succ_left, append_assoc_lb]; rfl

private theorem bitlen_pushL101Rep (q : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL101Rep q xs) = 3 * q + guardedStackBitLen specL xs := by
  induction q with
  | zero => simp only [pushL101Rep, Nat.mul_zero, Nat.zero_add]
  | succ q ih =>
      simp only [pushL101Rep, pushL101, bitlen_pushL1, bitlen_pushL01, ih]
      omega

private def repL101 : ℕ → List (TokL × ℕ)
  | 0 => []
  | m + 1 => (.L1, 0) :: (.L01, 0) :: repL101 m

private theorem bitlen_repL101 (m : ℕ) :
    guardedStackBitLen specL (repL101 m) = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [repL101, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L01, ih]
      omega

private theorem pushL101_eq (xs : List (TokL × ℕ)) :
    pushL101 xs = (.L1, 0) :: pushL01 1 xs := by
  have hno := pushL01_not_head_L1 0 xs
  simp only [pushL101]
  cases h : pushL01 1 xs with
  | nil => rfl
  | cons a as =>
      rcases a with ⟨t, d⟩
      cases t with
      | L1 => exact absurd h (hno d as)
      | L01 => rfl
      | L5 => rfl

private theorem pushL101Rep_closed (m : ℕ) (xs : List (TokL × ℕ)) :
    pushL101Rep (m + 1) xs = repL101 m ++ ((.L1, 0) :: pushL01 1 xs) := by
  induction m with
  | zero => exact pushL101_eq xs
  | succ m ih =>
      change pushL101 (pushL101Rep (m + 1) xs) = _
      rw [ih]
      cases m <;> rfl

private theorem halfUpdate_pushL101Rep (q : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 4 ∧ wr ≤ 3 * q + 4 ∧
      HalfUpdate specL xs (pushL101Rep q xs) rd wr peel ∧
      (peel = true → 1 ≤ q) := by
  cases q with
  | zero => exact ⟨0, 0, false, by omega, by omega, hu_refl specL xs, by simp⟩
  | succ m =>
      rcases halfUpdate_pushL01 1 hv with ⟨rd, wr, peel, hrd, hwr, hu, _⟩
      rw [pushL101Rep_closed]
      have hu1 := hu_prepend_v specL [(.L1, 0)] hu
      have hu2 := hu_prepend_v specL (repL101 m) hu1
      rw [bitlen_repL101] at hu2
      refine ⟨rd, 3 * m + (1 + wr), peel, hrd, by omega, ?_, fun _ => by omega⟩
      simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using hu2

private theorem halfUpdate_pushL101Rep_pushL1 (q : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 1 ∧ wr ≤ 3 * q + 4 ∧
      HalfUpdate specL xs (pushL101Rep q (pushL1 3 xs)) rd wr peel := by
  cases q with
  | zero =>
      exact ⟨0, 3, false, by omega, by omega, halfUpdate_pushL1 3 xs⟩
  | succ m =>
      rw [pushL101Rep_closed]
      have hbody : ∃ rd wr peel, rd ≤ 1 ∧ wr ≤ 7 ∧
          HalfUpdate specL xs ((.L1, 0) :: pushL01 1 (pushL1 3 xs)) rd wr peel := by
        cases xs with
        | nil =>
            exact ⟨0, 6, false, by omega, by omega,
              Or.inl ⟨[], [(.L1, 0), (.L01, 0), (.L1, 2)], [], rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L01, Nat.add_zero], rfl⟩⟩
        | cons r rest =>
            rcases r with ⟨t, d⟩
            cases t with
            | L01 =>
                exact ⟨0, 6, false, by omega, by omega,
                  Or.inl ⟨[], [(.L1, 0), (.L01, 0), (.L1, 2)], (.L01, d) :: rest, rfl, rfl, rfl,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L01, Nat.add_zero], rfl⟩⟩
            | L5 =>
                exact ⟨0, 6, false, by omega, by omega,
                  Or.inl ⟨[], [(.L1, 0), (.L01, 0), (.L1, 2)], (.L5, d) :: rest, rfl, rfl, rfl,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L01, Nat.add_zero], rfl⟩⟩
            | L1 =>
                cases d with
                | zero =>
                    have h1 := hu_prepend_u specL [(.L1, 0)]
                      (hu_prepend_v specL [(.L1, 0)] (halfUpdate_pushL5 1 rest))
                    refine ⟨1, 7, false, by omega, by omega, ?_⟩
                    simpa only [pushL1, pushL01, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                      frameLenL_L1, Nat.add_zero] using h1
                | succ k =>
                    have hno : ∀ k' r', rest ≠ (.L1, k') :: r' := by
                      intro k' r' heq; subst heq; exact validL_ne_head hv rfl
                    have hpush1 : pushL1 (k + 1) rest = (.L1, k) :: rest := by
                      cases rest with
                      | nil => rfl
                      | cons a as =>
                          rcases a with ⟨ta, da⟩
                          cases ta with
                          | L1 => exact absurd rfl (hno da as)
                          | L01 => rfl
                          | L5 => rfl
                    refine ⟨1, 7, decide (k < k + 1 ∧ 2 ≤ k + 1), by omega, by omega, ?_⟩
                    change HalfUpdate specL ((.L1, k + 1) :: rest) ((.L1, 0) :: pushL01 1 ((.L1, k + 4) :: rest)) _ _ _
                    simp only [pushL01]; rw [hpush1]; simp only [pushL5]
                    exact Or.inr ⟨[], [(.L1, 0), (.L5, 0)], .L1, k + 1, k, rest, rfl, rfl, by decide,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                        List.length_cons, List.length_nil]; omega, rfl⟩
      rcases hbody with ⟨rd, wr, peel, hrd, hwr, hu⟩
      have hu' := hu_prepend_v specL (repL101 m) hu
      rw [bitlen_repL101] at hu'
      exact ⟨rd, 3 * m + wr, peel, hrd, by omega, hu'⟩

private theorem validL_pushL101111_rep (k : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL101111_rep k xs) = true := by
  cases k with
  | zero => exact h
  | succ k' =>
      exact validL_pushL1 1 (validL_pushL5 k' (validL_pushL01 1 (validL_pushL1 3 h)))

private theorem list_101111_decomp (k : ℕ) :
    ([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1) =
      [1] ++ (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) ++ [0, 1, 1, 1, 1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left ([1, 0, 1, 1, 1, 1] : List (Fin 2)) (k + 1), ih,
        list_pow_succ_left ([0, 1, 1, 1, 1, 1] : List (Fin 2)) k]
      simp only [List.cons_append, List.nil_append]

private theorem enc_pushL101111_rep (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL101111_rep k xs) =
      (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      simp only [pushL101111_rep, enc_pushL1, enc_pushL5, enc_pushL01, list_pow_one]
      rw [list_101111_decomp k', append_assoc_lb, append_assoc_lb]
      rfl

private theorem bitlen_pushL101111_rep (k : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL101111_rep k xs) = 6 * k + guardedStackBitLen specL xs := by
  cases k with
  | zero => simp only [pushL101111_rep, Nat.mul_zero, Nat.zero_add]
  | succ k' =>
      simp only [pushL101111_rep, bitlen_pushL1, bitlen_pushL5, bitlen_pushL01]
      omega

private theorem halfUpdate_pushL101111_rep (k : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 1 ∧ wr ≤ 6 * (k + 1) + 1 ∧
      HalfUpdate specL xs (pushL101111_rep (k + 1) xs) rd wr peel := by
  cases xs with
  | nil =>
      cases k with
      | zero =>
          exact ⟨0, 6, false, by omega, by omega,
            Or.inl ⟨[], [(.L1, 0), (.L01, 0), (.L1, 2)], [], rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L01, Nat.add_zero], rfl⟩⟩
      | succ k' =>
          exact ⟨0, 6 * (k' + 2), false, by omega, by omega,
            Or.inl ⟨[], [(.L1, 0), (.L5, k'), (.L01, 0), (.L1, 2)], [], rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L5, frameLenL_L01, Nat.add_zero]; omega, rfl⟩⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 =>
          cases k with
          | zero =>
              exact ⟨0, 6, false, by omega, by omega,
                Or.inl ⟨[], [(.L1, 0), (.L01, 0), (.L1, 2)], (.L01, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L01, Nat.add_zero], rfl⟩⟩
          | succ k' =>
              exact ⟨0, 6 * (k' + 2), false, by omega, by omega,
                Or.inl ⟨[], [(.L1, 0), (.L5, k'), (.L01, 0), (.L1, 2)], (.L01, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L5, frameLenL_L01, Nat.add_zero]; omega, rfl⟩⟩
      | L5 =>
          cases k with
          | zero =>
              exact ⟨0, 6, false, by omega, by omega,
                Or.inl ⟨[], [(.L1, 0), (.L01, 0), (.L1, 2)], (.L5, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L01, Nat.add_zero], rfl⟩⟩
          | succ k' =>
              exact ⟨0, 6 * (k' + 2), false, by omega, by omega,
                Or.inl ⟨[], [(.L1, 0), (.L5, k'), (.L01, 0), (.L1, 2)], (.L5, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L5, frameLenL_L01, Nat.add_zero]; omega, rfl⟩⟩
      | L1 =>
          cases d with
          | zero =>
              have hmerge : pushL5 k (pushL5 1 rest) = pushL5 (k + 1) rest := by
                cases k with
                | zero => rfl
                | succ k' =>
                    cases rest with
                    | nil => simp only [pushL5, Nat.zero_add]
                    | cons a as =>
                        rcases a with ⟨ta, da⟩
                        cases ta with
                        | L1 => simp only [pushL5, Nat.zero_add]
                        | L01 => simp only [pushL5, Nat.zero_add]
                        | L5 =>
                            simp only [pushL5]
                            have he : da + 0 + 1 + k' + 1 = da + (k' + 1) + 1 := by omega
                            rw [he]
              have hpush1 : pushL1 1 (pushL5 (k + 1) rest) = (.L1, 0) :: pushL5 (k + 1) rest := by
                rcases pushL5_head_is_L5 k rest with ⟨d5, r5, h5⟩
                rw [h5]; rfl
              have h1 := hu_prepend_u specL [(.L1, 0)]
                (hu_prepend_v specL [(.L1, 0)] (halfUpdate_pushL5 (k + 1) rest))
              refine ⟨1, 1 + 6 * (k + 1), false, by omega, by omega, ?_⟩
              change HalfUpdate specL ((.L1, 0) :: rest) (pushL1 1 (pushL5 k (pushL5 1 rest))) _ _ _
              rw [hmerge, hpush1]
              simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using h1
          | succ j =>
              have hno : ∀ k' r', rest ≠ (.L1, k') :: r' := by
                intro k' r' heq; subst heq; exact validL_ne_head hv rfl
              have hpush1 : pushL1 (j + 1) rest = (.L1, j) :: rest := by
                cases rest with
                | nil => rfl
                | cons a as =>
                    rcases a with ⟨ta, da⟩
                    cases ta with
                    | L1 => exact absurd rfl (hno da as)
                    | L01 => rfl
                    | L5 => rfl
              have heq : pushL101111_rep (k + 1) ((.L1, j + 1) :: rest) =
                  (.L1, 0) :: (.L5, k) :: (.L1, j) :: rest := by
                change pushL1 1 (pushL5 k (pushL01 1 ((.L1, j + 4) :: rest))) = _
                simp only [pushL01]; rw [hpush1]
                cases k with
                | zero => rfl
                | succ k' =>
                    change (.L1, 0) :: (.L5, 0 + k' + 1) :: (.L1, j) :: rest = _
                    rw [Nat.zero_add]
              rw [heq]
              refine ⟨1, 1 + 6 * (k + 1), decide (j < j + 1 ∧ 2 ≤ j + 1), by omega, by omega, ?_⟩
              exact Or.inr ⟨[], [(.L1, 0), (.L5, k)], .L1, j + 1, j, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                  List.length_cons, List.length_nil]; omega, rfl⟩

-- ============================================================================
-- Section 4: Frame Hygiene, `NoAdjNonPrimRawNonComm` & `GuardedCoalescedWord`
-- ============================================================================

private theorem merged_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → GuardedMergedFrames specR xs
  | [], _ => trivial
  | [(_, _)], _ => (fun h => by cases h)
  | (t₁, _) :: (t₂, d₂) :: rest, hv =>
      ⟨(fun h => by cases h),
        fun _ => validR_ne_head hv,
        merged_R (validR_tail hv)⟩

private theorem merged_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → GuardedMergedFrames specL xs
  | [], _ => trivial
  | [(_, _)], _ => (fun h => by cases h)
  | (t₁, _) :: (t₂, d₂) :: rest, hv =>
      ⟨(fun h => by cases h),
        fun _ => validL_ne_head hv,
        merged_L (validL_tail hv)⟩

private theorem noAdjStride0_R : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | _ :: f₂ :: rest => ⟨(fun h => by cases h), noAdjStride0_R (f₂ :: rest)⟩

private theorem noAdjStride0_L : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | _ :: f₂ :: rest => ⟨(fun h => by cases h), noAdjStride0_L (f₂ :: rest)⟩

private theorem noTripleComm_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → NoTripleCommute specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
      refine ⟨?_, noTripleComm_R (validR_tail hv)⟩
      intro ⟨hcomm, _⟩
      have hne := validR_ne_head hv
      cases t₁ <;> cases t₂
      · exact hne rfl
      · simp only [specR] at hcomm; cases hcomm
      · simp only [specR] at hcomm; cases hcomm
      · simp only [specR] at hcomm; cases hcomm
      · exact hne rfl
      · simp only [specR] at hcomm; cases hcomm
      · simp only [specR] at hcomm; cases hcomm
      · simp only [specR] at hcomm; cases hcomm
      · exact hne rfl

private theorem noTripleComm_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → NoTripleCommute specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest, hv => by
      refine ⟨?_, noTripleComm_L (validL_tail hv)⟩
      intro ⟨hcomm, _⟩
      have hne := validL_ne_head hv
      cases t₁ <;> cases t₂
      · exact hne rfl
      · simp only [specL] at hcomm; cases hcomm
      · simp only [specL] at hcomm; cases hcomm
      · simp only [specL] at hcomm; cases hcomm
      · exact hne rfl
      · simp only [specL] at hcomm; cases hcomm
      · simp only [specL] at hcomm; cases hcomm
      · simp only [specL] at hcomm; cases hcomm
      · exact hne rfl

private theorem no3Distinct_R : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      intro ⟨h1, h2, _, h12, _, _, _⟩
      cases t₁ <;> cases t₂
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · exact h12 rfl

private theorem no3Distinct_L : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      intro ⟨h1, h2, h3, h12, h23, h13, _⟩
      cases t₁ <;> cases t₂ <;> cases t₃
      all_goals first | exact h12 rfl | exact h23 rfl | exact h13 rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide) | exact absurd h3 (by decide)

private theorem anchored_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → GuardedAnchoredFrames specR xs
  | [], _ => trivial
  | [(.R0, _)], hv => by simp only [validR] at hv; cases hv
  | [(.R1, _)], _ => Or.inl ⟨1, by dsimp [specR, specL]; decide, by dsimp [specR, specL]; decide⟩
  | [(.RW, _)], _ => Or.inl ⟨1, by dsimp [specR, specL]; decide, by dsimp [specR, specL]; decide⟩
  | _ :: f₂ :: rest, hv => anchored_R (xs := f₂ :: rest) (validR_tail hv)

private theorem anchored_L : ∀ xs : List (TokL × ℕ), GuardedAnchoredFrames specL xs
  | [] => trivial
  | [(t, _)] => by cases t <;> exact Or.inl ⟨1, by dsimp [specR, specL]; decide, by dsimp [specR, specL]; decide⟩
  | _ :: f₂ :: rest => anchored_L (f₂ :: rest)

-- Constructive `NoAdjNonPrimRawNonComm` (`gsIsProperPower = true → False`, zero `by_contra`)

private theorem not_pp_of_shift {w : List (Fin 2)}
    (h : ∀ p : ℕ, 1 ≤ p → 2 * p ≤ w.length → p ∣ w.length →
      w.drop p ++ w.take p = w → False) :
    gsIsProperPower w = true → False := by
  intro hp
  unfold gsIsProperPower at hp
  dsimp only at hp
  split at hp
  · exact Bool.false_ne_true hp
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hp
    rcases hp with ⟨i, _, hmod, hrot⟩
    have hdvd : (i + 1) ∣ w.length := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      match k with
      | 0 => rw [Nat.mul_zero] at hk; omega
      | 1 => rw [Nat.mul_one] at hk; omega
      | _ + 2 => omega
    have h2p : 2 * (i + 1) ≤ w.length := by
      rw [hk]
      calc 2 * (i + 1) = (i + 1) * 2 := Nat.mul_comm 2 (i + 1)
        _ ≤ (i + 1) * k := Nat.mul_le_mul_left (i + 1) hk2
    exact h (i + 1) (by omega) h2p ⟨k, hk⟩ hrot

private theorem rot_shift {w : List (Fin 2)} {p i : ℕ}
    (hrot : w.drop p ++ w.take p = w) (hi : p + i < w.length) :
    w[p + i]? = w[i]? := by
  have hq : (w.drop p ++ w.take p)[i]? = w[i]? := congrArg (fun l : List (Fin 2) => l[i]?) hrot
  rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop] at hq
  exact hq

private theorem len_pow0 (a : ℕ) : (([0] : List (Fin 2)) ^ a).length = a := by
  rw [len_list_pow]; change a * 1 = a; omega
private theorem len_pow1 (a : ℕ) : (([1] : List (Fin 2)) ^ a).length = a := by
  rw [len_list_pow]; change a * 1 = a; omega
private theorem len_pow01 (a : ℕ) : (([0, 1] : List (Fin 2)) ^ a).length = 2 * a := by
  rw [len_list_pow]; change a * 2 = 2 * a; omega
private theorem len_powW (a : ℕ) : (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a).length = 6 * a := by
  rw [len_list_pow]; change a * 6 = 6 * a; omega
private theorem len_powN5 (a : ℕ) : (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a).length = 6 * a := by
  rw [len_list_pow]; change a * 6 = 6 * a; omega

private theorem getElem?_pow0 (a i : ℕ) (hi : i < a) :
    (([0] : List (Fin 2)) ^ a)[i]? = some (0 : Fin 2) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by omega)

private theorem getElem?_pow1 (a i : ℕ) (hi : i < a) :
    (([1] : List (Fin 2)) ^ a)[i]? = some (1 : Fin 2) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (by omega)

private theorem getElem?_pow01 (a i : ℕ) (hi : i < 2 * a) :
    (([0, 1] : List (Fin 2)) ^ a)[i]? = some (if i % 2 = 0 then (0 : Fin 2) else 1) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i' + 2 =>
          change (([0, 1] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 2) % 2 = i' % 2 by omega]

private theorem getElem?_powW (a i : ℕ) (hi : i < 6 * a) :
    (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a)[i]? =
      some (if i % 6 < 2 then (0 : Fin 2) else 1) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | i' + 6 =>
          change (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 6) % 6 = i' % 6 by omega]

private theorem getElem?_powN5 (a i : ℕ) (hi : i < 6 * a) :
    (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a)[i]? =
      some (if i % 6 = 0 then (0 : Fin 2) else 1) := by
  induction a generalizing i with
  | zero => omega
  | succ k ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | i' + 6 =>
          change (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k)[i']? = _
          rw [ih i' (by omega), show (i' + 6) % 6 = i' % 6 by omega]

private theorem not_pp_0_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  have hlen : ((([0] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, len_pow0, len_pow1]
  by_cases hpa : p ≤ a
  · have h := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
    rw [show p + (a - p) = a by omega,
      List.getElem?_append_right (by rw [len_pow0]),
      List.getElem?_append_left (by rw [len_pow0]; omega),
      len_pow0, getElem?_pow0 a (a - p) (by omega), getElem?_pow1 b (a - a) (by omega)] at h
    exact absurd h (by decide)
  · have h := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero,
      List.getElem?_append_right (by rw [len_pow0]; omega),
      List.getElem?_append_left (by rw [len_pow0]; omega),
      len_pow0, getElem?_pow0 a 0 (by omega), getElem?_pow1 b (p - a) (by rw [hlen] at h2p; omega)] at h
    exact absurd h (by decide)

private theorem not_pp_1_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  have hlen : ((([1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = a + b := by
    rw [List.length_append, len_pow1, len_pow0]
  by_cases hpa : p ≤ a
  · have h := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
    rw [show p + (a - p) = a by omega,
      List.getElem?_append_right (by rw [len_pow1]),
      List.getElem?_append_left (by rw [len_pow1]; omega),
      len_pow1, getElem?_pow1 a (a - p) (by omega), getElem?_pow0 b (a - a) (by omega)] at h
    exact absurd h (by decide)
  · have h := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero,
      List.getElem?_append_right (by rw [len_pow1]; omega),
      List.getElem?_append_left (by rw [len_pow1]; omega),
      len_pow1, getElem?_pow1 a 0 (by omega), getElem?_pow0 b (p - a) (by rw [hlen] at h2p; omega)] at h
    exact absurd h (by decide)

private theorem not_pp_0_W (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 6 * b := by
    change ((([0] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 6 * b
    rw [List.length_append, len_pow0, len_powW]
  have hwL : ∀ j, j < a → w[j]? = some (0 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow0]; exact hj)]; exact getElem?_pow0 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 6 * b →
      w[j]? = some (if (j - a) % 6 < 2 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow0]; exact hj1), len_pow0]
    exact getElem?_powW b (j - a) (by omega)
  by_cases hp1 : p ≤ 6 * b - 2
  · have hs1 := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
    have hs2 := rot_shift hrot (i := a) (by rw [hlen]; omega)
    have hs3 := rot_shift hrot (i := a + 1) (by rw [hlen]; omega)
    rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs1
    rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega),
      if_pos (by omega : (a - a) % 6 < 2)] at hs2
    rw [hwR (p + (a + 1)) (by omega) (by omega), hwR (a + 1) (by omega) (by omega),
      if_pos (by omega : (a + 1 - a) % 6 < 2)] at hs3
    have hm1 : (p + (a - 1) - a) % 6 < 2 := by
      by_cases hc : (p + (a - 1) - a) % 6 < 2
      · exact hc
      · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
    have hm2 : (p + a - a) % 6 < 2 := by
      by_cases hc : (p + a - a) % 6 < 2
      · exact hc
      · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
    have hm3 : (p + (a + 1) - a) % 6 < 2 := by
      by_cases hc : (p + (a + 1) - a) % 6 < 2
      · exact hc
      · rw [if_neg hc] at hs3; exact absurd hs3 (by decide)
    omega
  · by_cases hp2 : p = 6 * b - 1
    · have hs := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
      rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega),
        if_neg (by omega : ¬ ((p + (a - 1) - a) % 6 < 2))] at hs
      exact absurd hs (by decide)
    · rw [hlen] at h2p
      have hs := rot_shift hrot (i := a + 6 * b - 1 - p) (by rw [hlen]; omega)
      rw [show p + (a + 6 * b - 1 - p) = a + 6 * b - 1 by omega,
        hwR (a + 6 * b - 1) (by omega) (by omega),
        hwL (a + 6 * b - 1 - p) (by omega),
        if_neg (by omega : ¬ ((a + 6 * b - 1 - a) % 6 < 2))] at hs
      exact absurd hs (by decide)

private theorem not_pp_W_0 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)
  have hlen : w.length = 6 * a + b := by
    change ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0] : List (Fin 2)) ^ b)).length = 6 * a + b
    rw [List.length_append, len_powW, len_pow0]
  have hwL : ∀ j, j < 6 * a →
      w[j]? = some (if j % 6 < 2 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_powW]; exact hj)]; exact getElem?_powW a j hj
  have hwR : ∀ j, 6 * a ≤ j → j < 6 * a + b → w[j]? = some (0 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_powW]; exact hj1), len_powW]
    exact getElem?_pow0 b (j - 6 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
    rw [hwL 2 (by omega), hwL 1 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hp2 : p = 2
    · subst hp2
      have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL 2 (by omega), hwL 0 (by omega)] at hs
      exact absurd hs (by decide)
    · by_cases hb2 : b ≤ 2
      · rw [hlen] at h2p hdvd
        have hs0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        have hs1 := rot_shift hrot (i := 1) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega)] at hs0
        rw [hwL (p + 1) (by omega), hwL 1 (by omega)] at hs1
        have hm0 : p % 6 < 2 := by
          by_cases hc : p % 6 < 2
          · exact hc
          · rw [if_neg hc] at hs0; exact absurd hs0 (by decide)
        have hm1 : (p + 1) % 6 < 2 := by
          by_cases hc : (p + 1) % 6 < 2
          · exact hc
          · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
        have hp6 : p % 6 = 0 := by omega
        rcases Nat.dvd_of_mod_eq_zero hp6 with ⟨m, hm⟩
        rcases hdvd with ⟨k, hk⟩
        have hmul : 6 * a + b = 6 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
      · by_cases hpa : p ≤ 6 * a
        · have hs0 := rot_shift hrot (i := 6 * a - p) (by rw [hlen]; omega)
          have hs1 := rot_shift hrot (i := 6 * a + 1 - p) (by rw [hlen]; omega)
          have hs2 := rot_shift hrot (i := 6 * a + 2 - p) (by rw [hlen]; omega)
          rw [show p + (6 * a - p) = 6 * a by omega,
            hwR (6 * a) (by omega) (by omega), hwL (6 * a - p) (by omega)] at hs0
          rw [show p + (6 * a + 1 - p) = 6 * a + 1 by omega,
            hwR (6 * a + 1) (by omega) (by omega), hwL (6 * a + 1 - p) (by omega)] at hs1
          rw [show p + (6 * a + 2 - p) = 6 * a + 2 by omega,
            hwR (6 * a + 2) (by omega) (by omega), hwL (6 * a + 2 - p) (by omega)] at hs2
          have hm0 : (6 * a - p) % 6 < 2 := by
            by_cases hc : (6 * a - p) % 6 < 2
            · exact hc
            · rw [if_neg hc] at hs0; exact absurd hs0 (by decide)
          have hm1 : (6 * a + 1 - p) % 6 < 2 := by
            by_cases hc : (6 * a + 1 - p) % 6 < 2
            · exact hc
            · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
          have hm2 : (6 * a + 2 - p) % 6 < 2 := by
            by_cases hc : (6 * a + 2 - p) % 6 < 2
            · exact hc
            · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
          omega
        · rw [hlen] at h2p
          have hs := rot_shift hrot (i := 2) (by rw [hlen]; omega)
          rw [hwR (p + 2) (by omega) (by omega), hwL 2 (by omega)] at hs
          exact absurd hs (by decide)

private theorem not_pp_1_W (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 6 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 6 * b
    rw [List.length_append, len_pow1, len_powW]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 6 * b →
      w[j]? = some (if (j - a) % 6 < 2 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_powW b (j - a) (by omega)
  by_cases hp4 : p ≤ 4
  · by_cases hp1 : p = 1
    · subst hp1
      have hs := rot_shift hrot (i := a + 1) (by rw [hlen]; omega)
      rw [hwR (1 + (a + 1)) (by omega) (by omega), hwR (a + 1) (by omega) (by omega),
        if_neg (by omega : ¬ ((1 + (a + 1) - a) % 6 < 2)),
        if_pos (by omega : (a + 1 - a) % 6 < 2)] at hs
      exact absurd hs (by decide)
    · have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
      rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega),
        if_neg (by omega : ¬ ((p + a - a) % 6 < 2)),
        if_pos (by omega : (a - a) % 6 < 2)] at hs
      exact absurd hs (by decide)
  · by_cases ha5 : a ≤ 5
    · rw [hlen] at h2p hdvd
      by_cases hpb : 6 * b - 1 ≤ p
      · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega),
          if_pos (by omega : (p - a) % 6 < 2)] at hs
        exact absurd hs (by decide)
      · have hs0 := rot_shift hrot (i := a) (by rw [hlen]; omega)
        have hs1 := rot_shift hrot (i := a + 1) (by rw [hlen]; omega)
        rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega),
          if_pos (by omega : (a - a) % 6 < 2)] at hs0
        rw [hwR (p + (a + 1)) (by omega) (by omega), hwR (a + 1) (by omega) (by omega),
          if_pos (by omega : (a + 1 - a) % 6 < 2)] at hs1
        have hm0 : (p + a - a) % 6 < 2 := by
          by_cases hc : (p + a - a) % 6 < 2
          · exact hc
          · rw [if_neg hc] at hs0; exact absurd hs0 (by decide)
        have hm1 : (p + (a + 1) - a) % 6 < 2 := by
          by_cases hc : (p + (a + 1) - a) % 6 < 2
          · exact hc
          · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
        have hp6 : p % 6 = 0 := by omega
        rcases Nat.dvd_of_mod_eq_zero hp6 with ⟨m, hm⟩
        rcases hdvd with ⟨k, hk⟩
        have hmul : a + 6 * b = 6 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
    · by_cases hpb : p ≤ 6 * b
      · have h5 : ∀ k, k < 5 → ¬ ((p + (a - 5 + k) - a) % 6 < 2) := fun k hk hc => by
          have hs := rot_shift hrot (i := a - 5 + k) (by rw [hlen]; omega)
          rw [hwR (p + (a - 5 + k)) (by omega) (by omega), hwL (a - 5 + k) (by omega),
            if_pos hc] at hs
          exact absurd hs (by decide)
        have h0 := h5 0 (by omega)
        have h1 := h5 1 (by omega)
        have h2 := h5 2 (by omega)
        have h3 := h5 3 (by omega)
        have h4 := h5 4 (by omega)
        omega
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
        rw [show p + (a - p) = a by omega,
          hwR a (by omega) (by omega), hwL (a - p) (by omega),
          if_pos (by omega : (a - a) % 6 < 2)] at hs
        exact absurd hs (by decide)

private theorem not_pp_W_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 6 * a + b := by
    change ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 6 * a + b
    rw [List.length_append, len_powW, len_pow1]
  have hwL : ∀ j, j < 6 * a →
      w[j]? = some (if j % 6 < 2 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_powW]; exact hj)]; exact getElem?_powW a j hj
  have hwR : ∀ j, 6 * a ≤ j → j < 6 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_powW]; exact hj1), len_powW]
    exact getElem?_pow1 b (j - 6 * a) (by omega)
  by_cases hp4 : p ≤ 4
  · by_cases hp1 : p = 1
    · subst hp1
      have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [hwL 2 (by omega), hwL 1 (by omega)] at hs
      exact absurd hs (by decide)
    · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega),
        if_neg (by omega : ¬ (p % 6 < 2))] at hs
      exact absurd hs (by decide)
  · by_cases hb5 : b ≤ 5
    · rw [hlen] at h2p hdvd
      by_cases hpa : 6 * a - 1 ≤ p
      · have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
        rw [hwR (p + 1) (by omega) (by omega), hwL 1 (by omega)] at hs
        exact absurd hs (by decide)
      · have hs0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        have hs1 := rot_shift hrot (i := 1) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega)] at hs0
        rw [hwL (p + 1) (by omega), hwL 1 (by omega)] at hs1
        have hm0 : p % 6 < 2 := by
          by_cases hc : p % 6 < 2
          · exact hc
          · rw [if_neg hc] at hs0; exact absurd hs0 (by decide)
        have hm1 : (p + 1) % 6 < 2 := by
          by_cases hc : (p + 1) % 6 < 2
          · exact hc
          · rw [if_neg hc] at hs1; exact absurd hs1 (by decide)
        have hp6 : p % 6 = 0 := by omega
        rcases Nat.dvd_of_mod_eq_zero hp6 with ⟨m, hm⟩
        rcases hdvd with ⟨k, hk⟩
        have hmul : 6 * a + b = 6 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
    · by_cases hpa : p ≤ 6 * a
      · have h5 : ∀ k, k < 5 → ¬ ((6 * a + k - p) % 6 < 2) := fun k hk hc => by
          have hs := rot_shift hrot (i := 6 * a + k - p) (by rw [hlen]; omega)
          rw [show p + (6 * a + k - p) = 6 * a + k by omega,
            hwR (6 * a + k) (by omega) (by omega), hwL (6 * a + k - p) (by omega),
            if_pos hc] at hs
          exact absurd hs (by decide)
        have h0 := h5 0 (by omega)
        have h1 := h5 1 (by omega)
        have h2 := h5 2 (by omega)
        have h3 := h5 3 (by omega)
        have h4 := h5 4 (by omega)
        omega
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at hs
        exact absurd hs (by decide)

private theorem not_pp_1_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 2 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length = a + 2 * b
    rw [List.length_append, len_pow1, len_pow01]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 2 * b →
      w[j]? = some (if (j - a) % 2 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_pow01 b (j - a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [hwR (1 + a) (by omega) (by omega), hwR a (by omega) (by omega),
      if_neg (by omega : (1 + a - a) % 2 ≠ 0), if_pos (by omega : (a - a) % 2 = 0)] at hs
    exact absurd hs (by decide)
  · by_cases ha1 : a = 1
    · subst ha1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 1) (by rw [hlen]; omega)
      rw [hwR (p + 1) (by omega) (by omega), hwR 1 (by omega) (by omega),
        if_pos (by omega : (1 - 1) % 2 = 0)] at hs
      have hp2 : p % 2 = 0 := by
        have hm : (p + 1 - 1) % 2 = 0 := by
          by_cases hc : (p + 1 - 1) % 2 = 0
          · exact hc
          · rw [if_neg hc] at hs; exact absurd hs (by decide)
        omega
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 1 + 2 * b = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpb : p ≤ 2 * b - 1
      · have hs1 := rot_shift hrot (i := a - 2) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := a - 1) (by rw [hlen]; omega)
        rw [hwR (p + (a - 2)) (by omega) (by omega), hwL (a - 2) (by omega)] at hs1
        rw [hwR (p + (a - 1)) (by omega) (by omega), hwL (a - 1) (by omega)] at hs2
        have hmod : (p + (a - 2) - a) % 2 = 0 ∨ (p + (a - 1) - a) % 2 = 0 := by omega
        rcases hmod with hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
        rw [show p + (a - p) = a by omega,
          hwR a (by omega) (by omega), hwL (a - p) (by omega),
          if_pos (by omega : (a - a) % 2 = 0)] at hs
        exact absurd hs (by decide)

private theorem not_pp_01_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true → False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + b := by
    change ((([0, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 2 * a + b
    rw [List.length_append, len_pow01, len_pow1]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow01]; exact hj)]; exact getElem?_pow01 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow01]; exact hj1), len_pow01]
    exact getElem?_pow1 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hb1 : b = 1
    · subst hb1
      rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega)] at hs
      have hp2 : p % 2 = 0 := by
        by_cases hc : p % 2 = 0
        · exact hc
        · rw [if_neg hc] at hs; exact absurd hs (by decide)
      rcases Nat.dvd_of_mod_eq_zero hp2 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 2 * a + 1 = 2 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpa : p ≤ 2 * a
      · have hs1 := rot_shift hrot (i := 2 * a - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
        rw [show p + (2 * a - p) = 2 * a by omega,
          hwR (2 * a) (by omega) (by omega), hwL (2 * a - p) (by omega)] at hs1
        rw [show p + (2 * a + 1 - p) = 2 * a + 1 by omega,
          hwR (2 * a + 1) (by omega) (by omega), hwL (2 * a + 1 - p) (by omega)] at hs2
        have hmod : (2 * a - p) % 2 = 0 ∨ (2 * a + 1 - p) % 2 = 0 := by omega
        rcases hmod with hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at hs
        exact absurd hs (by decide)

private theorem not_pp_1_N5 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = a + 6 * b := by
    change ((([1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length = a + 6 * b
    rw [List.length_append, len_pow1, len_powN5]
  have hwL : ∀ j, j < a → w[j]? = some (1 : Fin 2) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow1]; exact hj)]; exact getElem?_pow1 a j hj
  have hwR : ∀ j, a ≤ j → j < a + 6 * b →
      w[j]? = some (if (j - a) % 6 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow1]; exact hj1), len_pow1]
    exact getElem?_powN5 b (j - a) (by omega)
  by_cases hp5 : p ≤ 5
  · have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
    rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega),
      if_neg (by omega : (p + a - a) % 6 ≠ 0), if_pos (by omega : (a - a) % 6 = 0)] at hs
    exact absurd hs (by decide)
  · by_cases ha5 : a ≤ 5
    · rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := a) (by rw [hlen]; omega)
      rw [hwR (p + a) (by omega) (by omega), hwR a (by omega) (by omega),
        if_pos (by omega : (a - a) % 6 = 0)] at hs
      have hp6 : p % 6 = 0 := by
        have hm : (p + a - a) % 6 = 0 := by
          by_cases hc : (p + a - a) % 6 = 0
          · exact hc
          · rw [if_neg hc] at hs; exact absurd hs (by decide)
        omega
      rcases Nat.dvd_of_mod_eq_zero hp6 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : a + 6 * b = 6 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpb : p ≤ 6 * b
      · have h6 : ∀ k, k < 6 → (p + (a - 6 + k) - a) % 6 ≠ 0 := fun k hk hc => by
          have hs := rot_shift hrot (i := a - 6 + k) (by rw [hlen]; omega)
          rw [hwR (p + (a - 6 + k)) (by omega) (by omega), hwL (a - 6 + k) (by omega),
            if_pos hc] at hs
          exact absurd hs (by decide)
        have h0 := h6 0 (by omega)
        have h1 := h6 1 (by omega)
        have h2 := h6 2 (by omega)
        have h3 := h6 3 (by omega)
        have h4 := h6 4 (by omega)
        have h5 := h6 5 (by omega)
        omega
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := a - p) (by rw [hlen]; omega)
        rw [show p + (a - p) = a by omega,
          hwR a (by omega) (by omega), hwL (a - p) (by omega),
          if_pos (by omega : (a - a) % 6 = 0)] at hs
        exact absurd hs (by decide)

private theorem not_pp_N5_1 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)
  have hlen : w.length = 6 * a + b := by
    change ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([1] : List (Fin 2)) ^ b)).length = 6 * a + b
    rw [List.length_append, len_powN5, len_pow1]
  have hwL : ∀ j, j < 6 * a →
      w[j]? = some (if j % 6 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_powN5]; exact hj)]; exact getElem?_powN5 a j hj
  have hwR : ∀ j, 6 * a ≤ j → j < 6 * a + b → w[j]? = some (1 : Fin 2) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_powN5]; exact hj1), len_powN5]
    exact getElem?_pow1 b (j - 6 * a) (by omega)
  by_cases hp5 : p ≤ 5
  · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega),
      if_neg (by omega : p % 6 ≠ 0)] at hs
    exact absurd hs (by decide)
  · by_cases hb5 : b ≤ 5
    · rw [hlen] at h2p hdvd
      have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
      rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega)] at hs
      have hp6 : p % 6 = 0 := by
        by_cases hc : p % 6 = 0
        · exact hc
        · rw [if_neg hc] at hs; exact absurd hs (by decide)
      rcases Nat.dvd_of_mod_eq_zero hp6 with ⟨m, hm⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : 6 * a + b = 6 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
      omega
    · by_cases hpa : p ≤ 6 * a
      · have h6 : ∀ k, k < 6 → (6 * a + k - p) % 6 ≠ 0 := fun k hk hc => by
          have hs := rot_shift hrot (i := 6 * a + k - p) (by rw [hlen]; omega)
          rw [show p + (6 * a + k - p) = 6 * a + k by omega,
            hwR (6 * a + k) (by omega) (by omega), hwL (6 * a + k - p) (by omega),
            if_pos hc] at hs
          exact absurd hs (by decide)
        have h0 := h6 0 (by omega)
        have h1 := h6 1 (by omega)
        have h2 := h6 2 (by omega)
        have h3 := h6 3 (by omega)
        have h4 := h6 4 (by omega)
        have h5 := h6 5 (by omega)
        omega
      · rw [hlen] at h2p
        have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at hs
        exact absurd hs (by decide)

private theorem not_pp_01_N5 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p _ hrot
  set w := (([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = 2 * a + 6 * b := by
    change ((([0, 1] : List (Fin 2)) ^ a) ++ (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b)).length =
      2 * a + 6 * b
    rw [List.length_append, len_pow01, len_powN5]
  have hwL : ∀ j, j < 2 * a →
      w[j]? = some (if j % 2 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_pow01]; exact hj)]; exact getElem?_pow01 a j hj
  have hwR : ∀ j, 2 * a ≤ j → j < 2 * a + 6 * b →
      w[j]? = some (if (j - 2 * a) % 6 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_pow01]; exact hj1), len_pow01]
    exact getElem?_powN5 b (j - 2 * a) (by omega)
  by_cases hp1 : p = 1
  · subst hp1
    have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL 1 (by omega), hwL 0 (by omega)] at hs
    exact absurd hs (by decide)
  · by_cases hp2 : p = 2
    · subst hp2
      have hs := rot_shift hrot (i := 2 * a) (by rw [hlen]; omega)
      rw [hwR (2 + 2 * a) (by omega) (by omega), hwR (2 * a) (by omega) (by omega),
        if_neg (by omega : (2 + 2 * a - 2 * a) % 6 ≠ 0),
        if_pos (by omega : (2 * a - 2 * a) % 6 = 0)] at hs
      exact absurd hs (by decide)
    · by_cases hpa : p ≤ 2 * a
      · have hs1 := rot_shift hrot (i := 2 * a + 1 - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 2 * a + 2 - p) (by rw [hlen]; omega)
        rw [show p + (2 * a + 1 - p) = 2 * a + 1 by omega,
          hwR (2 * a + 1) (by omega) (by omega),
          if_neg (by omega : (2 * a + 1 - 2 * a) % 6 ≠ 0),
          hwL (2 * a + 1 - p) (by omega)] at hs1
        rw [show p + (2 * a + 2 - p) = 2 * a + 2 by omega,
          hwR (2 * a + 2) (by omega) (by omega),
          if_neg (by omega : (2 * a + 2 - 2 * a) % 6 ≠ 0),
          hwL (2 * a + 2 - p) (by omega)] at hs2
        have hmod : (2 * a + 1 - p) % 2 = 0 ∨ (2 * a + 2 - p) % 2 = 0 := by omega
        rcases hmod with hm | hm
        · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
        · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
      · rw [hlen] at h2p
        have hw2 : w[2]? = some (0 : Fin 2) := by
          by_cases ha1 : a = 1
          · subst ha1
            rw [hwR 2 (by omega) (by omega)]; rfl
          · rw [hwL 2 (by omega)]; rfl
        have hs0 := rot_shift hrot (i := 0) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 2) (by rw [hlen]; omega)
        rw [Nat.add_zero, hwR p (by omega) (by omega), hwL 0 (by omega)] at hs0
        rw [hwR (p + 2) (by omega) (by omega), hw2] at hs2
        have hm0 : (p - 2 * a) % 6 = 0 := by
          by_cases hc : (p - 2 * a) % 6 = 0
          · exact hc
          · rw [if_neg hc] at hs0; exact absurd hs0 (by decide)
        have hm2 : (p + 2 - 2 * a) % 6 = 0 := by
          by_cases hc : (p + 2 - 2 * a) % 6 = 0
          · exact hc
          · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
        omega

private theorem not_pp_N5_01 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    gsIsProperPower ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)) = true →
      False := by
  apply not_pp_of_shift
  intro p hp h2p hdvd hrot
  set w := (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)
  have hlen : w.length = 6 * a + 2 * b := by
    change ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) ++ (([0, 1] : List (Fin 2)) ^ b)).length =
      6 * a + 2 * b
    rw [List.length_append, len_powN5, len_pow01]
  have hwL : ∀ j, j < 6 * a →
      w[j]? = some (if j % 6 = 0 then (0 : Fin 2) else 1) := fun j hj => by
    rw [List.getElem?_append_left (by rw [len_powN5]; exact hj)]; exact getElem?_powN5 a j hj
  have hwR : ∀ j, 6 * a ≤ j → j < 6 * a + 2 * b →
      w[j]? = some (if (j - 6 * a) % 2 = 0 then (0 : Fin 2) else 1) := fun j hj1 hj2 => by
    rw [List.getElem?_append_right (by rw [len_powN5]; exact hj1), len_powN5]
    exact getElem?_pow01 b (j - 6 * a) (by omega)
  by_cases hp2 : p ≤ 2
  · have hs := rot_shift hrot (i := 0) (by rw [hlen]; omega)
    rw [Nat.add_zero, hwL p (by omega), hwL 0 (by omega),
      if_neg (by omega : p % 6 ≠ 0)] at hs
    exact absurd hs (by decide)
  · by_cases hpb : p ≤ 2 * b
    · have hs1 := rot_shift hrot (i := 6 * a - 2) (by rw [hlen]; omega)
      have hs2 := rot_shift hrot (i := 6 * a - 1) (by rw [hlen]; omega)
      rw [hwR (p + (6 * a - 2)) (by omega) (by omega), hwL (6 * a - 2) (by omega),
        if_neg (by omega : (6 * a - 2) % 6 ≠ 0)] at hs1
      rw [hwR (p + (6 * a - 1)) (by omega) (by omega), hwL (6 * a - 1) (by omega),
        if_neg (by omega : (6 * a - 1) % 6 ≠ 0)] at hs2
      have hmod : (p + (6 * a - 2) - 6 * a) % 2 = 0 ∨ (p + (6 * a - 1) - 6 * a) % 2 = 0 := by omega
      rcases hmod with hm | hm
      · rw [if_pos hm] at hs1; exact absurd hs1 (by decide)
      · rw [if_pos hm] at hs2; exact absurd hs2 (by decide)
    · rw [hlen] at h2p hdvd
      by_cases hb1 : b = 1
      · subst hb1
        have hs := rot_shift hrot (i := 6 * a - p) (by rw [hlen]; omega)
        rw [show p + (6 * a - p) = 6 * a by omega,
          hwR (6 * a) (by omega) (by omega), if_pos (by omega : (6 * a - 6 * a) % 2 = 0),
          hwL (6 * a - p) (by omega)] at hs
        have hp6 : p % 6 = 0 := by
          have hm : (6 * a - p) % 6 = 0 := by
            by_cases hc : (6 * a - p) % 6 = 0
            · exact hc
            · rw [if_neg hc] at hs; exact absurd hs (by decide)
          omega
        rcases Nat.dvd_of_mod_eq_zero hp6 with ⟨m, hm⟩
        rcases hdvd with ⟨k, hk⟩
        have hmul : 6 * a + 2 * 1 = 6 * (m * k) := by rw [hk, hm, Nat.mul_assoc]
        omega
      · have hs0 := rot_shift hrot (i := 6 * a - p) (by rw [hlen]; omega)
        have hs2 := rot_shift hrot (i := 6 * a + 2 - p) (by rw [hlen]; omega)
        rw [show p + (6 * a - p) = 6 * a by omega,
          hwR (6 * a) (by omega) (by omega), if_pos (by omega : (6 * a - 6 * a) % 2 = 0),
          hwL (6 * a - p) (by omega)] at hs0
        rw [show p + (6 * a + 2 - p) = 6 * a + 2 by omega,
          hwR (6 * a + 2) (by omega) (by omega), if_pos (by omega : (6 * a + 2 - 6 * a) % 2 = 0),
          hwL (6 * a + 2 - p) (by omega)] at hs2
        have hm0 : (6 * a - p) % 6 = 0 := by
          by_cases hc : (6 * a - p) % 6 = 0
          · exact hc
          · rw [if_neg hc] at hs0; exact absurd hs0 (by decide)
        have hm2 : (6 * a + 2 - p) % 6 = 0 := by
          by_cases hc : (6 * a + 2 - p) % 6 = 0
          · exact hc
          · rw [if_neg hc] at hs2; exact absurd hs2 (by decide)
        omega

private theorem noAdjNonPrim_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjNonPrim_R (validR_tail hv)⟩
      intro ⟨_, hpp⟩
      have hne := validR_ne_head hv
      change gsIsProperPower
        (((specR.word t₁) ^ (1 * d₁ + 1)) ++ ((specR.word t₂) ^ (1 * d₂ + 1))) = true at hpp
      rw [Nat.one_mul, Nat.one_mul] at hpp
      cases t₁ <;> cases t₂
      · exact hne rfl
      · exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_0_W (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact hne rfl
      · exact not_pp_1_W (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_W_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_W_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact hne rfl

private theorem noAdjNonPrim_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨?_, noAdjNonPrim_L (validL_tail hv)⟩
      intro ⟨_, hpp⟩
      have hne := validL_ne_head hv
      change gsIsProperPower
        (((specL.word t₁) ^ (1 * d₁ + 1)) ++ ((specL.word t₂) ^ (1 * d₂ + 1))) = true at hpp
      rw [Nat.one_mul, Nat.one_mul] at hpp
      cases t₁ <;> cases t₂
      · exact hne rfl
      · exact not_pp_1_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_1_N5 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_01_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact hne rfl
      · exact not_pp_01_N5 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_N5_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_N5_01 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact hne rfl

private theorem audit_frame_hygiene :
    ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hv
  rcases (evalValid_iff s).mp hv with ⟨hL, hR⟩
  exact ⟨merged_L hL, merged_R hR,
      noAdjStride0_L s.L, noAdjStride0_R s.R,
      noTripleComm_L hL, noTripleComm_R hR,
      noAdjNonPrim_L hL, noAdjNonPrim_R hR,
      no3Distinct_L s.L, no3Distinct_R s.R,
      anchored_L s.L, anchored_R hR⟩

-- Bilateral `GuardedCoalescedWord` (`No001111` on `R`, `No011111` on `L`)

private theorem takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (t_w : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec t_w xs 0 = [] := by
  cases xs <;> rfl

private theorem takeNonTw_R0 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RW ((.R0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .RW rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R0 * d + specR.offset .R0 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  change (if specR.word .R0 ≠ specR.word .RW then _ else []) = _
  rw [if_pos (by decide : specR.word .R0 ≠ specR.word .RW), he]; rfl

private theorem takeNonTw_R1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RW ((.R1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .RW rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R1 * d + specR.offset .R1 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  change (if specR.word .R1 ≠ specR.word .RW then _ else []) = _
  rw [if_pos (by decide : specR.word .R1 ≠ specR.word .RW), he]; rfl

private theorem takeNonTw_RW (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RW ((.RW, d) :: rest) (f + 1) = [] := by
  change (if specR.word .RW ≠ specR.word .RW then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private theorem takeNonTw_L1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L5 ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L5 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  change (if specL.word .L1 ≠ specL.word .L5 then _ else []) = _
  rw [if_pos (by decide : specL.word .L1 ≠ specL.word .L5), he]; rfl

private theorem takeNonTw_L01 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L5 ((.L01, d) :: rest) (f + 1) =
      ((([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L5 rest
          (f + 1 - ((([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L01 * d + specL.offset .L01 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  change (if specL.word .L01 ≠ specL.word .L5 then _ else []) = _
  rw [if_pos (by decide : specL.word .L01 ≠ specL.word .L5), he]; rfl

private theorem takeNonTw_L5 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L5 ((.L5, d) :: rest) (f + 1) = [] := by
  change (if specL.word .L5 ≠ specL.word .L5 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private theorem takeNonTw_nil {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (tw : Tok) (f : ℕ) :
    takeNonTwPrefix spec tw [] f = [] := by
  cases f <;> rfl

private def No001111 (xs : List (Fin 2)) : Prop :=
  ∀ i, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 0 ∧ xs[i + 2]? = some 1 ∧
          xs[i + 3]? = some 1 ∧ xs[i + 4]? = some 1 ∧ xs[i + 5]? = some 1)

private theorem no001111_take {xs : List (Fin 2)} (h : No001111 xs) (n : ℕ) :
    No001111 (xs.take n) := by
  intro i ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hi : i + 5 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0 h1 h2 h3 h4 h5
    exact h i ⟨h0, h1, h2, h3, h4, h5⟩
  · have hnone : (xs.take n)[i + 5]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h5; exact absurd h5 (by decide)

private theorem no001111_nil : No001111 [] :=
  fun i ⟨h0, _, _, _, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h0; nomatch h0

private theorem no001111_cons1 {xs : List (Fin 2)} (h : No001111 xs) : No001111 ((1 : Fin 2) :: xs) := by
  intro i ⟨h0, h1, h2, h3, h4, h5⟩
  cases i with
  | zero => cases h0
  | succ j => exact h j ⟨h0, h1, h2, h3, h4, h5⟩

private theorem no001111_pow1 (k : ℕ) {xs : List (Fin 2)} (h : No001111 xs) :
    No001111 ((([1] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact no001111_cons1 ih

private theorem no001111_pow0 (m : ℕ) {xs : List (Fin 2)} (h : No001111 xs)
    (h0ne : xs[0]? ≠ some (0 : Fin 2))
    (h4 : 1 ≤ m → ¬ (xs[0]? = some (1 : Fin 2) ∧ xs[1]? = some 1 ∧ xs[2]? = some 1 ∧ xs[3]? = some 1)) :
    No001111 ((([0] : List (Fin 2)) ^ (m + 1)) ++ xs) := by
  induction m with
  | zero =>
      intro i ⟨c0, c1, c2, c3, c4, c5⟩
      cases i with
      | zero => exact h0ne c1
      | succ j => exact h j ⟨c0, c1, c2, c3, c4, c5⟩
  | succ m' ih =>
      cases m' with
      | zero =>
          intro i ⟨c0, c1, c2, c3, c4, c5⟩
          match i with
          | 0 => exact h4 (by omega) ⟨c2, c3, c4, c5⟩
          | 1 => exact h0ne c1
          | j + 2 => exact h j ⟨c0, c1, c2, c3, c4, c5⟩
      | succ m'' =>
          intro i ⟨c0, c1, c2, c3, c4, c5⟩
          cases i with
          | zero => change some (0 : Fin 2) = some 1 at c2; cases c2
          | succ j => exact ih (fun _ => h4 (by omega)) j ⟨c0, c1, c2, c3, c4, c5⟩

private theorem takeNonTw_R_not_head0 (rest : List (TokR × ℕ)) (f : ℕ)
    (hno0 : ∀ d r, rest ≠ (.R0, d) :: r) :
    (takeNonTwPrefix specR .RW rest f)[0]? ≠ some (0 : Fin 2) := by
  cases f with
  | zero => rw [takeNonTw_zero]; decide
  | succ f' =>
      cases rest with
      | nil => rw [takeNonTw_nil]; decide
      | cons a rs =>
          rcases a with ⟨t, d⟩
          cases t with
          | R0 => exact absurd rfl (hno0 d rs)
          | RW => rw [takeNonTw_RW]; decide
          | R1 =>
              rw [takeNonTw_R1,
                List.getElem?_append_left (by rw [List.length_take, len_pow1]; omega),
                List.getElem?_take_of_lt (by omega), getElem?_pow1 (d + 1) 0 (by omega)]
              decide

private theorem takeNonTw_R_not_1111 (rest : List (TokR × ℕ)) (f : ℕ)
    (hv : validR rest = true)
    (hno0 : ∀ d r, rest ≠ (.R0, d) :: r)
    (hbd : ∀ d r, rest = (.R1, d) :: r → d < 3) :
    ¬ ((takeNonTwPrefix specR .RW rest f)[0]? = some (1 : Fin 2) ∧
       (takeNonTwPrefix specR .RW rest f)[1]? = some 1 ∧
       (takeNonTwPrefix specR .RW rest f)[2]? = some 1 ∧
       (takeNonTwPrefix specR .RW rest f)[3]? = some 1) := by
  intro ⟨h0, h1, h2, h3⟩
  cases f with
  | zero => rw [takeNonTw_zero] at h0; exact absurd h0 (by decide)
  | succ f' =>
      cases rest with
      | nil => rw [takeNonTw_nil] at h0; cases h0
      | cons a rs =>
          rcases a with ⟨t, d⟩
          cases t with
          | R0 => exact absurd rfl (hno0 d rs)
          | RW => rw [takeNonTw_RW] at h0; exact absurd h0 (by decide)
          | R1 =>
              have hd3 : d < 3 := hbd d rs rfl
              have hrs_not1 : ∀ g, (takeNonTwPrefix specR .RW rs g)[0]? ≠ some (1 : Fin 2) := by
                intro g
                cases g with
                | zero => rw [takeNonTw_zero]; decide
                | succ g' =>
                    cases rs with
                    | nil => rw [takeNonTw_nil]; decide
                    | cons b rs2 =>
                        rcases b with ⟨tb, db⟩
                        cases tb with
                        | R1 => exfalso; exact validR_ne_head hv rfl
                        | RW => rw [takeNonTw_RW]; decide
                        | R0 =>
                            rw [takeNonTw_R0,
                              List.getElem?_append_left (by rw [List.length_take, len_pow0]; omega),
                              List.getElem?_take_of_lt (by omega), getElem?_pow0 (db + 1) 0 (by omega)]
                            decide
              have hstep : ∀ k, k ≤ 3 → (takeNonTwPrefix specR .RW ((.R1, d) :: rs) (f' + 1))[k]? = some 1 →
                  k = d + 1 → False := by
                intro k _ hk hkd
                rw [takeNonTw_R1] at hk
                by_cases hfl : f' + 1 ≤ d + 1
                · have hlen0 : ((([1] : List (Fin 2)) ^ (d + 1)).take (f' + 1) ++
                      takeNonTwPrefix specR .RW rs
                        (f' + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f' + 1)).length)).length ≤ k := by
                    rw [List.length_append, List.length_take, len_pow1]
                    have hrem : f' + 1 - min (f' + 1) (d + 1) = 0 := by omega
                    rw [hrem, takeNonTw_zero]; change min (f' + 1) (d + 1) + 0 ≤ k; omega
                  rw [List.getElem?_eq_none hlen0] at hk; exact absurd hk (by decide)
                · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f' + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
                    List.take_of_length_le (by rw [len_pow1]; omega)
                  rw [htk, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
                    show k - (d + 1) = 0 by omega] at hk
                  exact hrs_not1 _ hk
              match d with
              | 0 => exact hstep 1 (by omega) h1 rfl
              | 1 => exact hstep 2 (by omega) h2 rfl
              | 2 => exact hstep 3 (by omega) h3 rfl
              | _ + 3 => omega

private theorem takeNonTw_R_no001111 : ∀ (xs : List (TokR × ℕ)) (f : ℕ),
    validR xs = true → No001111 (takeNonTwPrefix specR .RW xs f)
  | [], f, _ => by cases f <;> exact no001111_nil
  | _ :: _, 0, _ => no001111_nil
  | (.RW, _) :: _, _ + 1, _ => by rw [takeNonTw_RW]; exact no001111_nil
  | (.R1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow1]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk := no001111_take (no001111_pow1 (d + 1) (xs := []) no001111_nil) (f + 1)
        rw [List.append_nil] at htk; exact htk
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow1]; omega)
        rw [htk]
        exact no001111_pow1 (d + 1) (takeNonTw_R_no001111 rest _ (validR_tail hv))
  | (.R0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R0]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow0]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk := no001111_take (no001111_pow0 d (xs := []) no001111_nil (by decide) (fun _ ⟨h0, _⟩ => by cases h0)) (f + 1)
        rw [List.append_nil] at htk; exact htk
      · have htk : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow0]; omega)
        rw [htk]
        have hno0 : ∀ d' r', rest ≠ (.R0, d') :: r' := by
          intro d' r' heq; subst heq; exact validR_ne_head hv rfl
        refine no001111_pow0 d (takeNonTw_R_no001111 rest _ (validR_tail hv))
          (takeNonTw_R_not_head0 rest _ hno0) ?_
        intro hd1
        refine takeNonTw_R_not_1111 rest _ (validR_tail hv) hno0 ?_
        intro k r heq; subst heq
        have hbd := validR_D0_D1_bound hv
        omega

private theorem coalesced_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → GuardedCoalescedWord specR .RW xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_R (validR_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_R_no001111 (f :: rest) (3 * (specR.word .RW).length) hv
      have hpow : (specR.word .RW ^ 2) = [(0 : Fin 2), 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1] := rfl
      have get_eq : ∀ k, k < 6 →
          (takeNonTwPrefix specR .RW (f :: rest) (3 * (specR.word .RW).length))[p.length + k]? =
            ([(0 : Fin 2), 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 12; omega)] at hq
        exact hq.symm
      exact hno p.length ⟨get_eq 0 (by omega), get_eq 1 (by omega), get_eq 2 (by omega),
        get_eq 3 (by omega), get_eq 4 (by omega), get_eq 5 (by omega)⟩

private def No011111 (xs : List (Fin 2)) : Prop :=
  ∀ i, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 1 ∧ xs[i + 2]? = some 1 ∧
          xs[i + 3]? = some 1 ∧ xs[i + 4]? = some 1 ∧ xs[i + 5]? = some 1)

private theorem no011111_take {xs : List (Fin 2)} (h : No011111 xs) (n : ℕ) :
    No011111 (xs.take n) := by
  intro i ⟨h0, h1, h2, h3, h4, h5⟩
  by_cases hi : i + 5 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0 h1 h2 h3 h4 h5
    exact h i ⟨h0, h1, h2, h3, h4, h5⟩
  · have hnone : (xs.take n)[i + 5]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h5; exact absurd h5 (by decide)

private theorem no011111_nil : No011111 [] :=
  fun i ⟨h0, _, _, _, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h0; nomatch h0

private theorem no011111_cons1 {xs : List (Fin 2)} (h : No011111 xs) : No011111 ((1 : Fin 2) :: xs) := by
  intro i ⟨h0, h1, h2, h3, h4, h5⟩
  cases i with
  | zero => cases h0
  | succ j => exact h j ⟨h0, h1, h2, h3, h4, h5⟩

private theorem no011111_pow1 (k : ℕ) {xs : List (Fin 2)} (h : No011111 xs) :
    No011111 ((([1] : List (Fin 2)) ^ k) ++ xs) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact no011111_cons1 ih

private theorem no011111_pow01 (d : ℕ) {xs : List (Fin 2)} (h : No011111 xs)
    (h4 : ¬ (xs[0]? = some (1 : Fin 2) ∧ xs[1]? = some 1 ∧ xs[2]? = some 1 ∧ xs[3]? = some 1)) :
    No011111 ((([0, 1] : List (Fin 2)) ^ (d + 1)) ++ xs) := by
  induction d with
  | zero =>
      intro i ⟨c0, c1, c2, c3, c4, c5⟩
      match i with
      | 0 => exact h4 ⟨c2, c3, c4, c5⟩
      | 1 => change some (1 : Fin 2) = some 0 at c0; cases c0
      | j + 2 => exact h j ⟨c0, c1, c2, c3, c4, c5⟩
  | succ d' ih =>
      intro i ⟨c0, c1, c2, c3, c4, c5⟩
      match i with
      | 0 => change some (0 : Fin 2) = some 1 at c2; cases c2
      | 1 => change some (1 : Fin 2) = some 0 at c0; cases c0
      | j + 2 => exact ih j ⟨c0, c1, c2, c3, c4, c5⟩

private theorem takeNonTw_L_not_1111 (rest : List (TokL × ℕ)) (f : ℕ)
    (hv : validL rest = true)
    (hbd : ∀ d r, rest = (.L1, d) :: r → d < 3) :
    ¬ ((takeNonTwPrefix specL .L5 rest f)[0]? = some (1 : Fin 2) ∧
       (takeNonTwPrefix specL .L5 rest f)[1]? = some 1 ∧
       (takeNonTwPrefix specL .L5 rest f)[2]? = some 1 ∧
       (takeNonTwPrefix specL .L5 rest f)[3]? = some 1) := by
  intro ⟨h0, h1, h2, h3⟩
  cases f with
  | zero => rw [takeNonTw_zero] at h0; exact absurd h0 (by decide)
  | succ f' =>
      cases rest with
      | nil => rw [takeNonTw_nil] at h0; cases h0
      | cons a rs =>
          rcases a with ⟨t, d⟩
          cases t with
          | L5 => rw [takeNonTw_L5] at h0; exact absurd h0 (by decide)
          | L01 =>
              rw [takeNonTw_L01,
                List.getElem?_append_left (by rw [List.length_take, len_pow01]; omega),
                List.getElem?_take_of_lt (by omega), getElem?_pow01 (d + 1) 0 (by omega)] at h0
              exact absurd h0 (by decide)
          | L1 =>
              have hd3 : d < 3 := hbd d rs rfl
              have hrs_not1 : ∀ g, (takeNonTwPrefix specL .L5 rs g)[0]? ≠ some (1 : Fin 2) := by
                intro g
                cases g with
                | zero => rw [takeNonTw_zero]; decide
                | succ g' =>
                    cases rs with
                    | nil => rw [takeNonTw_nil]; decide
                    | cons b rs2 =>
                        rcases b with ⟨tb, db⟩
                        cases tb with
                        | L1 => exfalso; exact validL_ne_head hv rfl
                        | L5 => rw [takeNonTw_L5]; decide
                        | L01 =>
                            rw [takeNonTw_L01,
                              List.getElem?_append_left (by rw [List.length_take, len_pow01]; omega),
                              List.getElem?_take_of_lt (by omega), getElem?_pow01 (db + 1) 0 (by omega)]
                            decide
              have hstep : ∀ k, k ≤ 3 → (takeNonTwPrefix specL .L5 ((.L1, d) :: rs) (f' + 1))[k]? = some 1 →
                  k = d + 1 → False := by
                intro k _ hk hkd
                rw [takeNonTw_L1] at hk
                by_cases hfl : f' + 1 ≤ d + 1
                · have hlen0 : ((([1] : List (Fin 2)) ^ (d + 1)).take (f' + 1) ++
                      takeNonTwPrefix specL .L5 rs
                        (f' + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f' + 1)).length)).length ≤ k := by
                    rw [List.length_append, List.length_take, len_pow1]
                    have hrem : f' + 1 - min (f' + 1) (d + 1) = 0 := by omega
                    rw [hrem, takeNonTw_zero]; change min (f' + 1) (d + 1) + 0 ≤ k; omega
                  rw [List.getElem?_eq_none hlen0] at hk; exact absurd hk (by decide)
                · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f' + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
                    List.take_of_length_le (by rw [len_pow1]; omega)
                  rw [htk, List.getElem?_append_right (by rw [len_pow1]; omega), len_pow1,
                    show k - (d + 1) = 0 by omega] at hk
                  exact hrs_not1 _ hk
              match d with
              | 0 => exact hstep 1 (by omega) h1 rfl
              | 1 => exact hstep 2 (by omega) h2 rfl
              | 2 => exact hstep 3 (by omega) h3 rfl
              | _ + 3 => omega

private theorem takeNonTw_L_no011111 : ∀ (xs : List (TokL × ℕ)) (f : ℕ),
    validL xs = true → No011111 (takeNonTwPrefix specL .L5 xs f)
  | [], f, _ => by cases f <;> exact no011111_nil
  | _ :: _, 0, _ => no011111_nil
  | (.L5, _) :: _, _ + 1, _ => by rw [takeNonTw_L5]; exact no011111_nil
  | (.L1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow1]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk := no011111_take (no011111_pow1 (d + 1) (xs := []) no011111_nil) (f + 1)
        rw [List.append_nil] at htk; exact htk
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow1]; omega)
        rw [htk]
        exact no011111_pow1 (d + 1) (takeNonTw_L_no011111 rest _ (validL_tail hv))
  | (.L01, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L01]
      by_cases hf : f + 1 ≤ 2 * (d + 1)
      · have hrem : f + 1 - ((([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow01]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk := no011111_take (no011111_pow01 d (xs := []) no011111_nil (fun ⟨h0, _⟩ => by cases h0)) (f + 1)
        rw [List.append_nil] at htk; exact htk
      · have htk : (([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0, 1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow01]; omega)
        rw [htk]
        refine no011111_pow01 d (takeNonTw_L_no011111 rest _ (validL_tail hv)) ?_
        refine takeNonTw_L_not_1111 rest _ (validL_tail hv) ?_
        intro k r heq; subst heq
        exact validL_N01_N1_bound hv

private theorem coalesced_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → GuardedCoalescedWord specL .L5 xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_L (validL_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_L_no011111 (f :: rest) (3 * (specL.word .L5).length) hv
      have hpow : (specL.word .L5 ^ 2) = [(0 : Fin 2), 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] := rfl
      have get_eq : ∀ k, k < 6 →
          (takeNonTwPrefix specL .L5 (f :: rest) (3 * (specL.word .L5).length))[p.length + k]? =
            ([(0 : Fin 2), 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 12; omega)] at hq
        exact hq.symm
      exact hno p.length ⟨get_eq 0 (by omega), get_eq 1 (by omega), get_eq 2 (by omega),
        get_eq 3 (by omega), get_eq 4 (by omega), get_eq 5 (by omega)⟩

-- ============================================================================
-- Section 5: Global Injectivity & True Cantor Nowhere-Density (`NoFactor [0,0,1]`)
-- ============================================================================

private theorem encR_R0_zero (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, 0) :: xs) = (0 : Fin 2) >> encGuardedHalf specR xs := rfl

private theorem encR_R0_succ (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d + 1) :: xs) = (0 : Fin 2) >> encGuardedHalf specR ((.R0, d) :: xs) := by
  rw [encR_R0, encR_R0, lb_pow_0_succ]

private theorem encR_R1_zero (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, 0) :: xs) = (1 : Fin 2) >> encGuardedHalf specR xs := rfl

private theorem encR_R1_succ (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d + 1) :: xs) = (1 : Fin 2) >> encGuardedHalf specR ((.R1, d) :: xs) := by
  rw [encR_R1, encR_R1, lb_pow_1_succ]

private theorem encR_RW_zero (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RW, 0) :: xs) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specR xs := rfl

private theorem encR_RW_succ (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RW, d + 1) :: xs) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specR ((.RW, d) :: xs) := by
  rw [encR_RW, encR_RW, lb_pow_W_succ]

private theorem encL_L1_zero (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, 0) :: xs) = (1 : Fin 2) >> encGuardedHalf specL xs := rfl

private theorem encL_L1_succ (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d + 1) :: xs) = (1 : Fin 2) >> encGuardedHalf specL ((.L1, d) :: xs) := by
  rw [encL_L1, encL_L1, lb_pow_1_succ]

private theorem encL_L01_zero (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, 0) :: xs) = (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs := rfl

private theorem encL_L01_succ (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d + 1) :: xs) =
      (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L01, d) :: xs) := by
  rw [encL_L01, encL_L01, lb_pow_01_succ]

private theorem encL_L5_zero (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L5, 0) :: xs) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specL xs := rfl

private theorem encL_L5_succ (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L5, d + 1) :: xs) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specL ((.L5, d) :: xs) := by
  rw [encL_L5, encL_L5, lb_pow_N5_succ]

private theorem encR_head_R0 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R0, d) :: xs)).head = 0 := by
  rw [encR_R0, lb_pow_0_succ, ListBlank.head_cons]

private theorem encR_head_R1 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R1, d) :: xs)).head = 1 := by
  rw [encR_R1, lb_pow_1_succ, ListBlank.head_cons]

private theorem encR_head_RW (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.RW, d) :: xs)).head = 0 := by
  rw [encR_RW, lb_pow_W_succ, ListBlank.head_cons]

private theorem encL_head_L1 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L1, d) :: xs)).head = 1 := by
  rw [encL_L1, lb_pow_1_succ, ListBlank.head_cons]

private theorem encL_head_L01 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L01, d) :: xs)).head = 0 := by
  rw [encL_L01, lb_pow_01_succ, ListBlank.head_cons]

private theorem encL_head_L5 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L5, d) :: xs)).head = 0 := by
  rw [encL_L5, lb_pow_N5_succ, ListBlank.head_cons]

private theorem encR_head_zero_of_not_R1 {xs : List (TokR × ℕ)}
    (hno : ∀ d r, xs ≠ (.R1, d) :: r) : (encGuardedHalf specR xs).head = 0 := by
  cases xs with
  | nil => rfl
  | cons a rs =>
      rcases a with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (hno d rs)
      | R0 => exact encR_head_R0 d rs
      | RW => exact encR_head_RW d rs

private theorem encL_head_zero_of_not_L1 {xs : List (TokL × ℕ)}
    (hno : ∀ d r, xs ≠ (.L1, d) :: r) : (encGuardedHalf specL xs).head = 0 := by
  cases xs with
  | nil => rfl
  | cons a rs =>
      rcases a with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hno d rs)
      | L01 => exact encL_head_L01 d rs
      | L5 => exact encL_head_L5 d rs

private theorem lb_pow0_nth (n : ℕ) (t : ListBlank (Fin 2)) (j : ℕ) :
    ((([0] : List (Fin 2)) ^ n) +> t).nth (n + j) = t.nth j := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
      rw [Nat.succ_add, lb_pow_0_succ, ListBlank.nth_succ, ListBlank.tail_cons, ih]

private theorem encR_ne_default {xs : List (TokR × ℕ)} (hv : validR xs = true) (hne : xs ≠ []) :
    encGuardedHalf specR xs ≠ default := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
      rcases a with ⟨t, d⟩
      cases t with
      | R1 =>
          intro h
          have h0 := congrArg ListBlank.head h
          rw [encR_head_R1, default_head] at h0; cases h0
      | RW =>
          intro h
          have h2 := congrArg (fun x => x.nth 2) h
          rw [encR_RW, lb_pow_W_succ] at h2
          simp only [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons,
            default_head, default_tail] at h2
          cases h2
      | R0 =>
          cases rest with
          | nil => simp only [validR] at hv; cases hv
          | cons b rs2 =>
              rcases b with ⟨tb, kb⟩
              cases tb with
              | R0 => exfalso; exact validR_ne_head hv rfl
              | R1 =>
                  intro h
                  have hn := congrArg (fun x => x.nth (d + 1 + 0)) h
                  rw [encR_R0, lb_pow0_nth, ListBlank.nth_zero, encR_head_R1] at hn
                  have hd : (default : ListBlank (Fin 2)).nth (d + 1 + 0) = 0 := rfl
                  rw [hd] at hn; cases hn
              | RW =>
                  intro h
                  have hn := congrArg (fun x => x.nth (d + 1 + 2)) h
                  rw [encR_R0, lb_pow0_nth, encR_RW, lb_pow_W_succ] at hn
                  have hd : (default : ListBlank (Fin 2)).nth (d + 1 + 2) = 0 := rfl
                  rw [hd] at hn
                  simp only [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at hn
                  cases hn

private theorem encR_R0_ne_RW {d₁ d₂ : ℕ} {rs₁ rs₂ : List (TokR × ℕ)}
    (hv₁ : validR ((.R0, d₁) :: rs₁) = true) :
    encGuardedHalf specR ((.R0, d₁) :: rs₁) ≠ encGuardedHalf specR ((.RW, d₂) :: rs₂) := by
  intro h
  rw [encR_RW, lb_pow_W_succ] at h
  match d₁ with
  | 0 =>
      rw [encR_R0_zero] at h
      have ht := (cons_inj_lb h).2
      cases rs₁ with
      | nil => simp only [validR] at hv₁; cases hv₁
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R0 => exfalso; exact validR_ne_head hv₁ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_R1, ListBlank.head_cons] at h0; cases h0
          | RW =>
              rw [encR_RW, lb_pow_W_succ] at ht
              have ht2 := (cons_inj_lb ht).2
              have h0 := congrArg ListBlank.head ht2
              simp only [ListBlank.head_cons] at h0; cases h0
  | 1 =>
      rw [encR_R0_succ, encR_R0_zero] at h
      have ht2 := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₁ with
      | nil => simp only [validR] at hv₁; cases hv₁
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R0 => exfalso; exact validR_ne_head hv₁ rfl
          | RW =>
              have h0 := congrArg ListBlank.head ht2
              rw [encR_head_RW, ListBlank.head_cons] at h0; cases h0
          | R1 =>
              have hbd := validR_D0_D1_bound hv₁
              have hkb : kb < 3 := by omega
              have hno : ∀ d r, rs1' ≠ (.R1, d) :: r := by
                intro d r heq; subst heq; exact validR_ne_head (validR_tail hv₁) rfl
              have hhd0 := encR_head_zero_of_not_R1 hno
              match kb with
              | 0 =>
                  rw [encR_R1_zero] at ht2
                  have h0 := congrArg ListBlank.head (cons_inj_lb ht2).2
                  rw [hhd0, ListBlank.head_cons] at h0; cases h0
              | 1 =>
                  rw [encR_R1_succ, encR_R1_zero] at ht2
                  have h0 := congrArg ListBlank.head (cons_inj_lb (cons_inj_lb ht2).2).2
                  rw [hhd0, ListBlank.head_cons] at h0; cases h0
              | 2 =>
                  rw [encR_R1_succ, encR_R1_succ, encR_R1_zero] at ht2
                  have h0 := congrArg ListBlank.head (cons_inj_lb (cons_inj_lb (cons_inj_lb ht2).2).2).2
                  rw [hhd0, ListBlank.head_cons] at h0; cases h0
              | _ + 3 => omega
  | d₁' + 2 =>
      rw [encR_R0_succ, encR_R0_succ] at h
      have ht2 := (cons_inj_lb (cons_inj_lb h).2).2
      have h0 := congrArg ListBlank.head ht2
      rw [encR_head_R0, ListBlank.head_cons] at h0; cases h0

private theorem encR_inj : ∀ {xs₁ xs₂ : List (TokR × ℕ)},
    validR xs₁ = true → validR xs₂ = true →
    encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, hv₂, h => absurd h.symm (encR_ne_default hv₂ (List.cons_ne_nil r rs))
  | r :: rs, [], hv₁, _, h => absurd h (encR_ne_default hv₁ (List.cons_ne_nil r rs))
  | (.R0, d₁) :: rs₁, (.R1, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_head_R0, encR_head_R1] at h0; cases h0
  | (.R1, d₁) :: rs₁, (.R0, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_head_R1, encR_head_R0] at h0; cases h0
  | (.RW, d₁) :: rs₁, (.R1, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_head_RW, encR_head_R1] at h0; cases h0
  | (.R1, d₁) :: rs₁, (.RW, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_head_R1, encR_head_RW] at h0; cases h0
  | (.R0, _) :: _, (.RW, _) :: _, hv₁, _, h => absurd h (encR_R0_ne_RW hv₁)
  | (.RW, _) :: _, (.R0, _) :: _, _, hv₂, h => absurd h.symm (encR_R0_ne_RW hv₂)
  | (.R0, 0) :: rs₁, (.R0, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R0_zero, encR_R0_zero] at h
      exact congrArg _ (encR_inj (validR_tail hv₁) (validR_tail hv₂) (cons_inj_lb h).2)
  | (.R0, 0) :: rs₁, (.R0, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R0_zero, encR_R0_succ] at h
      have ht := (cons_inj_lb h).2
      cases rs₁ with
      | nil => simp only [validR] at hv₁; cases hv₁
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R0 => exfalso; exact validR_ne_head hv₁ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_R1, encR_head_R0] at h0; cases h0
          | RW => exact absurd ht.symm (encR_R0_ne_RW (validR_dec hv₂))
  | (.R0, d₁ + 1) :: rs₁, (.R0, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R0_succ, encR_R0_zero] at h
      have ht := (cons_inj_lb h).2
      cases rs₂ with
      | nil => simp only [validR] at hv₂; cases hv₂
      | cons b rs2' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R0 => exfalso; exact validR_ne_head hv₂ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_R0, encR_head_R1] at h0; cases h0
          | RW => exact absurd ht (encR_R0_ne_RW (validR_dec hv₁))
  | (.R0, d₁ + 1) :: rs₁, (.R0, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R0_succ, encR_R0_succ] at h
      have heq := encR_inj (validR_dec hv₁) (validR_dec hv₂) (cons_inj_lb h).2
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]
  | (.R1, 0) :: rs₁, (.R1, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R1_zero, encR_R1_zero] at h
      exact congrArg _ (encR_inj (validR_tail hv₁) (validR_tail hv₂) (cons_inj_lb h).2)
  | (.R1, 0) :: rs₁, (.R1, d₂ + 1) :: rs₂, hv₁, _, h => by
      rw [encR_R1_zero, encR_R1_succ] at h
      have h0 := congrArg ListBlank.head (cons_inj_lb h).2
      have hno : ∀ d r, rs₁ ≠ (.R1, d) :: r := by
        intro d r heq; subst heq; exact validR_ne_head hv₁ rfl
      rw [encR_head_zero_of_not_R1 hno, encR_head_R1] at h0; cases h0
  | (.R1, d₁ + 1) :: rs₁, (.R1, 0) :: rs₂, _, hv₂, h => by
      rw [encR_R1_succ, encR_R1_zero] at h
      have h0 := congrArg ListBlank.head (cons_inj_lb h).2
      have hno : ∀ d r, rs₂ ≠ (.R1, d) :: r := by
        intro d r heq; subst heq; exact validR_ne_head hv₂ rfl
      rw [encR_head_R1, encR_head_zero_of_not_R1 hno] at h0; cases h0
  | (.R1, d₁ + 1) :: rs₁, (.R1, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R1_succ, encR_R1_succ] at h
      have heq := encR_inj (validR_dec hv₁) (validR_dec hv₂) (cons_inj_lb h).2
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]
  | (.RW, 0) :: rs₁, (.RW, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_RW_zero, encR_RW_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      exact congrArg _ (encR_inj (validR_tail hv₁) (validR_tail hv₂) ht)
  | (.RW, 0) :: rs₁, (.RW, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_RW_zero, encR_RW_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      cases rs₁ with
      | nil => exact absurd ht.symm (encR_ne_default (validR_dec hv₂) (List.cons_ne_nil _ _))
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | RW => exfalso; exact validR_ne_head hv₁ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_R1, encR_head_RW] at h0; cases h0
          | R0 => exact absurd ht (encR_R0_ne_RW (validR_tail hv₁))
  | (.RW, d₁ + 1) :: rs₁, (.RW, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_RW_succ, encR_RW_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      cases rs₂ with
      | nil => exact absurd ht (encR_ne_default (validR_dec hv₁) (List.cons_ne_nil _ _))
      | cons b rs2' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | RW => exfalso; exact validR_ne_head hv₂ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_RW, encR_head_R1] at h0; cases h0
          | R0 => exact absurd ht.symm (encR_R0_ne_RW (validR_tail hv₂))
  | (.RW, d₁ + 1) :: rs₁, (.RW, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_RW_succ, encR_RW_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      have heq := encR_inj (validR_dec hv₁) (validR_dec hv₂) ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]

private theorem encL_ne_default {xs : List (TokL × ℕ)} (hne : xs ≠ []) :
    encGuardedHalf specL xs ≠ default := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
      rcases a with ⟨t, d⟩
      cases t with
      | L1 =>
          intro h
          have h0 := congrArg ListBlank.head h
          rw [encL_head_L1, default_head] at h0; cases h0
      | L01 =>
          intro h
          have h1 := congrArg (fun x => x.nth 1) h
          rw [encL_L01, lb_pow_01_succ, ListBlank.nth_succ, ListBlank.tail_cons,
            ListBlank.nth_zero, ListBlank.head_cons] at h1
          have hd : (default : ListBlank (Fin 2)).nth 1 = 0 := rfl
          rw [hd] at h1; cases h1
      | L5 =>
          intro h
          have h1 := congrArg (fun x => x.nth 1) h
          rw [encL_L5, lb_pow_N5_succ, ListBlank.nth_succ, ListBlank.tail_cons,
            ListBlank.nth_zero, ListBlank.head_cons] at h1
          have hd : (default : ListBlank (Fin 2)).nth 1 = 0 := rfl
          rw [hd] at h1; cases h1

private theorem encL_L01_ne_L5 {d₁ d₂ : ℕ} {rs₁ rs₂ : List (TokL × ℕ)}
    (hv₁ : validL ((.L01, d₁) :: rs₁) = true) :
    encGuardedHalf specL ((.L01, d₁) :: rs₁) ≠ encGuardedHalf specL ((.L5, d₂) :: rs₂) := by
  intro h
  rw [encL_L5, lb_pow_N5_succ] at h
  cases d₁ with
  | succ d₁' =>
      rw [encL_L01_succ] at h
      have ht2 := (cons_inj_lb (cons_inj_lb h).2).2
      have h0 := congrArg ListBlank.head ht2
      rw [encL_head_L01, ListBlank.head_cons] at h0; cases h0
  | zero =>
      rw [encL_L01_zero] at h
      have ht2 := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₁ with
      | nil =>
          have h0 := congrArg ListBlank.head ht2
          rw [encL_nil, default_head, ListBlank.head_cons] at h0; cases h0
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L01 => exfalso; exact validL_ne_head hv₁ rfl
          | L5 =>
              have h0 := congrArg ListBlank.head ht2
              rw [encL_head_L5, ListBlank.head_cons] at h0; cases h0
          | L1 =>
              have hkb : kb < 3 := validL_N01_N1_bound hv₁
              have hno : ∀ d r, rs1' ≠ (.L1, d) :: r := by
                intro d r heq; subst heq; exact validL_ne_head (validL_tail hv₁) rfl
              have hhd0 := encL_head_zero_of_not_L1 hno
              match kb with
              | 0 =>
                  rw [encL_L1_zero] at ht2
                  have h0 := congrArg ListBlank.head (cons_inj_lb ht2).2
                  rw [hhd0, ListBlank.head_cons] at h0; cases h0
              | 1 =>
                  rw [encL_L1_succ, encL_L1_zero] at ht2
                  have h0 := congrArg ListBlank.head (cons_inj_lb (cons_inj_lb ht2).2).2
                  rw [hhd0, ListBlank.head_cons] at h0; cases h0
              | 2 =>
                  rw [encL_L1_succ, encL_L1_succ, encL_L1_zero] at ht2
                  have h0 := congrArg ListBlank.head (cons_inj_lb (cons_inj_lb (cons_inj_lb ht2).2).2).2
                  rw [hhd0, ListBlank.head_cons] at h0; cases h0
              | _ + 3 => omega

private theorem encL_inj : ∀ {xs₁ xs₂ : List (TokL × ℕ)},
    validL xs₁ = true → validL xs₂ = true →
    encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, _, h => absurd h.symm (encL_ne_default (List.cons_ne_nil r rs))
  | r :: rs, [], _, _, h => absurd h (encL_ne_default (List.cons_ne_nil r rs))
  | (.L1, d₁) :: rs₁, (.L01, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_head_L1, encL_head_L01] at h0; cases h0
  | (.L01, d₁) :: rs₁, (.L1, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_head_L01, encL_head_L1] at h0; cases h0
  | (.L1, d₁) :: rs₁, (.L5, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_head_L1, encL_head_L5] at h0; cases h0
  | (.L5, d₁) :: rs₁, (.L1, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_head_L5, encL_head_L1] at h0; cases h0
  | (.L01, _) :: _, (.L5, _) :: _, hv₁, _, h => absurd h (encL_L01_ne_L5 hv₁)
  | (.L5, _) :: _, (.L01, _) :: _, _, hv₂, h => absurd h.symm (encL_L01_ne_L5 hv₂)
  | (.L1, 0) :: rs₁, (.L1, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L1_zero, encL_L1_zero] at h
      exact congrArg _ (encL_inj (validL_tail hv₁) (validL_tail hv₂) (cons_inj_lb h).2)
  | (.L1, 0) :: rs₁, (.L1, d₂ + 1) :: rs₂, hv₁, _, h => by
      rw [encL_L1_zero, encL_L1_succ] at h
      have h0 := congrArg ListBlank.head (cons_inj_lb h).2
      have hno : ∀ d r, rs₁ ≠ (.L1, d) :: r := by
        intro d r heq; subst heq; exact validL_ne_head hv₁ rfl
      rw [encL_head_zero_of_not_L1 hno, encL_head_L1] at h0; cases h0
  | (.L1, d₁ + 1) :: rs₁, (.L1, 0) :: rs₂, _, hv₂, h => by
      rw [encL_L1_succ, encL_L1_zero] at h
      have h0 := congrArg ListBlank.head (cons_inj_lb h).2
      have hno : ∀ d r, rs₂ ≠ (.L1, d) :: r := by
        intro d r heq; subst heq; exact validL_ne_head hv₂ rfl
      rw [encL_head_L1, encL_head_zero_of_not_L1 hno] at h0; cases h0
  | (.L1, d₁ + 1) :: rs₁, (.L1, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L1_succ, encL_L1_succ] at h
      have heq := encL_inj (validL_dec hv₁) (validL_dec hv₂) (cons_inj_lb h).2
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]
  | (.L01, 0) :: rs₁, (.L01, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L01_zero, encL_L01_zero] at h
      exact congrArg _ (encL_inj (validL_tail hv₁) (validL_tail hv₂) (cons_inj_lb (cons_inj_lb h).2).2)
  | (.L01, 0) :: rs₁, (.L01, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L01_zero, encL_L01_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₁ with
      | nil => exact absurd ht.symm (encL_ne_default (List.cons_ne_nil _ _))
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L01 => exfalso; exact validL_ne_head hv₁ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L1, encL_head_L01] at h0; cases h0
          | L5 => exact absurd ht.symm (encL_L01_ne_L5 (validL_dec hv₂))
  | (.L01, d₁ + 1) :: rs₁, (.L01, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L01_succ, encL_L01_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₂ with
      | nil => exact absurd ht (encL_ne_default (List.cons_ne_nil _ _))
      | cons b rs2' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L01 => exfalso; exact validL_ne_head hv₂ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L01, encL_head_L1] at h0; cases h0
          | L5 => exact absurd ht (encL_L01_ne_L5 (validL_dec hv₁))
  | (.L01, d₁ + 1) :: rs₁, (.L01, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L01_succ, encL_L01_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      have heq := encL_inj (validL_dec hv₁) (validL_dec hv₂) ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]
  | (.L5, 0) :: rs₁, (.L5, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L5_zero, encL_L5_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      exact congrArg _ (encL_inj (validL_tail hv₁) (validL_tail hv₂) ht)
  | (.L5, 0) :: rs₁, (.L5, d₂ + 1) :: rs₂, hv₁, _, h => by
      rw [encL_L5_zero, encL_L5_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      cases rs₁ with
      | nil => exact absurd ht.symm (encL_ne_default (List.cons_ne_nil _ _))
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L5 => exfalso; exact validL_ne_head hv₁ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L1, encL_head_L5] at h0; cases h0
          | L01 => exact absurd ht (encL_L01_ne_L5 (validL_tail hv₁))
  | (.L5, d₁ + 1) :: rs₁, (.L5, 0) :: rs₂, _, hv₂, h => by
      rw [encL_L5_succ, encL_L5_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      cases rs₂ with
      | nil => exact absurd ht (encL_ne_default (List.cons_ne_nil _ _))
      | cons b rs2' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L5 => exfalso; exact validL_ne_head hv₂ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L5, encL_head_L1] at h0; cases h0
          | L01 => exact absurd ht.symm (encL_L01_ne_L5 (validL_tail hv₂))
  | (.L5, d₁ + 1) :: rs₁, (.L5, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L5_succ, encL_L5_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      have heq := encL_inj (validL_dec hv₁) (validL_dec hv₂) ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]

private theorem evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro s₁ s₂ hv₁ hv₂ heq
  rcases s₁ with ⟨m₁, L₁, R₁⟩
  rcases s₂ with ⟨m₂, L₂, R₂⟩
  rw [evalValid_iff] at hv₁ hv₂
  dsimp only at hv₁ hv₂
  cases m₁ <;> cases m₂ <;> simp only [evalStackCfg] at heq
  · -- mA, mA
    have ht := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.left ht)
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := congrArg Tape.right ht
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · -- mB, mB
    have ht := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.left ht)
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := congrArg Tape.right ht
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · -- mC, mC
    have ht := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := congrArg Tape.left ht
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.right ht)
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · -- mD, mD
    have ht := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := congrArg Tape.left ht
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.right ht)
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]

-- True Cantor nowhere density on `L` (`NoFactor [0, 0, 1]`)

private theorem no001_cons1 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((1 : Fin 2) >> t).nth pos = 0 ∧
      ((1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((1 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero => simp only [ListBlank.nth_zero, ListBlank.head_cons] at h0; cases h0
  | succ p =>
      rw [ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 1 + 1 = (p + 1) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 1 + 2 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no001_pow1 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([1] : List (Fin 2)) ^ n) +> t).nth pos = 0 ∧
      ((([1] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 0 ∧
      ((([1] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [list_pow_succ_left, append_assoc_lb]; exact no001_cons1 ih

private theorem no001_cons01 {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((0 : Fin 2) >> (1 : Fin 2) >> t).nth pos = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 1) = 0 ∧
      ((0 : Fin 2) >> (1 : Fin 2) >> t).nth (pos + 2) = 1) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => simp only [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h1; cases h1
  | 1 => simp only [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at h0; cases h0
  | p + 2 =>
      rw [show p + 2 = (p + 1) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
          ListBlank.nth_succ, ListBlank.tail_cons] at h0
      rw [show p + 2 + 1 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
          show p + 2 = (p + 1) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h1
      rw [show p + 2 + 2 = (p + 3) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons,
          show p + 3 = (p + 2) + 1 by omega, ListBlank.nth_succ, ListBlank.tail_cons] at h2
      exact ht p ⟨h0, h1, h2⟩

private theorem no001_pow01 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([0, 1] : List (Fin 2)) ^ n) +> t).nth pos = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 0 ∧
      ((([0, 1] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [list_pow_succ_left, append_assoc_lb]; exact no001_cons01 ih

private theorem no001_powN5 (n : ℕ) {t : ListBlank (Fin 2)}
    (ht : ∀ pos : ℕ, ¬(t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)) :
    ∀ pos : ℕ, ¬(((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ n) +> t).nth pos = 0 ∧
      ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ n) +> t).nth (pos + 1) = 0 ∧
      ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ n) +> t).nth (pos + 2) = 1) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
      rw [lb_pow_N5_succ]
      exact no001_cons01 (no001_cons1 (no001_cons1 (no001_cons1 (no001_cons1 ih))))

private theorem no001_encL : ∀ (xs : List (TokL × ℕ)) (pos : ℕ),
    ¬((encGuardedHalf specL xs).nth pos = 0 ∧
      (encGuardedHalf specL xs).nth (pos + 1) = 0 ∧
      (encGuardedHalf specL xs).nth (pos + 2) = 1)
  | [], pos => by
      intro ⟨_, _, h2⟩
      have hd : (default : ListBlank (Fin 2)).nth (pos + 2) = 0 := rfl
      rw [encL_nil, hd] at h2; cases h2
  | (.L1, d) :: rs, pos => by rw [encL_L1]; exact no001_pow1 (d + 1) (no001_encL rs) pos
  | (.L01, d) :: rs, pos => by rw [encL_L01]; exact no001_pow01 (d + 1) (no001_encL rs) pos
  | (.L5, d) :: rs, pos => by rw [encL_L5]; exact no001_powN5 (d + 1) (no001_encL rs) pos

private theorem nd_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specL s.L) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no001_encL s.L pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 6: Raw-TM Micro-Steps, `GSFinalStepDir` & 6 Live Inductive Sweeps
-- ============================================================================

private theorem mstep_0 (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c := rfl

private theorem mstep_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {a b : ℕ}
    (h1 : multiStep target_tm c₁ a = some c₂) (h2 : multiStep target_tm c₂ b = some c₃) :
    multiStep target_tm c₁ (a + b) = some c₃ :=
  BusyBeaver.multiStep_trans h1 h2

private theorem mstep_cons {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h1 : step target_tm c₁ = some c₂) (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (n + 1) = some c₃ := by
  rw [BusyBeaver.multiStep_of_step h1]; exact h2

private theorem headN_cons (q : Fin 6) (a : Fin 2) (d n : ListBlank (Fin 2)) :
    (((a >> n)) <{{q}} (d)) = ⟨some q, ⟨a, n, d⟩⟩ := by
  rw [ListBlank.head_cons, ListBlank.tail_cons]

private theorem headD_cons (q : Fin 6) (a : Fin 2) (d n : ListBlank (Fin 2)) :
    ((n) {{q}}> ((a >> d))) = ⟨some q, ⟨a, n, d⟩⟩ := by
  rw [ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_headN {q : Fin 6} {a : Fin 2} {d n : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, n, d⟩⟩ = some c') :
    step target_tm (((a >> n)) <{{q}} (d)) = some c' := by
  rw [headN_cons]; exact h

private theorem step_headD {q : Fin 6} {a : Fin 2} {d n : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, n, d⟩⟩ = some c') :
    step target_tm ((n) {{q}}> ((a >> d))) = some c' := by
  rw [headD_cons]; exact h

private theorem raw_A0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, n, d⟩⟩ =
      some ((n) <{{(0 : Fin 6)}} ((1 : Fin 2) >> d)) := rfl
private theorem raw_A1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, n, d⟩⟩ =
      some ((n) <{{(2 : Fin 6)}} ((1 : Fin 2) >> d)) := rfl
private theorem raw_B0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨0, n, d⟩⟩ =
      some (((1 : Fin 2) >> n) {{(1 : Fin 6)}}> (d)) := rfl
private theorem raw_B1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨1, n, d⟩⟩ =
      some (((0 : Fin 2) >> n) {{(5 : Fin 6)}}> (d)) := rfl
private theorem raw_C0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, n, d⟩⟩ =
      some ((n) <{{(2 : Fin 6)}} ((1 : Fin 2) >> d)) := rfl
private theorem raw_C1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, n, d⟩⟩ =
      some (((1 : Fin 2) >> n) {{(3 : Fin 6)}}> (d)) := rfl
private theorem raw_D0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, n, d⟩⟩ =
      some (((1 : Fin 2) >> n) {{(0 : Fin 6)}}> (d)) := rfl
private theorem raw_D1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, n, d⟩⟩ =
      some (((1 : Fin 2) >> n) {{(4 : Fin 6)}}> (d)) := rfl
private theorem raw_E0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, n, d⟩⟩ =
      some (((1 : Fin 2) >> n) {{(1 : Fin 6)}}> (d)) := rfl
private theorem raw_E1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, n, d⟩⟩ =
      some (((0 : Fin 2) >> n) {{(1 : Fin 6)}}> (d)) := rfl
private theorem raw_F1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, n, d⟩⟩ =
      some ((n) <{{(2 : Fin 6)}} ((0 : Fin 2) >> d)) := rfl

private theorem raw_F0_halt (d n : ListBlank (Fin 2)) :
    (step target_tm ⟨some 5, ⟨0, n, d⟩⟩).isNone = true := rfl

private theorem dir_B0 (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ⟨some 0, ⟨0, n, d⟩⟩ = some Dir.right := rfl
private theorem dir_C0 (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ⟨some 1, ⟨0, n, d⟩⟩ = some Dir.left := rfl
private theorem dir_A0 (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ⟨some 2, ⟨0, n, d⟩⟩ = some Dir.left := rfl

private theorem dir_B0_headN (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((((0 : Fin 2) >> n)) <{{(0 : Fin 6)}} (d)) = some Dir.right := by
  rw [headN_cons]; exact dir_B0 d n

private theorem dir_B0_defaultN (d : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((default) <{{(0 : Fin 6)}} (d)) = some Dir.right := dir_B0 d default

private theorem dir_B0_defaultD (n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((n) {{(0 : Fin 6)}}> (default)) = some Dir.right := dir_B0 default n

private theorem dir_C0_headD (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((n) {{(1 : Fin 6)}}> (((0 : Fin 2) >> d))) = some Dir.left := by
  rw [headD_cons]; exact dir_C0 d n

private theorem dir_C0_defaultD (n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((n) {{(1 : Fin 6)}}> (default)) = some Dir.left := dir_C0 default n

private theorem dir_A0_headN (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((((0 : Fin 2) >> n)) <{{(2 : Fin 6)}} (d)) = some Dir.left := by
  rw [headN_cons]; exact dir_A0 d n

-- Live Inductive Sweep 1: `mA` sweeps `1^k` in direction `L` (`k` steps)
private theorem walk_A_1 (k : ℕ) (d n : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ k) +> n)) <{{(2 : Fin 6)}} (d)) [target_tm]⊢^{k}
      ((n) <{{(2 : Fin 6)}} (((([1] : List (Fin 2)) ^ k) +> d))) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
      rw [lb_pow_1_succ]
      have h1 := step_headN (raw_A1 d ((([1] : List (Fin 2)) ^ k) +> n))
      have h2 := ih ((1 : Fin 2) >> d)
      have hc := mstep_cons h1 h2
      have hcomm : (([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> d) =
          (([1] : List (Fin 2)) ^ (k + 1)) +> d := by
        rw [list_pow_add ([1] : List (Fin 2)) k 1, append_assoc_lb, list_pow_one]; rfl
      rw [hcomm] at hc
      exact hc

-- Live Inductive Sweep 2: `mB` sweeps `1^k` in direction `L` (`3 * k` steps)
private theorem step_B_1 (d n : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> n)) <{{(0 : Fin 6)}} (((1 : Fin 2) >> d))) [target_tm]⊢^{3}
      ((n) <{{(0 : Fin 6)}} (((1 : Fin 2) >> (0 : Fin 2) >> d))) :=
  mstep_cons (step_headN (raw_B1 ((1 : Fin 2) >> d) n))
    (mstep_cons (step_headD (raw_F1 d ((0 : Fin 2) >> n)))
      (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> d) n))
        (mstep_0 _)))

private theorem walk_B_1 (k : ℕ) (d n : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ k) +> n)) <{{(0 : Fin 6)}} (((1 : Fin 2) >> d))) [target_tm]⊢^{3 * k}
      ((n) <{{(0 : Fin 6)}} (((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ k) +> d)))) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
      rw [show 3 * (k + 1) = 3 + 3 * k by omega, lb_pow_1_succ]
      have h1 := step_B_1 d ((([1] : List (Fin 2)) ^ k) +> n)
      have h2 := ih ((0 : Fin 2) >> d)
      have hc := mstep_add h1 h2
      have hcomm : (([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> d) =
          (([0] : List (Fin 2)) ^ (k + 1)) +> d := by
        rw [list_pow_add ([0] : List (Fin 2)) k 1, append_assoc_lb, list_pow_one]; rfl
      rw [hcomm] at hc
      exact hc

-- Live Inductive Sweep 3: `mC` sweeps `1^(3*q)` in direction `R` (`3 * q` steps)
private theorem step_C_111 (d n : ListBlank (Fin 2)) :
    ((n) {{(1 : Fin 6)}}> (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d))) [target_tm]⊢^{3}
      ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)) {{(1 : Fin 6)}}> (d)) :=
  mstep_cons (step_headD (raw_C1 ((1 : Fin 2) >> (1 : Fin 2) >> d) n))
    (mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> d) ((1 : Fin 2) >> n)))
      (mstep_cons (step_headD (raw_E1 d ((1 : Fin 2) >> (1 : Fin 2) >> n)))
        (mstep_0 _)))

private theorem walk_C_111 (q : ℕ) (d n : ListBlank (Fin 2)) :
    ((n) {{(1 : Fin 6)}}> (((([1] : List (Fin 2)) ^ (3 * q)) +> d))) [target_tm]⊢^{3 * q}
      ((((([0, 1, 1] : List (Fin 2)) ^ q) +> n)) {{(1 : Fin 6)}}> (d)) := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih =>
      rw [show 3 * (q + 1) = 3 + 3 * q by omega, list_pow_add ([1] : List (Fin 2)) 3 (3 * q), append_assoc_lb]
      have h1 := step_C_111 ((([1] : List (Fin 2)) ^ (3 * q)) +> d) n
      have h2 := ih ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)
      have hc := mstep_add h1 h2
      have hcomm : (([0, 1, 1] : List (Fin 2)) ^ q) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n) =
          (([0, 1, 1] : List (Fin 2)) ^ (q + 1)) +> n := by
        rw [list_pow_add ([0, 1, 1] : List (Fin 2)) q 1, append_assoc_lb, list_pow_one]; rfl
      rw [hcomm] at hc
      exact hc

-- Live Inductive Sweep 4: `mD` sweeps `1^(3*q)` in direction `R` (`3 * q` steps)
private theorem step_D_111 (d n : ListBlank (Fin 2)) :
    ((n) {{(3 : Fin 6)}}> (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d))) [target_tm]⊢^{3}
      ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> n)) {{(3 : Fin 6)}}> (d)) :=
  mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (1 : Fin 2) >> d) n))
    (mstep_cons (step_headD (raw_E1 ((1 : Fin 2) >> d) ((1 : Fin 2) >> n)))
      (mstep_cons (step_headD (raw_C1 d ((0 : Fin 2) >> (1 : Fin 2) >> n)))
        (mstep_0 _)))

private theorem walk_D_111 (q : ℕ) (d n : ListBlank (Fin 2)) :
    ((n) {{(3 : Fin 6)}}> (((([1] : List (Fin 2)) ^ (3 * q)) +> d))) [target_tm]⊢^{3 * q}
      ((((([1, 0, 1] : List (Fin 2)) ^ q) +> n)) {{(3 : Fin 6)}}> (d)) := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih =>
      rw [show 3 * (q + 1) = 3 + 3 * q by omega, list_pow_add ([1] : List (Fin 2)) 3 (3 * q), append_assoc_lb]
      have h1 := step_D_111 ((([1] : List (Fin 2)) ^ (3 * q)) +> d) n
      have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> n)
      have hc := mstep_add h1 h2
      have hcomm : (([1, 0, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> n) =
          (([1, 0, 1] : List (Fin 2)) ^ (q + 1)) +> n := by
        rw [list_pow_add ([1, 0, 1] : List (Fin 2)) q 1, append_assoc_lb, list_pow_one]; rfl
      rw [hcomm] at hc
      exact hc

-- Live Inductive Sweep 5: `mD` sweeps `[0,0,1,1,1,1]^k` in direction `R` (`6 * k` steps)
private theorem step_D_W (d n : ListBlank (Fin 2)) :
    ((n) {{(3 : Fin 6)}}> (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d))) [target_tm]⊢^{6}
      ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)) {{(3 : Fin 6)}}> (d)) :=
  mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d) n))
    (mstep_cons (step_headD (raw_B0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d) ((1 : Fin 2) >> n)))
      (mstep_cons (step_headD (raw_C1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d) ((1 : Fin 2) >> (1 : Fin 2) >> n)))
        (step_D_111 d ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))))

private theorem walk_D_W (k : ℕ) (d n : ListBlank (Fin 2)) :
    ((n) {{(3 : Fin 6)}}> (((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> d))) [target_tm]⊢^{6 * k}
      ((((([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> n)) {{(3 : Fin 6)}}> (d)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      rw [show 6 * (k + 1) = 6 + 6 * k by omega, lb_pow_W_succ]
      have h1 := step_D_W ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> d) n
      have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)
      have hc := mstep_add h1 h2
      have hcomm : (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n) =
          (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> n := by
        rw [list_pow_add ([1, 0, 1, 1, 1, 1] : List (Fin 2)) k 1, append_assoc_lb, list_pow_one]; rfl
      rw [hcomm] at hc
      exact hc

-- Live Inductive Sweep 6: `mA` sweeps `[0,1,1,1,1,1]^(2*m)` in direction `L` (`30 * m` steps)
private theorem step_A_N5_one (d n : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)) <{{(2 : Fin 6)}} (d)) [target_tm]⊢^{16}
      ((n) <{{(0 : Fin 6)}} (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d))) := by
  have h1 := step_headN (raw_A0 d ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))
  have h2 := walk_B_1 5 d n
  exact mstep_cons h1 h2

private theorem step_B_N5_one (d n : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)) <{{(0 : Fin 6)}} (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d))) [target_tm]⊢^{14}
      ((n) <{{(2 : Fin 6)}} (((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ 1) +> d))) := by
  have h5 :
      ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)) <{{(0 : Fin 6)}} (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d))) [target_tm]⊢^{5}
      ((((([1] : List (Fin 2)) ^ 9) +> n)) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d))) :=
    mstep_cons (step_headN (raw_B0 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d)
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)))
      (mstep_cons (step_headD (raw_C1 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d)
          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)))
        (mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d)
            ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)))
          (mstep_cons (step_headD (raw_B0 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d)
              ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)))
            (mstep_cons (step_headD (raw_C0 ((0 : Fin 2) >> (0 : Fin 2) >> d)
                ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n)))
              (mstep_0 _)))))
  exact mstep_add h5 (walk_A_1 9 ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d) n)

private theorem walk_A_N5_pair (m : ℕ) (d n : ListBlank (Fin 2)) :
    ((((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (2 * m)) +> n)) <{{(2 : Fin 6)}} (d)) [target_tm]⊢^{30 * m}
      ((n) <{{(2 : Fin 6)}} (((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ m) +> d))) := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
      rw [show 30 * (m + 1) = 16 + 14 + 30 * m by omega,
        show 2 * (m + 1) = 2 + 2 * m by omega,
        list_pow_add ([0, 1, 1, 1, 1, 1] : List (Fin 2)) 2 (2 * m), append_assoc_lb]
      have h1 := step_A_N5_one d ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (2 * m)) +> n))
      have h2 := step_B_N5_one d ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (2 * m)) +> n)
      have h3 := ih ((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ 1) +> d)
      have hc := mstep_add (mstep_add h1 h2) h3
      have hcomm : (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ m) +>
          ((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ 1) +> d) =
          (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ (m + 1)) +> d := by
        rw [← append_assoc_lb, ← list_pow_add]
      rw [hcomm] at hc
      exact hc

-- ============================================================================
-- Section 7: `UnifiedJBLU` Constructors & `one_sided_word_stack_step_sound`
-- ============================================================================

private theorem jblu_same_N {D D' : List (TokR × ℕ)} {N N' : List (TokL × ℕ)}
    {rdD wrD rdN wrN n : ℕ} {peelD : Bool}
    (hn : 1 ≤ n)
    (hD : HalfUpdate specR D D' rdD wrD peelD)
    (hN : HalfUpdate specL N N' rdN wrN false)
    (hrd : rdD + rdN ≤ n + 16) (hwr : wrD + wrN ≤ n + 16)
    (hmono : D' = [] ∨ guardedStackBitLen specR D ≤ guardedStackBitLen specR D')
    (hpeel : peelD = true → guardedStackBitLen specR D < guardedStackBitLen specR D') :
    UnifiedJBLU specL specR false false 0 0 0 0 N N' D D' n := by
  refine ⟨hn, rdN, wrN, rdD, wrD, false, peelD, hN, hD, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro ⟨hL, _⟩; cases hL.1
  · intro _; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact ⟨hmono, trivial⟩
  · intro hf; cases hf
  · intro hp; left; simp only [Nat.zero_add]; exact hpeel hp

private theorem jblu_same_D {D D' : List (TokR × ℕ)} {N N' : List (TokL × ℕ)}
    {rdD wrD rdN wrN n : ℕ} {peelN : Bool}
    (hn : 1 ≤ n)
    (hD : HalfUpdate specR D D' rdD wrD false)
    (hN : HalfUpdate specL N N' rdN wrN peelN)
    (hrd : rdD + rdN ≤ n + 16) (hwr : wrD + wrN ≤ n + 16)
    (hmono : N' = [] ∨ guardedStackBitLen specL N ≤ guardedStackBitLen specL N')
    (hpeel : peelN = true → guardedStackBitLen specL N < guardedStackBitLen specL N') :
    UnifiedJBLU specL specR true true 0 0 0 0 N N' D D' n := by
  refine ⟨hn, rdN, wrN, rdD, wrD, peelN, false, hN, hD, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro ⟨_, hR⟩; cases hR.1
  · intro _; simp only [ite_true, Nat.zero_add]; exact ⟨hmono, trivial⟩
  · intro hp; left; simp only [Nat.zero_add]; exact hpeel hp
  · intro hf; cases hf

private theorem jblu_flip_N_D {D D' : List (TokR × ℕ)} {N N' : List (TokL × ℕ)}
    {rdD wrD rdN wrN n : ℕ} {peelD peelN : Bool}
    (hn : 1 ≤ n)
    (hD : HalfUpdate specR D D' rdD wrD peelD)
    (hN : HalfUpdate specL N N' rdN wrN peelN)
    (hrd : rdD + rdN ≤ n + 16) (hwr : wrD + wrN ≤ n + 16)
    (hpeelD : peelD = true → guardedStackBitLen specR D < guardedStackBitLen specR D')
    (hcons : peelN = true →
      guardedStackBitLen specL N < guardedStackBitLen specL N' ∨
      guardedStackBitLen specR D + guardedStackBitLen specL N ≤
        guardedStackBitLen specR D' + guardedStackBitLen specL N') :
    UnifiedJBLU specL specR false true 0 0 0 0 N N' D D' n := by
  refine ⟨hn, rdN, wrN, rdD, wrD, peelN, peelD, hN, hD, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro ⟨_, ⟨hpD, hngD⟩⟩; exact hngD (by simp only [Nat.zero_add]; exact hpeelD hpD)
  · intro h; cases h
  · intro hp
    rcases hcons hp with hlt | htot
    · left; simpa only [Nat.zero_add] using hlt
    · right; refine ⟨rfl, rfl, ?_⟩; simp only [Nat.zero_add]; omega
  · intro hp; left; simp only [Nat.zero_add]; exact hpeelD hp

private theorem jblu_flip_D_N {D D' : List (TokR × ℕ)} {N N' : List (TokL × ℕ)}
    {rdD wrD rdN wrN n : ℕ} {peelD peelN : Bool}
    (hn : 1 ≤ n)
    (hD : HalfUpdate specR D D' rdD wrD peelD)
    (hN : HalfUpdate specL N N' rdN wrN peelN)
    (hrd : rdD + rdN ≤ n + 16) (hwr : wrD + wrN ≤ n + 16)
    (hpeelN : peelN = true → guardedStackBitLen specL N < guardedStackBitLen specL N')
    (hcons : peelD = true →
      guardedStackBitLen specR D < guardedStackBitLen specR D' ∨
      guardedStackBitLen specR D + guardedStackBitLen specL N ≤
        guardedStackBitLen specR D' + guardedStackBitLen specL N') :
    UnifiedJBLU specL specR true false 0 0 0 0 N N' D D' n := by
  refine ⟨hn, rdN, wrN, rdD, wrD, peelN, peelD, hN, hD, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨hpN, hngN⟩, _⟩; exact hngN (by simp only [Nat.zero_add]; exact hpeelN hpN)
  · intro h; cases h
  · intro hp; left; simp only [Nat.zero_add]; exact hpeelN hp
  · intro hp
    rcases hcons hp with hlt | htot
    · left; simpa only [Nat.zero_add] using hlt
    · right; refine ⟨rfl, rfl, ?_⟩; simp only [Nat.zero_add]; omega

private theorem step_pack {A B C D : Prop} (ha : A) (hbc : B ∧ C) (hd : D) : A ∧ B ∧ C ∧ D :=
  ⟨ha, hbc.1, hbc.2, hd⟩

private def consL1Opt (k : ℕ) : List (TokL × ℕ) :=
  match k with
  | 0 => []
  | k' + 1 => [(.L1, k')]

-- Helper for `mB` on `(.R1, k + 1) :: restD`
private theorem halfUpdate_mB_R1_succ (d k : ℕ) {restD : List (TokR × ℕ)}
    (hv : validR ((.R1, k + 1) :: restD) = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ d + 6 ∧
      HalfUpdate specR ((.R1, k + 1) :: restD)
        (pushR1 1 (pushR0 (d + 1) ((.R1, k) :: restD))) rd wr peel ∧
      guardedStackBitLen specR ((.R1, k + 1) :: restD) <
        guardedStackBitLen specR (pushR1 1 (pushR0 (d + 1) ((.R1, k) :: restD))) := by
  have hbl : guardedStackBitLen specR (pushR1 1 (pushR0 (d + 1) ((.R1, k) :: restD))) =
      1 + (d + 1) + (k + 1 + guardedStackBitLen specR restD) := by
    rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ (List.cons_ne_nil _ _)]
    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]; omega
  have hbl_lt : guardedStackBitLen specR ((.R1, k + 1) :: restD) <
      guardedStackBitLen specR (pushR1 1 (pushR0 (d + 1) ((.R1, k) :: restD))) := by
    rw [hbl]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]; omega
  cases d with
  | zero =>
      refine ⟨1, 2, decide (k < k + 1 ∧ 2 ≤ k + 1), by omega, by omega, ?_, hbl_lt⟩
      exact Or.inr ⟨[], [(.R1, 0), (.R0, 0)], .R1, k + 1, k, restD, rfl, rfl, by decide,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
          List.length_cons, List.length_nil]; omega, rfl⟩
  | succ d' =>
      match k with
      | 0 =>
          refine ⟨1, d' + 3, false, by omega, by omega, ?_, hbl_lt⟩
          exact Or.inr ⟨[], [(.R1, 0), (.R0, d' + 1)], .R1, 1, 0, restD, rfl, rfl, by decide,
            by decide,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
              List.length_cons, List.length_nil]; omega, rfl⟩
      | 1 =>
          refine ⟨1, d' + 3, true, by omega, by omega, ?_, hbl_lt⟩
          exact Or.inr ⟨[], [(.R1, 0), (.R0, d' + 1)], .R1, 2, 1, restD, rfl, rfl, by decide,
            by decide,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
              List.length_cons, List.length_nil]; omega, rfl⟩
      | 2 =>
          refine ⟨1, d' + 3, true, by omega, by omega, ?_, hbl_lt⟩
          exact Or.inr ⟨[], [(.R1, 0), (.R0, d' + 1)], .R1, 3, 2, restD, rfl, rfl, by decide,
            by decide,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
              List.length_cons, List.length_nil]; omega, rfl⟩
      | 3 =>
          have hbody : HalfUpdate specR ((.R1, 4) :: restD) (pushRW 1 restD) 5 6 false := by
            have h1 := hu_prepend_u specR [(.R1, 4)] (halfUpdate_pushRW 1 restD)
            simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using h1
          have h2 := hu_cons_R0_body d' (pushRW 1 restD) hbody
          have h3 := hu_prepend_v specR [(.R1, 0)] h2
          refine ⟨5, 1 + (d' + 6), false, by omega, by omega, ?_, hbl_lt⟩
          rw [pushR1_pushR0_eq]
          simp only [pushR0, pushR1]
          simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using h3
      | j + 4 =>
          have hno : ∀ k' r', restD ≠ (.R1, k') :: r' := by
            intro k' r' heq; subst heq; exact validR_ne_head hv rfl
          have hpush1 : pushR1 (j + 1) restD = (.R1, j) :: restD := by
            cases restD with
            | nil => rfl
            | cons a as =>
                rcases a with ⟨ta, da⟩
                cases ta with
                | R1 => exact absurd rfl (hno da as)
                | R0 => rfl
                | RW => rfl
          have hbody : HalfUpdate specR ((.R1, j + 5) :: restD)
              ((.RW, 0) :: (.R1, j) :: restD) 5 6 true :=
            Or.inr ⟨[], [(.RW, 0)], .R1, j + 5, j, restD, rfl, rfl, by decide,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                List.length_cons, List.length_nil]; omega,
              by symm; simp only [decide_eq_true_eq]; omega⟩
          have h2 := hu_cons_R0_body d' ((.RW, 0) :: (.R1, j) :: restD) hbody
          have h3 := hu_prepend_v specR [(.R1, 0)] h2
          refine ⟨5, 1 + (d' + 6), true, by omega, by omega, ?_, hbl_lt⟩
          rw [pushR1_pushR0_eq]
          simp only [pushR0]; rw [hpush1]; simp only [pushRW]
          simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using h3

-- Helper for `mD` / `mC` popping `(.R1, d + 2)` -> `consR1Rem ((d + 3) % 3) restD`
private theorem halfUpdate_pop_R1_rem (d : ℕ) (rest : List (TokR × ℕ)) :
    HalfUpdate specR ((.R1, d + 2) :: rest) (consR1Rem ((d + 3) % 3) rest)
      (d + 3) ((d + 3) % 3) false := by
  cases hrem : (d + 3) % 3 with
  | zero =>
      exact Or.inl ⟨[(.R1, d + 2)], [], rest, rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl, rfl⟩
  | succ r =>
      exact Or.inl ⟨[(.R1, d + 2)], [(.R1, r)], rest, rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero],
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl⟩

-- Helper for `mD` popping `(.R0, 0)`/`(.R0, 1)` before `(.R1, k₁)` -> `consR1Rem (k₁ % 3) rest`
private theorem halfUpdate_pop_prefix_R1_rem (pfx : List (TokR × ℕ)) (k₁ : ℕ) (rest : List (TokR × ℕ)) :
    HalfUpdate specR (pfx ++ (.R1, k₁) :: rest) (consR1Rem (k₁ % 3) rest)
      (guardedStackBitLen specR pfx + (k₁ + 1)) (k₁ % 3) false := by
  cases hrem : k₁ % 3 with
  | zero =>
      refine Or.inl ⟨pfx ++ [(.R1, k₁)], [], rest, by rw [List.append_assoc]; rfl, rfl, ?_, rfl, rfl⟩
      rw [stackLen_append]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero]
  | succ r =>
      refine Or.inl ⟨pfx ++ [(.R1, k₁)], [(.R1, r)], rest, by rw [List.append_assoc]; rfl, rfl, ?_, ?_, rfl⟩
      · rw [stackLen_append]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero]
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero]

private theorem step_mA_sound (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (hD : validR D = true) (hN : validL N = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hst : stepStack ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)) = some s') :
    evalOneSidedValid guardSpec (s') = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) (modeIsRight (s').mode)
        (gsEffCushionLen specL (modePfxL ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).L)
        (gsEffCushionLen specR (modePfxR ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).R)
        (gsEffCushionLen specL (modePfxL (s').mode) (s').L)
        (gsEffCushionLen specR (modePfxR (s').mode) (s').R)
        ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).L (s').L ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).R (s').R n ∧
      (modeIsRight ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode = true → modeIsRight (s').mode = false →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR))) n Dir.left) ∧
      (modeIsRight ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode = false → modeIsRight (s').mode = true →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR))) n Dir.right) ∧
      ((evalStackCfg ((⟨.mA, N, D⟩ : GuardedStackState StackMode TokL TokR))) [target_tm]⊢^{n} evalStackCfg (s')) := by
  cases N with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR1 1 hD⟩, 1, step_pack ?_ ?_ ?_⟩
      · exact jblu_same_N (by omega) (halfUpdate_pushR1 1 D) (hu_refl specL [])
          (by omega) (by omega) (Or.inr (by rw [bitlen_pushR1]; omega)) (by simp)
      · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
      · simp only [evalStackCfg, encL_nil, enc_pushR1, list_pow_one]
        exact mstep_cons (raw_A0 (encGuardedHalf specR D) default) (mstep_0 _)
  | cons r restN =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          refine ⟨(evalValid_iff _).mpr ⟨validL_tail hN, validR_pushR1 (d + 1) hD⟩,
            d + 1, step_pack ?_ ?_ ?_⟩
          · have huN : HalfUpdate specL ((.L1, d) :: restN) restN (d + 1) 0 false :=
              Or.inl ⟨[(.L1, d)], [], restN, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl, rfl⟩
            exact jblu_same_N (by omega) (halfUpdate_pushR1 (d + 1) D) huN
              (by omega) (by omega) (Or.inr (by rw [bitlen_pushR1]; omega)) (by simp)
          · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
          · simp only [evalStackCfg, encL_L1, enc_pushR1]
            exact walk_A_1 (d + 1) (encGuardedHalf specR D) (encGuardedHalf specL restN)
      | L01 =>
          cases d with
          | zero =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              rcases halfUpdate_pushR1_pushR0 0 0 hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hpeelD⟩
              refine ⟨(evalValid_iff _).mpr
                ⟨validL_tail hN, validR_pushR1 1 (validR_pushR0 1 hD)⟩,
                4, step_pack ?_ ?_ ?_⟩
              · have huN : HalfUpdate specL ((.L01, 0) :: restN) restN 2 0 false :=
                  Or.inl ⟨[(.L01, 0)], [], restN, rfl, rfl,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, Nat.add_zero], rfl, rfl⟩
                refine jblu_same_N (by omega) huD huN (by omega) (by omega) ?_ ?_
                · cases D with
                  | nil => exact Or.inr (by rw [bitlen_pushR1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                  | cons _ _ =>
                      exact Or.inr (by rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ (List.cons_ne_nil _ _)]; omega)
                · intro hp
                  have hne := hpeelD hp
                  rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ hne]; omega
              · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
              · simp only [evalStackCfg, encL_L01_zero, enc_pushR1, enc_pushR0, list_pow_one]
                exact mstep_cons (step_headN (raw_A0 (encGuardedHalf specR D) ((1 : Fin 2) >> encGuardedHalf specL restN)))
                  (mstep_cons (step_headN (raw_B1 ((1 : Fin 2) >> encGuardedHalf specR D) (encGuardedHalf specL restN)))
                    (mstep_cons (step_headD (raw_F1 (encGuardedHalf specR D) ((0 : Fin 2) >> encGuardedHalf specL restN)))
                      (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> encGuardedHalf specR D) (encGuardedHalf specL restN)))
                        (mstep_0 _))))
          | succ d' =>
              -- `(.L01, d' + 1) :: restN`
              have hvTail : validL (decTail .L01 d' restN) = true := by
                cases d' with
                | zero => exact validL_tail hN
                | succ d'' => exact validL_dec (validL_dec hN)
              have hEncTail : encGuardedHalf specL ((.L01, d' + 1) :: restN) =
                  (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                    encGuardedHalf specL (decTail .L01 d' restN) := by
                cases d' with
                | zero => rw [encL_L01_succ, encL_L01_zero]; rfl
                | succ d'' => rw [encL_L01_succ, encL_L01_succ]; rfl
              have huN_of : ∀ k : ℕ, ∃ rdN wrN peelN, rdN ≤ 4 ∧ wrN ≤ k ∧
                  HalfUpdate specL ((.L01, d' + 1) :: restN)
                    (pushL1 k (decTail .L01 d' restN)) rdN wrN peelN ∧
                  guardedStackBitLen specL (pushL1 k (decTail .L01 d' restN)) + 4 =
                    k + guardedStackBitLen specL ((.L01, d' + 1) :: restN) := by
                intro k
                cases d' with
                | zero =>
                    have h1 := hu_prepend_u specL [(.L01, 1)] (halfUpdate_pushL1 k restN)
                    refine ⟨4, k, false, by omega, by omega, ?_, ?_⟩
                    · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, Nat.add_zero] using h1
                    · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]; omega
                | succ d'' =>
                    have hpush : pushL1 k ((.L01, d'') :: restN) =
                        consL1Opt k ++ ((.L01, d'') :: restN) := by
                      cases k <;> rfl
                    refine ⟨4, k, decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2), by omega, by omega, ?_, ?_⟩
                    · change HalfUpdate specL ((.L01, d'' + 2) :: restN) (pushL1 k ((.L01, d'') :: restN)) _ _ _
                      rw [hpush]
                      exact Or.inr ⟨[], consL1Opt k, .L01, d'' + 2, d'', restN,
                        rfl, rfl, by decide,
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                        by cases k with
                          | zero => simp only [consL1Opt, guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega
                          | succ k' => simp only [consL1Opt, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                              List.length_cons, List.length_nil]; omega, rfl⟩
                    · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]; omega
              cases D with
              | nil =>
                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                  rcases huN_of 5 with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, hblN⟩
                  have h7 : ((encGuardedHalf specL ((.L01, d' + 1) :: restN)) <{{(2 : Fin 6)}} (default)) [target_tm]⊢^{7}
                        ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decTail .L01 d' restN))) {{(0 : Fin 6)}}> (default)) := by
                    rw [hEncTail]
                    have h1 := step_headN (raw_A0 (default : ListBlank (Fin 2)) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specL (decTail .L01 d' restN)))
                    have h2 := step_headN (raw_B1 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) ((0 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specL (decTail .L01 d' restN)))
                    have h3 := step_headD (raw_F1 (default : ListBlank (Fin 2)) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specL (decTail .L01 d' restN)))
                    rw [zero_cons_default_lb] at h3
                    have h4 := step_headN (raw_A0 (default : ListBlank (Fin 2)) ((0 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specL (decTail .L01 d' restN)))
                    have h5 := step_headN (raw_B0 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) ((1 : Fin 2) >>
                      encGuardedHalf specL (decTail .L01 d' restN)))
                    have h6 := step_headD (raw_C1 (default : ListBlank (Fin 2)) ((1 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specL (decTail .L01 d' restN)))
                    have h7' := raw_D0 (default : ListBlank (Fin 2)) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specL (decTail .L01 d' restN))
                    exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7' (mstep_0 _)))))))
                  refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 5 hvTail, rfl⟩,
                    8, step_pack ?_ ?_ ?_⟩
                  · exact jblu_flip_N_D (by omega) (hu_refl specR []) huN (by omega) (by omega)
                      (by simp) (fun _ => Or.inl (by omega))
                  · refine ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h7, dir_B0_defaultD _⟩⟩
                  · simp only [evalStackCfg, encR_nil, enc_pushL1]
                    have h8 := raw_B0 (default : ListBlank (Fin 2)) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specL (decTail .L01 d' restN))
                    exact mstep_add h7 (mstep_cons h8 (mstep_0 _))
              | cons rD restD =>
                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                  rcases halfUpdate_pushR1_pushR0 0 0 hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, _⟩
                  rcases huN_of 2 with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, hblN⟩
                  have hblD : guardedStackBitLen specR (pushR1 1 (pushR0 1 (rD :: restD))) =
                      2 + guardedStackBitLen specR (rD :: restD) := by
                    rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ (List.cons_ne_nil _ _)]; omega
                  have h4 : ((encGuardedHalf specL ((.L01, d' + 1) :: restN)) <{{(2 : Fin 6)}} (encGuardedHalf specR (rD :: restD))) [target_tm]⊢^{4}
                        ((((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decTail .L01 d' restN))) <{{(0 : Fin 6)}} (((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (rD :: restD)))) := by
                    rw [hEncTail]
                    exact mstep_cons (step_headN (raw_A0 (encGuardedHalf specR (rD :: restD))
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                          encGuardedHalf specL (decTail .L01 d' restN))))
                      (mstep_cons (step_headN (raw_B1 ((1 : Fin 2) >> encGuardedHalf specR (rD :: restD))
                          ((0 : Fin 2) >> (1 : Fin 2) >>
                            encGuardedHalf specL (decTail .L01 d' restN))))
                        (mstep_cons (step_headD (raw_F1 (encGuardedHalf specR (rD :: restD))
                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                              encGuardedHalf specL (decTail .L01 d' restN))))
                          (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> encGuardedHalf specR (rD :: restD))
                              ((0 : Fin 2) >> (1 : Fin 2) >>
                                encGuardedHalf specL (decTail .L01 d' restN))))
                            (mstep_0 _))))
                  refine ⟨(evalValid_iff _).mpr
                    ⟨validL_pushL1 2 hvTail, validR_pushR1 1 (validR_pushR0 1 hD)⟩,
                    5, step_pack ?_ ?_ ?_⟩
                  · exact jblu_flip_N_D (by omega) huD huN (by omega) (by omega)
                      (fun _ => by omega) (fun _ => Or.inr (by omega))
                  · refine ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h4, dir_B0_headN _ _⟩⟩
                  · simp only [evalStackCfg, enc_pushR1, enc_pushR0, enc_pushL1, list_pow_one]
                    exact mstep_add h4 (mstep_cons (step_headN (raw_B0
                      ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (rD :: restD))
                      ((1 : Fin 2) >> encGuardedHalf specL (decTail .L01 d' restN)))) (mstep_0 _))
      | L5 =>
          simp only [stepStack] at hst
          by_cases hpar : (d + 1) % 2 = 0
          · have hbeq : ((d + 1) % 2 == 0) = true := beq_iff_eq.mpr hpar
            simp only [hbeq, ite_true, Option.some.injEq] at hst; subst hst; dsimp only
            have hhalf_pos : 1 ≤ (d + 1) / 2 := by omega
            obtain ⟨m, hm⟩ : ∃ m, (d + 1) / 2 = m + 1 := ⟨(d + 1) / 2 - 1, by omega⟩
            have hd_eq : d + 1 = 2 * (m + 1) := by omega
            rcases halfUpdate_pushR10_00_rep m hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hpeelD⟩
            have huN : HalfUpdate specL ((.L5, d) :: restN) restN (6 * (d + 1)) 0 false :=
              Or.inl ⟨[(.L5, d)], [], restN, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5, Nat.add_zero], rfl, rfl⟩
            refine ⟨(evalValid_iff _).mpr
              ⟨validL_tail hN, validR_pushR10_00_rep _ hD⟩,
              30 * (m + 1), step_pack ?_ ?_ ?_⟩
            · rw [hm]
              refine jblu_same_N (by omega) huD huN (by omega) (by omega) ?_ ?_
              · cases D with
                | nil => exact Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                | cons _ _ => exact Or.inr (by rw [bitlen_pushR10_00_rep_ne_nil _ (List.cons_ne_nil _ _)]; omega)
              · intro hp; rw [bitlen_pushR10_00_rep_ne_nil _ (hpeelD hp)]; omega
            · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
            · rw [hm]
              simp only [evalStackCfg, encL_L5, hd_eq, enc_pushR10_00_rep]
              exact walk_A_N5_pair (m + 1) (encGuardedHalf specR D) (encGuardedHalf specL restN)
          · have hbeq : ((d + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hpar
            simp only [hbeq, Bool.false_eq_true, ite_false, Option.some.injEq] at hst; subst hst; dsimp only
            set m := (d + 1) / 2
            have hd_eq : d + 1 = 2 * m + 1 := by omega
            rcases halfUpdate_pushR10_00_rep_odd m hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hpeelD⟩
            have huN : HalfUpdate specL ((.L5, d) :: restN) restN (6 * (d + 1)) 0 false :=
              Or.inl ⟨[(.L5, d)], [], restN, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5, Nat.add_zero], rfl, rfl⟩
            refine ⟨(evalValid_iff _).mpr
              ⟨validL_tail hN, validR_pushR1 1 (validR_pushR0 5 (validR_pushR10_00_rep m hD))⟩,
              30 * m + 16, step_pack ?_ ?_ ?_⟩
            · refine jblu_same_N (by omega) huD huN (by omega) (by omega) ?_ ?_
              · cases D with
                | nil => exact Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                | cons rD restD =>
                    have hne : pushR10_00_rep m (rD :: restD) ≠ [] := by
                      cases m with
                      | zero => exact List.cons_ne_nil _ _
                      | succ m' => rw [pushR10_00_rep_closed]; exact List.cons_ne_nil _ _
                    rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ hne,
                      bitlen_pushR10_00_rep_ne_nil _ (List.cons_ne_nil _ _)]
                    exact Or.inr (by omega)
              · intro hp
                have hneD := hpeelD hp
                have hne : pushR10_00_rep m D ≠ [] := by
                  cases m with
                  | zero => exact hneD
                  | succ m' => rw [pushR10_00_rep_closed]; exact List.cons_ne_nil _ _
                rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ hne, bitlen_pushR10_00_rep_ne_nil _ hneD]
                omega
            · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
            · simp only [evalStackCfg, encL_L5, hd_eq, enc_pushR1, enc_pushR0, enc_pushR10_00_rep, list_pow_one]
              rw [list_pow_add ([0, 1, 1, 1, 1, 1] : List (Fin 2)) (2 * m) 1, append_assoc_lb, list_pow_one]
              have h1 := walk_A_N5_pair m (encGuardedHalf specR D)
                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                  encGuardedHalf specL restN)
              have h2 := step_A_N5_one
                ((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ m) +> encGuardedHalf specR D)
                (encGuardedHalf specL restN)
              exact mstep_add h1 h2

private theorem step_mB_sound (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (hD : validR D = true) (hN : validL N = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hst : stepStack ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)) = some s') :
    evalOneSidedValid guardSpec (s') = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) (modeIsRight (s').mode)
        (gsEffCushionLen specL (modePfxL ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).L)
        (gsEffCushionLen specR (modePfxR ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).R)
        (gsEffCushionLen specL (modePfxL (s').mode) (s').L)
        (gsEffCushionLen specR (modePfxR (s').mode) (s').R)
        ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).L (s').L ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).R (s').R n ∧
      (modeIsRight ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode = true → modeIsRight (s').mode = false →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR))) n Dir.left) ∧
      (modeIsRight ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode = false → modeIsRight (s').mode = true →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR))) n Dir.right) ∧
      ((evalStackCfg ((⟨.mB, N, D⟩ : GuardedStackState StackMode TokL TokR))) [target_tm]⊢^{n} evalStackCfg (s')) := by
  cases N with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      refine ⟨(evalValid_iff _).mpr ⟨rfl, hD⟩, 1, step_pack ?_ ?_ ?_⟩
      · exact jblu_flip_N_D (by omega) (hu_refl specR D) (halfUpdate_pushL1 1 [])
          (by omega) (by omega) (by simp) (by simp)
      · exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, mstep_0 _, dir_B0_defaultN _⟩⟩
      · simp only [evalStackCfg, encL_nil, encL_L1_zero]
        exact mstep_cons (raw_B0 (encGuardedHalf specR D) default) (mstep_0 _)
  | cons r restN =>
      rcases r with ⟨t, d⟩
      cases t with
      | L01 =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hvTail : validL (decTail .L01 d restN) = true := by
            cases d with
            | zero => exact validL_tail hN
            | succ d' => exact validL_dec hN
          have huN : ∃ rdN wrN peelN, rdN ≤ 2 ∧ wrN ≤ 2 ∧
              HalfUpdate specL ((.L01, d) :: restN)
                (pushL1 2 (decTail .L01 d restN)) rdN wrN peelN ∧
              guardedStackBitLen specL ((.L01, d) :: restN) =
                guardedStackBitLen specL (pushL1 2 (decTail .L01 d restN)) := by
            cases d with
            | zero =>
                have h1 := hu_prepend_u specL [(.L01, 0)] (halfUpdate_pushL1 2 restN)
                refine ⟨2, 2, false, by omega, by omega, ?_, ?_⟩
                · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01, Nat.add_zero] using h1
                · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]
            | succ d' =>
                refine ⟨2, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
                · exact Or.inr ⟨[], [(.L1, 1)], .L01, d' + 1, d', restN, rfl, rfl, by decide,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                      List.length_cons, List.length_nil]; omega, rfl⟩
                · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L01]; omega
          rcases huN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN', hblN⟩
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 2 hvTail, hD⟩,
            1, step_pack ?_ ?_ ?_⟩
          · exact jblu_flip_N_D (by omega) (hu_refl specR D) huN' (by omega) (by omega)
              (by simp) (fun _ => Or.inr (by omega))
          · exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, mstep_0 _, by simp only [evalStackCfg, encL_L01, lb_pow_01_succ]; exact dir_B0_headN _ _⟩⟩
          · simp only [evalStackCfg, enc_pushL1]
            cases d with
            | zero =>
                rw [encL_L01_zero]
                exact mstep_cons (step_headN (raw_B0 (encGuardedHalf specR D) ((1 : Fin 2) >> encGuardedHalf specL restN))) (mstep_0 _)
            | succ d' =>
                rw [encL_L01_succ]
                exact mstep_cons (step_headN (raw_B0 (encGuardedHalf specR D) ((1 : Fin 2) >> encGuardedHalf specL ((.L01, d') :: restN)))) (mstep_0 _)
      | L5 =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hvTail : validL (decTail .L5 d restN) = true := by
            cases d with
            | zero => exact validL_tail hN
            | succ d' => exact validL_dec hN
          have huN : ∃ rdN wrN peelN, rdN ≤ 6 ∧ wrN ≤ 6 ∧
              HalfUpdate specL ((.L5, d) :: restN)
                (pushL1 6 (decTail .L5 d restN)) rdN wrN peelN ∧
              guardedStackBitLen specL ((.L5, d) :: restN) =
                guardedStackBitLen specL (pushL1 6 (decTail .L5 d restN)) := by
            cases d with
            | zero =>
                have h1 := hu_prepend_u specL [(.L5, 0)] (halfUpdate_pushL1 6 restN)
                refine ⟨6, 6, false, by omega, by omega, ?_, ?_⟩
                · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5, Nat.add_zero] using h1
                · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5]
            | succ d' =>
                refine ⟨6, 6, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
                · exact Or.inr ⟨[], [(.L1, 5)], .L5, d' + 1, d', restN, rfl, rfl, by decide,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                      List.length_cons, List.length_nil]; omega, rfl⟩
                · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L5]; omega
          rcases huN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN', hblN⟩
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 6 hvTail, hD⟩,
            1, step_pack ?_ ?_ ?_⟩
          · exact jblu_flip_N_D (by omega) (hu_refl specR D) huN' (by omega) (by omega)
              (by simp) (fun _ => Or.inr (by omega))
          · exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, mstep_0 _, by simp only [evalStackCfg, encL_L5, lb_pow_N5_succ]; exact dir_B0_headN _ _⟩⟩
          · simp only [evalStackCfg, enc_pushL1]
            cases d with
            | zero =>
                rw [encL_L5_zero]
                exact mstep_cons (step_headN (raw_B0 (encGuardedHalf specR D)
                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restN))) (mstep_0 _)
            | succ d' =>
                rw [encL_L5_succ]
                exact mstep_cons (step_headN (raw_B0 (encGuardedHalf specR D)
                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L5, d') :: restN)))) (mstep_0 _)
      | L1 =>
          cases D with
          | nil => simp only [stepStack] at hst; cases hst
          | cons rD restD =>
              rcases rD with ⟨tD, kD⟩
              cases tD with
              | R0 => simp only [stepStack] at hst; cases hst
              | RW => simp only [stepStack] at hst; cases hst
              | R1 =>
                  have huN : HalfUpdate specL ((.L1, d) :: restN) restN (d + 1) 0 false :=
                    Or.inl ⟨[(.L1, d)], [], restN, rfl, rfl,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl, rfl⟩
                  cases kD with
                  | zero =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      rcases halfUpdate_pushR1_pushR0 0 d (validR_tail hD) with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hpeelD⟩
                      have huD := hu_prepend_u specR [(.R1, 0)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_tail hN, validR_pushR1 1 (validR_pushR0 (d + 1) (validR_tail hD))⟩,
                        3 * (d + 1), step_pack ?_ ?_ ?_⟩
                      · refine jblu_same_N (by omega) huD huN (by omega) (by omega) ?_ ?_
                        · cases restD with
                          | nil => exact Or.inr (by simp only [pushR0, pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]; omega)
                          | cons _ _ =>
                              rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ (List.cons_ne_nil _ _)]
                              exact Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]; omega)
                        · intro hp
                          have hne := hpeelD hp
                          rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ hne]
                          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]; omega
                      · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encR_R1_zero, encL_L1, enc_pushR1, enc_pushR0, list_pow_one]
                        exact walk_B_1 (d + 1) (encGuardedHalf specR restD) (encGuardedHalf specL restN)
                  | succ k' =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      rcases halfUpdate_mB_R1_succ d k' hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hltD⟩
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_tail hN, validR_pushR1 1 (validR_pushR0 (d + 1) (validR_dec hD))⟩,
                        3 * (d + 1), step_pack ?_ ?_ ?_⟩
                      · exact jblu_same_N (by omega) huD huN (by omega) (by omega)
                          (Or.inr (by omega)) (fun _ => hltD)
                      · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encR_R1_succ, encL_L1, enc_pushR1, enc_pushR0, list_pow_one]
                        exact walk_B_1 (d + 1) (encGuardedHalf specR ((.R1, k') :: restD)) (encGuardedHalf specL restN)

-- Helper: `HalfUpdate` for `(.RW, d) :: rest` -> `pushR1 1 (pushR0 1 (pushR1 4 (decTail .RW d rest)))`
private theorem halfUpdate_pop_RW_to_101111 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr peel, rd ≤ 6 ∧ wr ≤ 6 ∧
      HalfUpdate specR ((.RW, d) :: rest) (pushR1 1 (pushR0 1 (pushR1 4 (decTail .RW d rest)))) rd wr peel ∧
      guardedStackBitLen specR ((.RW, d) :: rest) =
        guardedStackBitLen specR (pushR1 1 (pushR0 1 (pushR1 4 (decTail .RW d rest)))) := by
  cases d with
  | zero =>
      change ∃ rd wr peel, rd ≤ 6 ∧ wr ≤ 6 ∧
        HalfUpdate specR ((.RW, 0) :: rest) (pushR1 1 (pushR0 1 (pushR1 4 rest))) rd wr peel ∧
        guardedStackBitLen specR ((.RW, 0) :: rest) =
          guardedStackBitLen specR (pushR1 1 (pushR0 1 (pushR1 4 rest)))
      rw [pushR1_pushR0_pushR1_eq]
      have h1 := hu_prepend_u specR [(.RW, 0)] (hu_prepend_v specR [(.R1, 0), (.R0, 0)] (halfUpdate_pushR1 4 rest))
      refine ⟨6, 6, false, by omega, by omega, ?_, ?_⟩
      · simpa only [List.singleton_append, List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
          frameLenR_RW, frameLenR_R1, frameLenR_R0, Nat.add_zero] using h1
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW, frameLenR_R1, frameLenR_R0, bitlen_pushR1]; omega
  | succ d' =>
      refine ⟨6, 6, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
      · exact Or.inr ⟨[], [(.R1, 0), (.R0, 0), (.R1, 3)], .RW, d' + 1, d', rest, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
            List.length_cons, List.length_nil]; omega, rfl⟩
      · change guardedStackBitLen specR ((.RW, d' + 1) :: rest) =
          guardedStackBitLen specR ((.R1, 0) :: (.R0, 0) :: (.R1, 3) :: (.RW, d') :: rest)
        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW, frameLenR_R1, frameLenR_R0]; omega

-- Helper: `HalfUpdate` for `(.RW, d) :: rest` -> `pushR1 5 (decTail .RW d rest)`
private theorem halfUpdate_pop_RW_to_11111 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr peel, rd ≤ 6 ∧ wr ≤ 5 ∧
      HalfUpdate specR ((.RW, d) :: rest) (pushR1 5 (decTail .RW d rest)) rd wr peel ∧
      guardedStackBitLen specR ((.RW, d) :: rest) =
        1 + guardedStackBitLen specR (pushR1 5 (decTail .RW d rest)) := by
  cases d with
  | zero =>
      have h1 := hu_prepend_u specR [(.RW, 0)] (halfUpdate_pushR1 5 rest)
      refine ⟨6, 5, false, by omega, by omega, ?_, ?_⟩
      · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW, Nat.add_zero] using h1
      · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW]; omega
  | succ d' =>
      refine ⟨6, 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
      · exact Or.inr ⟨[], [(.R1, 4)], .RW, d' + 1, d', rest, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
            List.length_cons, List.length_nil]; omega, rfl⟩
      · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW]; omega

-- Helper: `HalfUpdate` for `(.R0, d) :: rest` -> `pushR1 1 (decTail .R0 d rest)`
private theorem halfUpdate_pop_R0_to_1 (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr peel, rd ≤ 1 ∧ wr ≤ 1 ∧
      HalfUpdate specR ((.R0, d) :: rest) (pushR1 1 (decTail .R0 d rest)) rd wr peel ∧
      guardedStackBitLen specR ((.R0, d) :: rest) =
        guardedStackBitLen specR (pushR1 1 (decTail .R0 d rest)) := by
  cases d with
  | zero =>
      have h1 := hu_prepend_u specR [(.R0, 0)] (halfUpdate_pushR1 1 rest)
      refine ⟨1, 1, false, by omega, by omega, ?_, ?_⟩
      · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero] using h1
      · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]
  | succ d' =>
      refine ⟨1, 1, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
      · exact Or.inr ⟨[], [(.R1, 0)], .R0, d' + 1, d', rest, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
            List.length_cons, List.length_nil]; omega, rfl⟩
      · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]; omega

private theorem step_mC_sound (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (hD : validR D = true) (hN : validL N = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hst : stepStack ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)) = some s') :
    evalOneSidedValid guardSpec (s') = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) (modeIsRight (s').mode)
        (gsEffCushionLen specL (modePfxL ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).L)
        (gsEffCushionLen specR (modePfxR ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).R)
        (gsEffCushionLen specL (modePfxL (s').mode) (s').L)
        (gsEffCushionLen specR (modePfxR (s').mode) (s').R)
        ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).L (s').L ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).R (s').R n ∧
      (modeIsRight ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode = true → modeIsRight (s').mode = false →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR))) n Dir.left) ∧
      (modeIsRight ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode = false → modeIsRight (s').mode = true →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR))) n Dir.right) ∧
      ((evalStackCfg ((⟨.mC, N, D⟩ : GuardedStackState StackMode TokL TokR))) [target_tm]⊢^{n} evalStackCfg (s')) := by
  cases D with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      refine ⟨(evalValid_iff _).mpr ⟨hN, rfl⟩, 1, step_pack ?_ ?_ ?_⟩
      · exact jblu_flip_D_N (by omega) (halfUpdate_pushR1 1 []) (hu_refl specL N)
          (by omega) (by omega) (by simp) (by simp)
      · exact ⟨fun _ _ => ⟨_, mstep_0 _, dir_C0_defaultD _⟩, fun h _ => absurd h (by decide)⟩
      · simp only [evalStackCfg, encR_nil, encR_R1_zero]
        exact mstep_cons (raw_C0 default (encGuardedHalf specL N)) (mstep_0 _)
  | cons r restD =>
      rcases r with ⟨t, d⟩
      cases t with
      | R0 =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hvTail : validR (decTail .R0 d restD) = true := by
            cases d with
            | zero => exact validR_tail hD
            | succ d' => exact validR_dec hD
          rcases halfUpdate_pop_R0_to_1 d restD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hblD⟩
          refine ⟨(evalValid_iff _).mpr ⟨hN, validR_pushR1 1 hvTail⟩, 1, step_pack ?_ ?_ ?_⟩
          · exact jblu_flip_D_N (by omega) huD (hu_refl specL N) (by omega) (by omega)
              (by simp) (fun _ => Or.inr (by omega))
          · exact ⟨fun _ _ => ⟨_, mstep_0 _, by simp only [evalStackCfg, encR_R0, lb_pow_0_succ]; exact dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
          · simp only [evalStackCfg, enc_pushR1, list_pow_one]
            cases d with
            | zero =>
                rw [encR_R0_zero]
                exact mstep_cons (step_headD (raw_C0 (encGuardedHalf specR restD) (encGuardedHalf specL N))) (mstep_0 _)
            | succ d' =>
                rw [encR_R0_succ]
                exact mstep_cons (step_headD (raw_C0 (encGuardedHalf specR ((.R0, d') :: restD)) (encGuardedHalf specL N))) (mstep_0 _)
      | RW =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hvTail : validR (decTail .RW d restD) = true := by
            cases d with
            | zero => exact validR_tail hD
            | succ d' => exact validR_dec hD
          rcases halfUpdate_pop_RW_to_101111 d restD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hblD⟩
          refine ⟨(evalValid_iff _).mpr
            ⟨hN, validR_pushR1 1 (validR_pushR0 1 (validR_pushR1 4 hvTail))⟩,
            1, step_pack ?_ ?_ ?_⟩
          · exact jblu_flip_D_N (by omega) huD (hu_refl specL N) (by omega) (by omega)
              (by simp) (fun _ => Or.inr (by omega))
          · exact ⟨fun _ _ => ⟨_, mstep_0 _, by simp only [evalStackCfg, encR_RW, lb_pow_W_succ]; exact dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
          · simp only [evalStackCfg, enc_pushR1, enc_pushR0, list_pow_one]
            cases d with
            | zero =>
                rw [encR_RW_zero]
                exact mstep_cons (step_headD (raw_C0
                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR restD)
                  (encGuardedHalf specL N))) (mstep_0 _)
            | succ d' =>
                rw [encR_RW_succ]
                exact mstep_cons (step_headD (raw_C0
                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: restD))
                  (encGuardedHalf specL N))) (mstep_0 _)
      | R1 =>
          match d with
          | 0 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have huD : HalfUpdate specR ((.R1, 0) :: restD) restD 1 0 false :=
                Or.inl ⟨[(.R1, 0)], [], restD, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl, rfl⟩
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 1 hN, validR_tail hD⟩,
                1, step_pack ?_ ?_ ?_⟩
              · exact jblu_same_D (by omega) huD (halfUpdate_pushL1 1 N) (by omega) (by omega)
                  (Or.inr (by rw [bitlen_pushL1]; omega)) (by simp)
              · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
              · simp only [evalStackCfg, encR_R1_zero, enc_pushL1, list_pow_one]
                exact mstep_cons (step_headD (raw_C1 (encGuardedHalf specR restD) (encGuardedHalf specL N))) (mstep_0 _)
          | 1 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have huD : HalfUpdate specR ((.R1, 1) :: restD) ((.R1, 0) :: restD) 1 0 false :=
                Or.inr ⟨[], [], .R1, 1, 0, restD, rfl, rfl, by decide,
                  by decide, by decide, by decide⟩
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 1 hN, validR_dec hD⟩,
                1, step_pack ?_ ?_ ?_⟩
              · exact jblu_same_D (by omega) huD (halfUpdate_pushL1 1 N) (by omega) (by omega)
                  (Or.inr (by rw [bitlen_pushL1]; omega)) (by simp)
              · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
              · simp only [evalStackCfg, encR_R1_succ, enc_pushL1, list_pow_one]
                exact mstep_cons (step_headD (raw_C1 (encGuardedHalf specR ((.R1, 0) :: restD)) (encGuardedHalf specL N))) (mstep_0 _)
          | d' + 2 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hno : ∀ k r', restD ≠ (.R1, k) :: r' := by
                intro k r' heq; subst heq; exact validR_ne_head hD rfl
              set q := (d' + 3) / 3
              set rem := (d' + 3) % 3
              have hq_pos : 1 ≤ q := by omega
              rcases halfUpdate_pushL011Rep q hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
              refine ⟨(evalValid_iff _).mpr
                ⟨validL_pushL011Rep q hN, validR_consR1Rem rem (validR_tail hD) hno⟩,
                3 * q, step_pack ?_ ?_ ?_⟩
              · exact jblu_same_D (by omega) (halfUpdate_pop_R1_rem d' restD) huN
                  (by omega) (by omega) (Or.inr (by rw [bitlen_pushL011Rep]; omega))
                  (fun _ => by rw [bitlen_pushL011Rep]; omega)
              · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
              · simp only [evalStackCfg, encR_R1, enc_consR1Rem, enc_pushL011Rep]
                rw [show d' + 2 + 1 = 3 * q + rem by omega,
                  list_pow_add ([1] : List (Fin 2)) (3 * q) rem, append_assoc_lb]
                exact walk_C_111 q ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR restD) (encGuardedHalf specL N)

private theorem step_mD_sound (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (hD : validR D = true) (hN : validL N = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hst : stepStack ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)) = some s') :
    evalOneSidedValid guardSpec (s') = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) (modeIsRight (s').mode)
        (gsEffCushionLen specL (modePfxL ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).L)
        (gsEffCushionLen specR (modePfxR ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).R)
        (gsEffCushionLen specL (modePfxL (s').mode) (s').L)
        (gsEffCushionLen specR (modePfxR (s').mode) (s').R)
        ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).L (s').L ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).R (s').R n ∧
      (modeIsRight ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode = true → modeIsRight (s').mode = false →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR))) n Dir.left) ∧
      (modeIsRight ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR)).mode = false → modeIsRight (s').mode = true →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR))) n Dir.right) ∧
      ((evalStackCfg ((⟨.mD, N, D⟩ : GuardedStackState StackMode TokL TokR))) [target_tm]⊢^{n} evalStackCfg (s')) := by
  cases D with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 2 hN, rfl⟩, 3, step_pack ?_ ?_ ?_⟩
      · exact jblu_flip_D_N (by omega) (halfUpdate_pushR1 1 []) (halfUpdate_pushL1 2 N)
          (by omega) (by omega) (by simp) (by simp)
      · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (default)) [target_tm]⊢^{2}
            ((((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (default)) :=
          mstep_cons (raw_D0 default (encGuardedHalf specL N))
            (mstep_cons (raw_B0 default ((1 : Fin 2) >> encGuardedHalf specL N)) (mstep_0 _))
        exact ⟨fun _ _ => ⟨_, h2, dir_C0_defaultD _⟩, fun h _ => absurd h (by decide)⟩
      · simp only [evalStackCfg, encR_nil, encR_R1_zero, enc_pushL1]
        exact mstep_cons (raw_D0 default (encGuardedHalf specL N))
          (mstep_cons (raw_B0 default ((1 : Fin 2) >> encGuardedHalf specL N))
            (mstep_cons (raw_C0 default ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) (mstep_0 _)))
  | cons r restD =>
      rcases r with ⟨t, d⟩
      cases t with
      | RW =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have huD : HalfUpdate specR ((.RW, d) :: restD) restD (6 * (d + 1)) 0 false :=
            Or.inl ⟨[(.RW, d)], [], restD, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_RW, Nat.add_zero], rfl, rfl⟩
          rcases halfUpdate_pushL101111_rep d hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN⟩
          refine ⟨(evalValid_iff _).mpr
            ⟨validL_pushL101111_rep (d + 1) hN, validR_tail hD⟩,
            6 * (d + 1), step_pack ?_ ?_ ?_⟩
          · exact jblu_same_D (by omega) huD huN (by omega) (by omega)
              (Or.inr (by rw [bitlen_pushL101111_rep]; omega))
              (fun _ => by rw [bitlen_pushL101111_rep]; omega)
          · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
          · simp only [evalStackCfg, encR_RW, enc_pushL101111_rep]
            exact walk_D_W (d + 1) (encGuardedHalf specR restD) (encGuardedHalf specL N)
      | R1 =>
          match d with
          | d' + 2 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hno : ∀ k r', restD ≠ (.R1, k) :: r' := by
                intro k r' heq; subst heq; exact validR_ne_head hD rfl
              set q := (d' + 3) / 3
              set rem := (d' + 3) % 3
              have hq_pos : 1 ≤ q := by omega
              rcases halfUpdate_pushL101Rep q hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
              refine ⟨(evalValid_iff _).mpr
                ⟨validL_pushL101Rep q hN, validR_consR1Rem rem (validR_tail hD) hno⟩,
                3 * q, step_pack ?_ ?_ ?_⟩
              · exact jblu_same_D (by omega) (halfUpdate_pop_R1_rem d' restD) huN
                  (by omega) (by omega) (Or.inr (by rw [bitlen_pushL101Rep]; omega))
                  (fun _ => by rw [bitlen_pushL101Rep]; omega)
              · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
              · simp only [evalStackCfg, encR_R1, enc_consR1Rem, enc_pushL101Rep]
                rw [show d' + 2 + 1 = 3 * q + rem by omega,
                  list_pow_add ([1] : List (Fin 2)) (3 * q) rem, append_assoc_lb]
                exact walk_D_111 q ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR restD) (encGuardedHalf specL N)
          | 0 =>
              cases restD with
              | nil =>
                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                  refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 2 hN, rfl⟩, 3, step_pack ?_ ?_ ?_⟩
                  · exact jblu_flip_D_N (by omega) (hu_refl specR [(.R1, 0)]) (halfUpdate_pushL1 2 N)
                      (by omega) (by omega) (by simp) (by simp)
                  · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (((1 : Fin 2) >> (default : ListBlank (Fin 2))))) [target_tm]⊢^{2}
                        ((((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (default)) :=
                      mstep_cons (step_headD (raw_D1 default (encGuardedHalf specL N)))
                        (mstep_cons (raw_E0 default ((1 : Fin 2) >> encGuardedHalf specL N)) (mstep_0 _))
                    exact ⟨fun _ _ => ⟨_, h2, dir_C0_defaultD _⟩, fun h _ => absurd h (by decide)⟩
                  · simp only [evalStackCfg, encR_R1_zero, encR_nil, enc_pushL1]
                    exact mstep_cons (step_headD (raw_D1 default (encGuardedHalf specL N)))
                      (mstep_cons (raw_E0 default ((1 : Fin 2) >> encGuardedHalf specL N))
                        (mstep_cons (raw_C0 default ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) (mstep_0 _)))
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R1 => exfalso; exact validR_ne_head hD rfl
                  | RW =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validR (decTail .RW d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validR_tail (validR_tail hD)
                        | succ d' => exact validR_dec (validR_tail hD)
                      rcases halfUpdate_pop_RW_to_11111 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specR [(.R1, 0)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 2 hN, validR_pushR1 5 hvTail₂⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD (halfUpdate_pushL1 2 N) (by omega) (by omega)
                          (by simp) (fun _ => Or.inr (by rw [bitlen_pushL1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R1, 0) :: (.RW, d₂) :: rest₂))) [target_tm]⊢^{2}
                            ((((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decTail .RW d₂ rest₂)))) := by
                          rw [encR_R1_zero]
                          cases d₂ with
                          | zero =>
                              rw [encR_RW_zero]
                              exact mstep_cons (step_headD (raw_D1
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                (encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_E0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                  ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                          | succ d' =>
                              rw [encR_RW_succ]
                              exact mstep_cons (step_headD (raw_D1
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                (encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_E0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                  ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                        exact ⟨fun _ _ => ⟨_, h2, dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encR_R1_zero, enc_pushR1, enc_pushL1]
                        cases d₂ with
                        | zero =>
                            rw [encR_RW_zero]
                            exact mstep_cons (step_headD (raw_D1
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                              (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_E0
                                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encR_RW_succ]
                            exact mstep_cons (step_headD (raw_D1
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                              (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_E0
                                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                  | R0 =>
                      cases d₂ with
                      | zero =>
                          cases rest₂ with
                          | nil => have ht := validR_tail hD; simp only [validR] at ht; cases ht
                          | cons r₃ rest₃ =>
                              rcases r₃ with ⟨t₃, d₃⟩
                              cases t₃ with
                              | R0 => exfalso; exact validR_ne_head (validR_tail hD) rfl
                              | R1 =>
                                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                                  have hno : ∀ k r', rest₃ ≠ (.R1, k) :: r' := by
                                    intro k r' heq; subst heq; exact validR_ne_head (validR_tail (validR_tail hD)) rfl
                                  set q := d₃ / 3
                                  set rem := d₃ % 3
                                  rcases halfUpdate_pushL101Rep_pushL1 q hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN⟩
                                  have huD := halfUpdate_pop_prefix_R1_rem [(.R1, 0), (.R0, 0)] d₃ rest₃
                                  simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                    frameLenR_R1, frameLenR_R0, Nat.add_zero] at huD
                                  refine ⟨(evalValid_iff _).mpr
                                    ⟨validL_pushL101Rep q (validL_pushL1 3 hN), validR_consR1Rem rem (validR_tail (validR_tail (validR_tail hD))) hno⟩,
                                    3 + 3 * q, step_pack ?_ ?_ ?_⟩
                                  · exact jblu_same_D (by omega) huD huN (by omega) (by omega)
                                      (Or.inr (by rw [bitlen_pushL101Rep, bitlen_pushL1]; omega))
                                      (fun _ => by rw [bitlen_pushL101Rep, bitlen_pushL1]; omega)
                                  · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
                                  · simp only [evalStackCfg, encR_R0_zero, encR_R1,
                                      enc_consR1Rem, enc_pushL101Rep, enc_pushL1]
                                    rw [show d₃ + 1 = 1 + (3 * q + rem) by omega,
                                      list_pow_add ([1] : List (Fin 2)) 1 (3 * q + rem), append_assoc_lb, list_pow_one,
                                      list_pow_add ([1] : List (Fin 2)) (3 * q) rem, append_assoc_lb]
                                    have h3 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₃))))) [target_tm]⊢^{3}
                                        ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(3 : Fin 6)}}> (((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₃)))) :=
                                      mstep_cons (step_headD (raw_D1
                                        ((0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₃)))
                                        (encGuardedHalf specL N)))
                                        (mstep_cons (step_headD (raw_E0
                                          ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₃)))
                                          ((1 : Fin 2) >> encGuardedHalf specL N)))
                                          (mstep_cons (step_headD (raw_C1
                                            (((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₃)))
                                            ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                                    exact mstep_add h3 (walk_D_111 q ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₃)
                                      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))
                              | RW =>
                                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                                  have hvTail₃ : validR (decTail .RW d₃ rest₃) = true := by
                                    cases d₃ with
                                    | zero => exact validR_tail (validR_tail (validR_tail hD))
                                    | succ d' => exact validR_dec (validR_tail (validR_tail hD))
                                  rcases halfUpdate_pop_RW_to_101111 d₃ rest₃ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                                  have huD := hu_prepend_u specR [(.R1, 0), (.R0, 0)] huD'
                                  simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                    frameLenR_R1, frameLenR_R0, Nat.add_zero] at huD
                                  refine ⟨(evalValid_iff _).mpr
                                    ⟨validL_pushL1 2 hN, validR_pushR1 1 (validR_pushR0 1 (validR_pushR1 4 hvTail₃))⟩,
                                    3, step_pack ?_ ?_ ?_⟩
                                  · exact jblu_flip_D_N (by omega) huD (halfUpdate_pushL1 2 N) (by omega) (by omega)
                                      (by simp) (fun _ => Or.inr (by rw [bitlen_pushL1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R0] at hblD ⊢; omega))
                                  · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R1, 0) :: (.R0, 0) :: (.RW, d₃) :: rest₃))) [target_tm]⊢^{2}
                                        ((((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (encGuardedHalf specR ((.RW, d₃) :: rest₃))) := by
                                      rw [encR_R1_zero, encR_R0_zero]
                                      exact mstep_cons (step_headD (raw_D1 ((0 : Fin 2) >> encGuardedHalf specR ((.RW, d₃) :: rest₃)) (encGuardedHalf specL N)))
                                        (mstep_cons (step_headD (raw_E0 (encGuardedHalf specR ((.RW, d₃) :: rest₃)) ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                                    exact ⟨fun _ _ => ⟨_, h2, by rw [encR_RW, lb_pow_W_succ]; exact dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
                                  · simp only [evalStackCfg, encR_R1_zero, encR_R0_zero, enc_pushR1, enc_pushR0, enc_pushL1, list_pow_one]
                                    cases d₃ with
                                    | zero =>
                                        rw [encR_RW_zero]
                                        exact mstep_cons (step_headD (raw_D1
                                          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₃)
                                          (encGuardedHalf specL N)))
                                          (mstep_cons (step_headD (raw_E0
                                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₃)
                                            ((1 : Fin 2) >> encGuardedHalf specL N)))
                                            (mstep_cons (step_headD (raw_C0
                                              ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₃)
                                              ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                                    | succ d' =>
                                        rw [encR_RW_succ]
                                        exact mstep_cons (step_headD (raw_D1
                                          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₃))
                                          (encGuardedHalf specL N)))
                                          (mstep_cons (step_headD (raw_E0
                                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₃))
                                            ((1 : Fin 2) >> encGuardedHalf specL N)))
                                            (mstep_cons (step_headD (raw_C0
                                              ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₃))
                                              ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                      | succ e =>
                          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                          have hvTail₂ : validR (decTail .R0 e rest₂) = true := by
                            cases e with
                            | zero => exact validR_tail (validR_tail hD)
                            | succ e' => exact validR_dec (validR_dec (validR_tail hD))
                          have huD : ∃ rdD wrD peelD, rdD ≤ 3 ∧ wrD ≤ 1 ∧
                              HalfUpdate specR ((.R1, 0) :: (.R0, e + 1) :: rest₂)
                                (pushR1 1 (decTail .R0 e rest₂)) rdD wrD peelD ∧
                              guardedStackBitLen specR ((.R1, 0) :: (.R0, e + 1) :: rest₂) =
                                2 + guardedStackBitLen specR (pushR1 1 (decTail .R0 e rest₂)) := by
                            cases e with
                            | zero =>
                                have h1 := hu_prepend_u specR [(.R1, 0), (.R0, 1)] (halfUpdate_pushR1 1 rest₂)
                                refine ⟨3, 1, false, by omega, by omega, ?_, ?_⟩
                                · simpa only [decTail, List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                    frameLenR_R1, frameLenR_R0, Nat.add_zero] using h1
                                · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R0]; omega
                            | succ e' =>
                                refine ⟨3, 1, decide (e' < e' + 2 ∧ 2 ≤ e' + 2), by omega, by omega, ?_, ?_⟩
                                · exact Or.inr ⟨[(.R1, 0)], [(.R1, 0)], .R0, e' + 2, e', rest₂, rfl, rfl, by decide,
                                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                                      List.length_cons, List.length_nil]; omega,
                                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                                      List.length_cons, List.length_nil]; omega, rfl⟩
                                · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R0]; omega
                          rcases huD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 2 hN, validR_pushR1 1 hvTail₂⟩,
                            3, step_pack ?_ ?_ ?_⟩
                          · exact jblu_flip_D_N (by omega) huD' (halfUpdate_pushL1 2 N) (by omega) (by omega)
                              (by simp) (fun _ => Or.inr (by rw [bitlen_pushL1]; omega))
                          · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R1, 0) :: (.R0, e + 1) :: rest₂))) [target_tm]⊢^{2}
                                ((((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (encGuardedHalf specR ((.R0, e) :: rest₂))) := by
                              rw [encR_R1_zero, encR_R0_succ]
                              exact mstep_cons (step_headD (raw_D1 ((0 : Fin 2) >> encGuardedHalf specR ((.R0, e) :: rest₂)) (encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_E0 (encGuardedHalf specR ((.R0, e) :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                            exact ⟨fun _ _ => ⟨_, h2, by rw [encR_R0, lb_pow_0_succ]; exact dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
                          · simp only [evalStackCfg, encR_R1_zero, encR_R0_succ, enc_pushR1, enc_pushL1, list_pow_one]
                            cases e with
                            | zero =>
                                rw [encR_R0_zero]
                                exact mstep_cons (step_headD (raw_D1 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest₂) (encGuardedHalf specL N)))
                                  (mstep_cons (step_headD (raw_E0 ((0 : Fin 2) >> encGuardedHalf specR rest₂) ((1 : Fin 2) >> encGuardedHalf specL N)))
                                    (mstep_cons (step_headD (raw_C0 (encGuardedHalf specR rest₂) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                            | succ e' =>
                                rw [encR_R0_succ]
                                exact mstep_cons (step_headD (raw_D1 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R0, e') :: rest₂)) (encGuardedHalf specL N)))
                                  (mstep_cons (step_headD (raw_E0 ((0 : Fin 2) >> encGuardedHalf specR ((.R0, e') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N)))
                                    (mstep_cons (step_headD (raw_C0 (encGuardedHalf specR ((.R0, e') :: rest₂)) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
          | 1 =>
              cases restD with
              | nil =>
                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                  rcases halfUpdate_pushL01 1 hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
                  have huD : HalfUpdate specR [(.R1, 1)] [(.R1, 0)] 1 0 false :=
                    Or.inr ⟨[], [], .R1, 1, 0, [], rfl, rfl, by decide,
                      by decide, by decide, by decide⟩
                  refine ⟨(evalValid_iff _).mpr ⟨validL_pushL01 1 hN, rfl⟩, 3, step_pack ?_ ?_ ?_⟩
                  · exact jblu_flip_D_N (by omega) huD huN (by omega) (by omega)
                      (fun _ => by rw [bitlen_pushL01]; omega) (by simp)
                  · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))))) [target_tm]⊢^{2}
                        ((((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (default)) :=
                      mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) (encGuardedHalf specL N)))
                        (mstep_cons (step_headD (raw_E1 default ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                    exact ⟨fun _ _ => ⟨_, h2, dir_C0_defaultD _⟩, fun h _ => absurd h (by decide)⟩
                  · simp only [evalStackCfg, encR_R1_succ, encR_R1_zero, encR_nil, enc_pushL01, list_pow_one]
                    exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) (encGuardedHalf specL N)))
                      (mstep_cons (step_headD (raw_E1 default ((1 : Fin 2) >> encGuardedHalf specL N)))
                        (mstep_cons (raw_C0 default ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) (mstep_0 _)))
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R1 => exfalso; exact validR_ne_head hD rfl
                  | R0 =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validR (decTail .R0 d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validR_tail (validR_tail hD)
                        | succ d' => exact validR_dec (validR_tail hD)
                      rcases halfUpdate_pop_R0_to_1 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specR [(.R1, 1)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] at huD
                      rcases halfUpdate_pushL01 1 hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL01 1 hN, validR_pushR1 1 hvTail₂⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD huN (by omega) (by omega)
                          (fun _ => by rw [bitlen_pushL01]; omega)
                          (fun _ => Or.inr (by rw [bitlen_pushL01]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R1, 1) :: (.R0, d₂) :: rest₂))) [target_tm]⊢^{2}
                            ((((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (encGuardedHalf specR ((.R0, d₂) :: rest₂))) := by
                          rw [encR_R1_succ, encR_R1_zero]
                          exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> encGuardedHalf specR ((.R0, d₂) :: rest₂)) (encGuardedHalf specL N)))
                            (mstep_cons (step_headD (raw_E1 (encGuardedHalf specR ((.R0, d₂) :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                        exact ⟨fun _ _ => ⟨_, h2, by rw [encR_R0, lb_pow_0_succ]; exact dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encR_R1_succ, encR_R1_zero, enc_pushR1, enc_pushL01, list_pow_one]
                        cases d₂ with
                        | zero =>
                            rw [encR_R0_zero]
                            exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest₂) (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_E1 ((0 : Fin 2) >> encGuardedHalf specR rest₂) ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0 (encGuardedHalf specR rest₂) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encR_R0_succ]
                            exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R0, d') :: rest₂)) (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_E1 ((0 : Fin 2) >> encGuardedHalf specR ((.R0, d') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0 (encGuardedHalf specR ((.R0, d') :: rest₂)) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                  | RW =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validR (decTail .RW d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validR_tail (validR_tail hD)
                        | succ d' => exact validR_dec (validR_tail hD)
                      rcases halfUpdate_pop_RW_to_101111 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specR [(.R1, 1)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] at huD
                      rcases halfUpdate_pushL01 1 hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_pushL01 1 hN, validR_pushR1 1 (validR_pushR0 1 (validR_pushR1 4 hvTail₂))⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD huN (by omega) (by omega)
                          (fun _ => by rw [bitlen_pushL01]; omega)
                          (fun _ => Or.inr (by rw [bitlen_pushL01]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R1, 1) :: (.RW, d₂) :: rest₂))) [target_tm]⊢^{2}
                            ((((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (encGuardedHalf specR ((.RW, d₂) :: rest₂))) := by
                          rw [encR_R1_succ, encR_R1_zero]
                          exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> encGuardedHalf specR ((.RW, d₂) :: rest₂)) (encGuardedHalf specL N)))
                            (mstep_cons (step_headD (raw_E1 (encGuardedHalf specR ((.RW, d₂) :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                        exact ⟨fun _ _ => ⟨_, h2, by rw [encR_RW, lb_pow_W_succ]; exact dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encR_R1_succ, encR_R1_zero, enc_pushR1, enc_pushR0, enc_pushL01, list_pow_one]
                        cases d₂ with
                        | zero =>
                            rw [encR_RW_zero]
                            exact mstep_cons (step_headD (raw_D1
                              ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                              (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_E1
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                  ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encR_RW_succ]
                            exact mstep_cons (step_headD (raw_D1
                              ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                              (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_E1
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                  ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
      | R0 =>
          match d with
          | d' + 2 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hvTail : validR (decTail .R0 d' restD) = true := by
                cases d' with
                | zero => exact validR_tail hD
                | succ d'' => exact validR_dec (validR_dec (validR_dec hD))
              have huD : ∃ rdD wrD peelD, rdD ≤ 3 ∧ wrD ≤ 1 ∧
                  HalfUpdate specR ((.R0, d' + 2) :: restD)
                    (pushR1 1 (decTail .R0 d' restD)) rdD wrD peelD ∧
                  guardedStackBitLen specR ((.R0, d' + 2) :: restD) =
                    2 + guardedStackBitLen specR (pushR1 1 (decTail .R0 d' restD)) := by
                cases d' with
                | zero =>
                    have h1 := hu_prepend_u specR [(.R0, 2)] (halfUpdate_pushR1 1 restD)
                    refine ⟨3, 1, false, by omega, by omega, ?_, ?_⟩
                    · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero] using h1
                    · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]; omega
                | succ d'' =>
                    refine ⟨3, 1, decide (d'' < d'' + 3 ∧ 2 ≤ d'' + 3), by omega, by omega, ?_, ?_⟩
                    · exact Or.inr ⟨[], [(.R1, 0)], .R0, d'' + 3, d'', restD, rfl, rfl, by decide,
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                          List.length_cons, List.length_nil]; omega, rfl⟩
                    · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0]; omega
              rcases huD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 2 hN, validR_pushR1 1 hvTail⟩,
                3, step_pack ?_ ?_ ?_⟩
              · exact jblu_flip_D_N (by omega) huD' (halfUpdate_pushL1 2 N) (by omega) (by omega)
                  (by simp) (fun _ => Or.inr (by rw [bitlen_pushL1]; omega))
              · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R0, d' + 2) :: restD))) [target_tm]⊢^{2}
                    ((((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (encGuardedHalf specR ((.R0, d') :: restD))) := by
                  rw [encR_R0_succ, encR_R0_succ]
                  exact mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> encGuardedHalf specR ((.R0, d') :: restD)) (encGuardedHalf specL N)))
                    (mstep_cons (step_headD (raw_B0 (encGuardedHalf specR ((.R0, d') :: restD)) ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                exact ⟨fun _ _ => ⟨_, h2, by rw [encR_R0, lb_pow_0_succ]; exact dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
              · simp only [evalStackCfg, encR_R0_succ, enc_pushR1, enc_pushL1, list_pow_one]
                cases d' with
                | zero =>
                    rw [encR_R0_zero]
                    exact mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restD) (encGuardedHalf specL N)))
                      (mstep_cons (step_headD (raw_B0 ((0 : Fin 2) >> encGuardedHalf specR restD) ((1 : Fin 2) >> encGuardedHalf specL N)))
                        (mstep_cons (step_headD (raw_C0 (encGuardedHalf specR restD) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                | succ d'' =>
                    rw [encR_R0_succ]
                    exact mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R0, d'') :: restD)) (encGuardedHalf specL N)))
                      (mstep_cons (step_headD (raw_B0 ((0 : Fin 2) >> encGuardedHalf specR ((.R0, d'') :: restD)) ((1 : Fin 2) >> encGuardedHalf specL N)))
                        (mstep_cons (step_headD (raw_C0 (encGuardedHalf specR ((.R0, d'') :: restD)) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
          | 1 =>
              cases restD with
              | nil => simp only [validR] at hD; cases hD
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R0 => exfalso; exact validR_ne_head hD rfl
                  | R1 =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hno : ∀ k r', rest₂ ≠ (.R1, k) :: r' := by
                        intro k r' heq; subst heq; exact validR_ne_head (validR_tail hD) rfl
                      set q := d₂ / 3
                      set rem := d₂ % 3
                      rcases halfUpdate_pushL101Rep_pushL1 q hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN⟩
                      have huD := halfUpdate_pop_prefix_R1_rem [(.R0, 1)] d₂ rest₂
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_pushL101Rep q (validL_pushL1 3 hN), validR_consR1Rem rem (validR_tail (validR_tail hD)) hno⟩,
                        3 + 3 * q, step_pack ?_ ?_ ?_⟩
                      · exact jblu_same_D (by omega) huD huN (by omega) (by omega)
                          (Or.inr (by rw [bitlen_pushL101Rep, bitlen_pushL1]; omega))
                          (fun _ => by rw [bitlen_pushL101Rep, bitlen_pushL1]; omega)
                      · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encR_R0_succ, encR_R0_zero, encR_R1,
                          enc_consR1Rem, enc_pushL101Rep, enc_pushL1]
                        rw [show d₂ + 1 = 1 + (3 * q + rem) by omega,
                          list_pow_add ([1] : List (Fin 2)) 1 (3 * q + rem), append_assoc_lb, list_pow_one,
                          list_pow_add ([1] : List (Fin 2)) (3 * q) rem, append_assoc_lb]
                        have h3 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₂))))) [target_tm]⊢^{3}
                            ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(3 : Fin 6)}}> (((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₂)))) :=
                          mstep_cons (step_headD (raw_D0
                            ((0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₂)))
                            (encGuardedHalf specL N)))
                            (mstep_cons (step_headD (raw_B0
                              ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₂)))
                              ((1 : Fin 2) >> encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_C1
                                (((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₂)))
                                ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                        exact mstep_add h3 (walk_D_111 q ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specR rest₂)
                          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))
                  | RW =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validR (decTail .RW d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validR_tail (validR_tail hD)
                        | succ d' => exact validR_dec (validR_tail hD)
                      rcases halfUpdate_pop_RW_to_101111 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specR [(.R0, 1)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_pushL1 2 hN, validR_pushR1 1 (validR_pushR0 1 (validR_pushR1 4 hvTail₂))⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD (halfUpdate_pushL1 2 N) (by omega) (by omega)
                          (by simp) (fun _ => Or.inr (by rw [bitlen_pushL1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R0, 1) :: (.RW, d₂) :: rest₂))) [target_tm]⊢^{2}
                            ((((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (encGuardedHalf specR ((.RW, d₂) :: rest₂))) := by
                          rw [encR_R0_succ, encR_R0_zero]
                          exact mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> encGuardedHalf specR ((.RW, d₂) :: rest₂)) (encGuardedHalf specL N)))
                            (mstep_cons (step_headD (raw_B0 (encGuardedHalf specR ((.RW, d₂) :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                        exact ⟨fun _ _ => ⟨_, h2, by rw [encR_RW, lb_pow_W_succ]; exact dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encR_R0_succ, encR_R0_zero, enc_pushR1, enc_pushR0, enc_pushL1, list_pow_one]
                        cases d₂ with
                        | zero =>
                            rw [encR_RW_zero]
                            exact mstep_cons (step_headD (raw_D0
                              ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                              (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_B0
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encR_RW_succ]
                            exact mstep_cons (step_headD (raw_D0
                              ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                              (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_B0
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
          | 0 =>
              cases restD with
              | nil => simp only [validR] at hD; cases hD
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R0 => exfalso; exact validR_ne_head hD rfl
                  | R1 =>
                      cases d₂ with
                      | zero => simp only [stepStack] at hst; cases hst
                      | succ k₁ =>
                          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                          have hvTail₂ : validR (decTail .R1 k₁ rest₂) = true := by
                            cases k₁ with
                            | zero => exact validR_tail (validR_tail hD)
                            | succ k' => exact validR_dec (validR_dec (validR_tail hD))
                          have huD : ∃ rdD wrD peelD, rdD ≤ 8 ∧ wrD ≤ 7 ∧
                              HalfUpdate specR ((.R0, 0) :: (.R1, k₁ + 1) :: rest₂)
                                (pushR1 1 (pushR0 1 (decTail .R1 k₁ rest₂))) rdD wrD peelD ∧
                              (peelD = true → guardedStackBitLen specR ((.R0, 0) :: (.R1, k₁ + 1) :: rest₂) ≤
                                1 + guardedStackBitLen specR (pushR1 1 (pushR0 1 (decTail .R1 k₁ rest₂)))) := by
                            cases k₁ with
                            | zero =>
                                rcases halfUpdate_pushR1_pushR0 0 0 (validR_tail (validR_tail hD)) with
                                  ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hpeelD⟩
                                have h1 := hu_prepend_u specR [(.R0, 0), (.R1, 1)] huD'
                                simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                  frameLenR_R0, frameLenR_R1, Nat.add_zero] at h1
                                refine ⟨3 + rdD, wrD, peelD, by omega, by omega, h1, ?_⟩
                                intro hp
                                have hne := hpeelD hp
                                change guardedStackBitLen specR ((.R0, 0) :: (.R1, 1) :: rest₂) ≤
                                  1 + guardedStackBitLen specR (pushR1 1 (pushR0 1 rest₂))
                                rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ hne]
                                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, frameLenR_R1]; omega
                            | succ k' =>
                                refine ⟨3, 2, decide (k' < k' + 2 ∧ 2 ≤ k' + 2), by omega, by omega, ?_, ?_⟩
                                · exact Or.inr ⟨[(.R0, 0)], [(.R1, 0), (.R0, 0)], .R1, k' + 2, k', rest₂, rfl, rfl, by decide,
                                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                                      List.length_cons, List.length_nil]; omega,
                                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                                      List.length_cons, List.length_nil]; omega, rfl⟩
                                · intro _
                                  change guardedStackBitLen specR ((.R0, 0) :: (.R1, k' + 2) :: rest₂) ≤
                                    1 + guardedStackBitLen specR (pushR1 1 (pushR0 1 ((.R1, k') :: rest₂)))
                                  rw [bitlen_pushR1, bitlen_pushR0_ne_nil _ (List.cons_ne_nil _ _)]
                                  simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, frameLenR_R1]; omega
                          rcases huD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                          refine ⟨(evalValid_iff _).mpr
                            ⟨validL_pushL1 1 hN, validR_pushR1 1 (validR_pushR0 1 hvTail₂)⟩,
                            4, step_pack ?_ ?_ ?_⟩
                          · exact jblu_flip_D_N (by omega) huD' (halfUpdate_pushL1 1 N) (by omega) (by omega)
                              (by simp) (fun hp => Or.inr (by have := hblD hp; rw [bitlen_pushL1]; omega))
                          · have h3 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R0, 0) :: (.R1, k₁ + 1) :: rest₂))) [target_tm]⊢^{3}
                                ((((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) <{{(2 : Fin 6)}} (((0 : Fin 2) >> encGuardedHalf specR (decTail .R1 k₁ rest₂)))) := by
                              rw [encR_R0_zero]
                              cases k₁ with
                              | zero =>
                                  rw [encR_R1_succ, encR_R1_zero]
                                  exact mstep_cons (step_headD (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂) (encGuardedHalf specL N)))
                                    (mstep_cons (step_headD (raw_B1 ((1 : Fin 2) >> encGuardedHalf specR rest₂) ((1 : Fin 2) >> encGuardedHalf specL N)))
                                      (mstep_cons (step_headD (raw_F1 (encGuardedHalf specR rest₂) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                              | succ k' =>
                                  rw [encR_R1_succ, encR_R1_succ]
                                  exact mstep_cons (step_headD (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R1, k') :: rest₂)) (encGuardedHalf specL N)))
                                    (mstep_cons (step_headD (raw_B1 ((1 : Fin 2) >> encGuardedHalf specR ((.R1, k') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N)))
                                      (mstep_cons (step_headD (raw_F1 (encGuardedHalf specR ((.R1, k') :: rest₂)) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                            exact ⟨fun _ _ => ⟨_, h3, dir_A0_headN _ _⟩, fun h _ => absurd h (by decide)⟩
                          · simp only [evalStackCfg, encR_R0_zero, enc_pushR1, enc_pushR0, enc_pushL1, list_pow_one]
                            cases k₁ with
                            | zero =>
                                rw [encR_R1_succ, encR_R1_zero]
                                exact mstep_cons (step_headD (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂) (encGuardedHalf specL N)))
                                  (mstep_cons (step_headD (raw_B1 ((1 : Fin 2) >> encGuardedHalf specR rest₂) ((1 : Fin 2) >> encGuardedHalf specL N)))
                                    (mstep_cons (step_headD (raw_F1 (encGuardedHalf specR rest₂) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)))
                                      (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> encGuardedHalf specR rest₂) ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))))
                            | succ k' =>
                                rw [encR_R1_succ, encR_R1_succ]
                                exact mstep_cons (step_headD (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R1, k') :: rest₂)) (encGuardedHalf specL N)))
                                  (mstep_cons (step_headD (raw_B1 ((1 : Fin 2) >> encGuardedHalf specR ((.R1, k') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N)))
                                    (mstep_cons (step_headD (raw_F1 (encGuardedHalf specR ((.R1, k') :: rest₂)) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)))
                                      (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> encGuardedHalf specR ((.R1, k') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))))
                  | RW =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validR (decTail .RW d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validR_tail (validR_tail hD)
                        | succ d' => exact validR_dec (validR_tail hD)
                      rcases halfUpdate_pop_RW_to_11111 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specR [(.R0, 0)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 2 hN, validR_pushR1 5 hvTail₂⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD (halfUpdate_pushL1 2 N) (by omega) (by omega)
                          (by simp) (fun _ => Or.inr (by rw [bitlen_pushL1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R0] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL N) {{(3 : Fin 6)}}> (encGuardedHalf specR ((.R0, 0) :: (.RW, d₂) :: rest₂))) [target_tm]⊢^{2}
                            ((((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N)) {{(1 : Fin 6)}}> (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decTail .RW d₂ rest₂)))) := by
                          rw [encR_R0_zero]
                          cases d₂ with
                          | zero =>
                              rw [encR_RW_zero]
                              exact mstep_cons (step_headD (raw_D0
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                (encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_B0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                  ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                          | succ d' =>
                              rw [encR_RW_succ]
                              exact mstep_cons (step_headD (raw_D0
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                (encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_B0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                  ((1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _))
                        exact ⟨fun _ _ => ⟨_, h2, dir_C0_headD _ _⟩, fun h _ => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encR_R0_zero, enc_pushR1, enc_pushL1]
                        cases d₂ with
                        | zero =>
                            rw [encR_RW_zero]
                            exact mstep_cons (step_headD (raw_D0
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                              (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_B0
                                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₂)
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encR_RW_succ]
                            exact mstep_cons (step_headD (raw_D0
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                              (encGuardedHalf specL N)))
                              (mstep_cons (step_headD (raw_B0
                                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                ((1 : Fin 2) >> encGuardedHalf specL N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.RW, d') :: rest₂))
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL N))) (mstep_0 _)))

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
  intro s s' hv hst
  rcases s with ⟨m, L, R⟩
  rcases (evalValid_iff _).mp hv with ⟨hL, hR⟩
  cases m with
  | mA => exact step_mA_sound R L hR hL s' hst
  | mB => exact step_mB_sound R L hR hL s' hst
  | mC => exact step_mC_sound R L hR hL s' hst
  | mD => exact step_mD_sound R L hR hL s' hst

-- ============================================================================
-- Section 8: Exact Halting Exit-Gate Soundness (`n_h ∈ {1, 2} ≤ 64`)
-- ============================================================================

private theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  intro s hv hnone
  rcases s with ⟨m, L, R⟩
  rcases (evalValid_iff _).mp hv with ⟨hL, hR⟩
  cases m with
  | mA =>
      cases L with
      | nil => simp only [stepStack] at hnone; cases hnone
      | cons r restN =>
          rcases r with ⟨t, d⟩
          cases t with
          | L1 => simp only [stepStack] at hnone; cases hnone
          | L01 =>
              cases d with
              | zero => simp only [stepStack] at hnone; cases hnone
              | succ d' => cases R <;> (simp only [stepStack] at hnone; cases hnone)
          | L5 =>
              simp only [stepStack] at hnone
              split at hnone <;> cases hnone
  | mC =>
      cases R with
      | nil => simp only [stepStack] at hnone; cases hnone
      | cons r restD =>
          rcases r with ⟨t, d⟩
          cases t with
          | R0 => simp only [stepStack] at hnone; cases hnone
          | RW => simp only [stepStack] at hnone; cases hnone
          | R1 =>
              match d with
              | 0 | 1 | _ + 2 => simp only [stepStack] at hnone; cases hnone
  | mB =>
      cases L with
      | nil => simp only [stepStack] at hnone; cases hnone
      | cons r restN =>
          rcases r with ⟨t, d⟩
          cases t with
          | L01 => simp only [stepStack] at hnone; cases hnone
          | L5 => simp only [stepStack] at hnone; cases hnone
          | L1 =>
              cases R with
              | nil =>
                  refine ⟨1, ⟨some 5, ⟨(0 : Fin 2), ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specL restN)), default⟩⟩,
                    by decide, ?_, raw_F0_halt _ _⟩
                  simp only [evalStackCfg, encR_nil, encL_L1, lb_pow_1_succ]
                  exact mstep_cons (step_headN (raw_B1 default ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specL restN))) (mstep_0 _)
              | cons rD restD =>
                  rcases rD with ⟨tD, kD⟩
                  cases tD with
                  | R1 => cases kD <;> (simp only [stepStack] at hnone; cases hnone)
                  | R0 =>
                      refine ⟨1, ⟨some 5, ⟨(0 : Fin 2), ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specL restN)), ((([0] : List (Fin 2)) ^ kD) +> encGuardedHalf specR restD)⟩⟩,
                        by decide, ?_, raw_F0_halt _ _⟩
                      simp only [evalStackCfg, encR_R0, lb_pow_0_succ, encL_L1, lb_pow_1_succ]
                      have h1 := step_headN (raw_B1 ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ kD) +> encGuardedHalf specR restD))
                        ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specL restN))
                      rw [headD_cons] at h1
                      exact mstep_cons h1 (mstep_0 _)
                  | RW =>
                      refine ⟨1, ⟨some 5, ⟨(0 : Fin 2), ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specL restN)), ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ kD) +> encGuardedHalf specR restD))⟩⟩,
                        by decide, ?_, raw_F0_halt _ _⟩
                      simp only [evalStackCfg, encR_RW, lb_pow_W_succ, encL_L1, lb_pow_1_succ]
                      have h1 := step_headN (raw_B1
                        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                          ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ kD) +> encGuardedHalf specR restD))
                        ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specL restN))
                      rw [headD_cons] at h1
                      exact mstep_cons h1 (mstep_0 _)
  | mD =>
      cases R with
      | nil => simp only [stepStack] at hnone; cases hnone
      | cons r restD =>
          rcases r with ⟨t, d⟩
          cases t with
          | RW => simp only [stepStack] at hnone; cases hnone
          | R1 =>
              match d with
              | _ + 2 => simp only [stepStack] at hnone; cases hnone
              | 0 =>
                  cases restD with
                  | nil => simp only [stepStack] at hnone; cases hnone
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | R1 => exfalso; exact validR_ne_head hR rfl
                      | RW => simp only [stepStack] at hnone; cases hnone
                      | R0 =>
                          cases d₂ with
                          | succ _ => simp only [stepStack] at hnone; cases hnone
                          | zero =>
                              cases rest₂ with
                              | nil => have ht := validR_tail hR; simp only [validR] at ht; cases ht
                              | cons r₃ rest₃ =>
                                  rcases r₃ with ⟨t₃, _⟩
                                  cases t₃ with
                                  | R0 => exfalso; exact validR_ne_head (validR_tail hR) rfl
                                  | R1 => simp only [stepStack] at hnone; cases hnone
                                  | RW => simp only [stepStack] at hnone; cases hnone
              | 1 =>
                  cases restD with
                  | nil => simp only [stepStack] at hnone; cases hnone
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, _⟩
                      cases t₂ with
                      | R1 => exfalso; exact validR_ne_head hR rfl
                      | R0 => simp only [stepStack] at hnone; cases hnone
                      | RW => simp only [stepStack] at hnone; cases hnone
          | R0 =>
              match d with
              | _ + 2 => simp only [stepStack] at hnone; cases hnone
              | 1 =>
                  cases restD with
                  | nil => simp only [validR] at hR; cases hR
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, _⟩
                      cases t₂ with
                      | R0 => exfalso; exact validR_ne_head hR rfl
                      | R1 => simp only [stepStack] at hnone; cases hnone
                      | RW => simp only [stepStack] at hnone; cases hnone
              | 0 =>
                  cases restD with
                  | nil => simp only [validR] at hR; cases hR
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | R0 => exfalso; exact validR_ne_head hR rfl
                      | RW => simp only [stepStack] at hnone; cases hnone
                      | R1 =>
                          cases d₂ with
                          | succ _ => simp only [stepStack] at hnone; cases hnone
                          | zero =>
                              have hno : ∀ k r', rest₂ ≠ (.R1, k) :: r' := by
                                intro k r' heq; subst heq; exact validR_ne_head (validR_tail hR) rfl
                              have hhd0 : (encGuardedHalf specR rest₂).head = 0 :=
                                encR_head_zero_of_not_R1 hno
                              refine ⟨2, ⟨some 5, ⟨(0 : Fin 2), ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L), (encGuardedHalf specR rest₂).tail⟩⟩,
                                by decide, ?_, raw_F0_halt _ _⟩
                              simp only [evalStackCfg, encR_R0_zero, encR_R1_zero]
                              have h1 := step_headD (raw_D0 ((1 : Fin 2) >> encGuardedHalf specR rest₂) (encGuardedHalf specL L))
                              have h2 := step_headD (raw_B1 (encGuardedHalf specR rest₂) ((1 : Fin 2) >> encGuardedHalf specL L))
                              rw [hhd0] at h2
                              exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

-- ============================================================================
-- Section 9: Blank-Tape Orbit, Unbounded Witnesses & Goal Theorem
-- ============================================================================

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨1, Nat.one_pos, ?_⟩
  have h1 : step target_tm (init []) = some (evalStackCfg s₀) := by
    simp only [evalStackCfg, s₀, encL_L1_zero, encR_nil]
    exact raw_B0 default default
  exact mstep_cons h1 (mstep_0 _)

private theorem specL_word_inj : Function.Injective specL.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem specR_word_inj : Function.Injective specR.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧
        ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mA, .mB, .mC, .mD], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.L1, .L01, .L5], [.R0, .R1, .RW],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L01 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | L5 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
  · intro t
    cases t with
    | R0 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | RW =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩

private theorem audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mA => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mB => exact ⟨0, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mC => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mD => exact ⟨3, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨4, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mA => change (some (2 : Fin 6) ≠ some 4); decide
  | mB => change (some (0 : Fin 6) ≠ some 4); decide
  | mC => change (some (1 : Fin 6) ≠ some 4); decide
  | mD => change (some (3 : Fin 6) ≠ some 4); decide

private def depthLPair : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L01, 0) :: (.L5, 0) :: depthLPair k

private theorem validL_depthLPair : ∀ k : ℕ, validL (depthLPair k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => validL_depthLPair (k + 1)

private theorem length_depthLPair : ∀ k : ℕ, (depthLPair k).length = 2 * k
  | 0 => rfl
  | k + 1 => by change (depthLPair k).length + 2 = 2 * (k + 1); rw [length_depthLPair k]; omega

private theorem audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mA, depthLPair D, []⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨validL_depthLPair D, rfl⟩, ?_⟩
  change D ≤ (depthLPair D).length + 0
  rw [length_depthLPair D]; omega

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
  refine ⟨fun D => ⟨.mA, [(.L1, D)], []⟩, fun D => ?_⟩
  dsimp only
  refine ⟨(evalValid_iff _).mpr ⟨rfl, rfl⟩, ⟨.mA, [], [(.R1, D)]⟩, D + 1, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have huN : HalfUpdate specL [(.L1, D)] [] (D + 1) 0 false :=
      Or.inl ⟨[(.L1, D)], [], [], rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl, rfl⟩
    exact jblu_same_N (by omega) (halfUpdate_pushR1 (D + 1) []) huN
      (by omega) (by omega) (Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]; omega)) (by simp)
  · intro h _; cases h
  · intro _ h; cases h
  · simp only [evalStackCfg, encR_nil, encL_L1, encR_R1, encL_nil]
    exact walk_A_1 (D + 1) default default
  · left
    refine ⟨[(.L1, D)], [], [], rfl, rfl, ?_⟩
    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]; omega

-- Chunked blank-tape orbit verification (`decide +kernel`, zero `set_option`)

private def stEq (a b : GuardedStackState StackMode TokL TokR) : Bool :=
  a.mode == b.mode && a.L == b.L && a.R == b.R

private theorem stEq_eq {a b : GuardedStackState StackMode TokL TokR} (h : stEq a b = true) : a = b := by
  rcases a with ⟨ma, La, Ra⟩; rcases b with ⟨mb, Lb, Rb⟩
  simp only [stEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

private theorem iter_step_eq (n : ℕ) (s target : GuardedStackState StackMode TokL TokR)
    (h : (match iterGuardedStack stepStack n s with | some s' => stEq s' target | none => false) = true) :
    iterGuardedStack stepStack n s = some target := by
  cases hi : iterGuardedStack stepStack n s with
  | none => simp only [hi] at h; cases h
  | some s' => simp only [hi] at h; exact congrArg some (stEq_eq h)

private theorem step_eq (s target : GuardedStackState StackMode TokL TokR)
    (h : (match stepStack s with | some s' => stEq s' target | none => false) = true) :
    stepStack s = some target := by
  cases hs : stepStack s with
  | none => simp only [hs] at h; cases h
  | some s' => simp only [hs] at h; exact congrArg some (stEq_eq h)

private theorem iter_add {S : Type*} (f : S → Option S) (a b : ℕ) (s s1 s2 : S)
    (h1 : iterGuardedStack f a s = some s1) (h2 : iterGuardedStack f b s1 = some s2) :
    iterGuardedStack f (a + b) s = some s2 := by
  induction a generalizing s with
  | zero => cases h1; simpa only [Nat.zero_add] using h2
  | succ a ih =>
      rw [Nat.succ_add]; simp only [iterGuardedStack] at h1 ⊢
      cases hf : f s with
      | none => rw [hf] at h1; cases h1
      | some sm => rw [hf] at h1; exact ih sm h1

private theorem checkOrbitAt_exists {S : Type*} (stepF : S → Option S) (s0 : S)
    (n : ℕ) (pred : S → Bool)
    (h : (match iterGuardedStack stepF n s0 with | some s => pred s | none => false) = true) :
    ∃ s, iterGuardedStack stepF n s0 = some s ∧ pred s = true := by
  cases hi : iterGuardedStack stepF n s0 with
  | none => rw [hi] at h; cases h
  | some s => rw [hi] at h; exact ⟨s, rfl, h⟩

private def st_200 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 5), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 3), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 1)], [(.RW, 0), (.R0, 1), (.RW, 0), (.R0, 11), (.RW, 0), (.R1, 2), (.R0, 5), (.R1, 1)]⟩
private def st_600 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 0), (.R1, 0), (.R0, 2), (.RW, 0), (.R1, 30), (.R0, 2), (.RW, 0), (.R0, 1), (.RW, 0), (.R1, 2), (.R0, 5), (.R1, 1)]⟩
private def st_800 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 8), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_1000 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 5), (.RW, 1), (.R1, 1), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_1200 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 0)], [(.R1, 0), (.R0, 6), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 4), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_1400 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 1), (.R1, 0), (.R0, 7), (.RW, 1), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 8), (.RW, 0), (.R1, 4), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_1600 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L01, 0), (.L1, 1)], [(.R1, 0), (.RW, 0), (.R1, 8), (.RW, 1), (.R0, 2), (.RW, 1), (.R1, 4), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 8), (.RW, 0), (.R1, 4), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_1800 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.RW, 0), (.R1, 8), (.R0, 2), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 8), (.RW, 0), (.R1, 4), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_2000 : GuardedStackState StackMode TokL TokR := ⟨.mA, [], [(.R1, 14), (.R0, 4), (.RW, 0), (.R1, 12), (.R0, 2), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 8), (.RW, 0), (.R1, 4), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_2200 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 8), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 8), (.RW, 0), (.R1, 4), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_2400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 1), (.R0, 2), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 11), (.RW, 1), (.R1, 5), (.RW, 0), (.R1, 14), (.R0, 2), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 8), (.RW, 0), (.R1, 4), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_2600 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 3), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R0, 11), (.RW, 1), (.R1, 7), (.R0, 1), (.RW, 0), (.R1, 11), (.RW, 1), (.R1, 5), (.RW, 0), (.R1, 14), (.R0, 2), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 8), (.RW, 0), (.R1, 4), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_2800 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L5, 1), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 0), (.R1, 3), (.RW, 0), (.R0, 0), (.R1, 8), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0)]⟩
private def st_3000 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L5, 1), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.RW, 1), (.R1, 17), (.R0, 5), (.RW, 0), (.R1, 3)]⟩
private def st_3200 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L5, 1), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 5), (.RW, 1), (.R1, 5), (.R0, 5), (.RW, 0)]⟩
private def st_3400 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 5), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.RW, 0), (.R1, 5), (.R0, 17), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_3600 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 0), (.R1, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.RW, 0), (.R0, 1), (.RW, 0), (.R1, 8), (.RW, 0), (.R0, 8), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_3800 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 9)], [(.R1, 0), (.R0, 2), (.RW, 0), (.R0, 3), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_4000 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 1), (.L1, 9)], [(.R1, 2), (.R0, 2), (.RW, 0), (.R1, 13), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 3), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_4200 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 1), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 0), (.R1, 7), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 3), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_4400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 1)], [(.R0, 1), (.RW, 1), (.R0, 2), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 3), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_4600 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L5, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 1), (.R1, 0), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 3), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_4800 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 1), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R0, 2), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 3), (.R0, 3), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_5000 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L5, 0), (.L1, 8), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L5, 1), (.L1, 2), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 3), (.R0, 5), (.RW, 0), (.R1, 5), (.R0, 0), (.R1, 6), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_5200 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 0), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 2), (.RW, 0), (.R1, 8), (.RW, 0), (.R1, 8), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_5400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 1)], [(.R0, 4), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 14), (.RW, 1), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_5600 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L5, 0), (.L1, 3)], [(.R1, 0), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 1), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_5800 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 12), (.L5, 0), (.L1, 11), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.RW, 0), (.R1, 8), (.RW, 0), (.R0, 0), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 1), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_6000 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L5, 0), (.L1, 8), (.L5, 0), (.L1, 3)], [(.R1, 3), (.RW, 0), (.R1, 5), (.R0, 1), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_6200 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 1), (.R1, 7), (.R0, 1), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_6400 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 9)], [(.R1, 0), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_6600 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 2), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 9), (.R0, 3), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R1, 5), (.RW, 1), (.R0, 2), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_6800 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 5), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R1, 5), (.RW, 1), (.R0, 2), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_7000 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 1), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 0), (.R1, 3), (.R0, 11), (.RW, 0), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_7200 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 3), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R0, 2), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 1), (.R1, 5), (.RW, 2), (.R0, 8), (.RW, 0), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_7400 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 11), (.RW, 0), (.R1, 1), (.R0, 1), (.RW, 0), (.R1, 22), (.R0, 5), (.RW, 2), (.R1, 5), (.RW, 2), (.R0, 8), (.RW, 0), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_7505 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 9), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 3)], [(.RW, 4), (.R1, 5), (.RW, 2), (.R0, 8), (.RW, 0), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_7600 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_7800 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 0)], [(.R1, 0), (.R0, 0), (.RW, 0), (.R1, 2), (.R0, 3), (.RW, 0), (.R1, 19), (.R0, 3), (.RW, 0), (.R1, 0), (.R0, 8), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_8000 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 3), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R0, 5), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 5), (.R0, 0), (.R1, 9), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_8200 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R0, 4), (.RW, 0), (.R1, 5), (.RW, 1), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 5), (.R0, 0), (.R1, 9), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_8400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 10)], [(.RW, 0), (.R1, 20), (.RW, 1), (.R1, 1), (.R0, 1), (.RW, 0), (.R1, 5), (.RW, 1), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 5), (.R0, 0), (.R1, 9), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_8600 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 0), (.L1, 15)], [(.R1, 14), (.R0, 5), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 11), (.R0, 5), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 9), (.R0, 0), (.R1, 9), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_8800 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 3)], [(.R1, 0), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 16), (.R0, 8), (.RW, 0), (.R1, 1), (.R0, 2), (.RW, 0), (.R1, 11), (.R0, 5), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 9), (.R0, 0), (.R1, 9), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_9000 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R0, 0), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 9), (.R0, 2), (.RW, 0), (.R1, 11), (.R0, 5), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 9), (.R0, 0), (.R1, 9), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_9200 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 5), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 1)], [(.R1, 0), (.R0, 2), (.RW, 0), (.R1, 1), (.R0, 2), (.RW, 0), (.R1, 5), (.R0, 2), (.RW, 0), (.R1, 13), (.R0, 2), (.RW, 0), (.R1, 11), (.R0, 5), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 9), (.R0, 0), (.R1, 9), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_9400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 3), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.RW, 0), (.R0, 3), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 9), (.R0, 0), (.R1, 9), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_9600 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 3), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 5), (.L5, 0), (.L1, 5), (.L5, 0), (.L1, 5), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R0, 5), (.RW, 0), (.R1, 8), (.RW, 0), (.R1, 6), (.RW, 1), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_9800 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 8), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 11), (.L5, 0), (.L1, 5), (.L5, 0), (.L1, 5), (.L5, 0), (.L1, 5), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.RW, 0), (.R0, 1), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_10000 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 5), (.RW, 1), (.R1, 11), (.R0, 11), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 14), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_10200 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 0), (.L1, 5), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 5), (.R0, 11), (.RW, 0), (.R0, 14), (.RW, 2), (.R1, 11), (.RW, 1), (.R1, 8), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_10400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 2), (.RW, 0), (.R0, 5), (.RW, 2), (.R1, 11), (.RW, 1), (.R1, 8), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_10600 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 3), (.L5, 1), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 3), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L5, 0), (.L1, 5), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R0, 5), (.RW, 0), (.R1, 10), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_10800 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 1), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 11), (.L5, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L5, 0), (.L1, 5), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 2), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 12), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_11000 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 5), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 11), (.L5, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L5, 0), (.L1, 5), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 5), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_11200 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 5), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 1), (.L1, 11), (.L5, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L5, 0), (.L1, 5), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 11), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_11400 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 0), (.R1, 3), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 17), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R0, 14), (.RW, 1), (.R1, 17), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 14), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 11), (.RW, 0), (.R0, 8), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_11600 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 5), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 17), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 2), (.RW, 0), (.R1, 5), (.RW, 1), (.R0, 14), (.RW, 1), (.R1, 17), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 14), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 11), (.RW, 0), (.R0, 8), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_11800 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 3), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 17), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.RW, 0), (.R1, 8), (.R0, 2), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_12000 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 11), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 17), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 1), (.R1, 8), (.R0, 2), (.RW, 1), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_12200 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 1), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R0, 2), (.RW, 0), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 14), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 14), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 1), (.R1, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 1), (.R1, 8), (.R0, 2), (.RW, 1), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_12400 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 2), (.L5, 3), (.L1, 8), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 0), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 14), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 14), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 1), (.R1, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 1), (.R1, 8), (.R0, 2), (.RW, 1), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_12401 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L5, 3), (.L1, 8), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 3), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 14), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 14), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 1), (.R1, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 1), (.R1, 8), (.R0, 2), (.RW, 1), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private theorem ck_200 : iterGuardedStack stepStack 200 s₀ = some st_200 :=
  iter_step_eq 200 s₀ st_200 (by decide +kernel)
private theorem reach_200 : iterGuardedStack stepStack 200 s₀ = some st_200 := ck_200
private theorem ck_400 : iterGuardedStack stepStack 200 st_200 = some st_400 :=
  iter_step_eq 200 st_200 st_400 (by decide +kernel)
private theorem reach_400 : iterGuardedStack stepStack 400 s₀ = some st_400 :=
  iter_add stepStack 200 200 s₀ st_200 st_400 reach_200 ck_400
private theorem ck_600 : iterGuardedStack stepStack 200 st_400 = some st_600 :=
  iter_step_eq 200 st_400 st_600 (by decide +kernel)
private theorem reach_600 : iterGuardedStack stepStack 600 s₀ = some st_600 :=
  iter_add stepStack 400 200 s₀ st_400 st_600 reach_400 ck_600
private theorem ck_800 : iterGuardedStack stepStack 200 st_600 = some st_800 :=
  iter_step_eq 200 st_600 st_800 (by decide +kernel)
private theorem reach_800 : iterGuardedStack stepStack 800 s₀ = some st_800 :=
  iter_add stepStack 600 200 s₀ st_600 st_800 reach_600 ck_800
private theorem ck_1000 : iterGuardedStack stepStack 200 st_800 = some st_1000 :=
  iter_step_eq 200 st_800 st_1000 (by decide +kernel)
private theorem reach_1000 : iterGuardedStack stepStack 1000 s₀ = some st_1000 :=
  iter_add stepStack 800 200 s₀ st_800 st_1000 reach_800 ck_1000
private theorem ck_1200 : iterGuardedStack stepStack 200 st_1000 = some st_1200 :=
  iter_step_eq 200 st_1000 st_1200 (by decide +kernel)
private theorem reach_1200 : iterGuardedStack stepStack 1200 s₀ = some st_1200 :=
  iter_add stepStack 1000 200 s₀ st_1000 st_1200 reach_1000 ck_1200
private theorem ck_1400 : iterGuardedStack stepStack 200 st_1200 = some st_1400 :=
  iter_step_eq 200 st_1200 st_1400 (by decide +kernel)
private theorem reach_1400 : iterGuardedStack stepStack 1400 s₀ = some st_1400 :=
  iter_add stepStack 1200 200 s₀ st_1200 st_1400 reach_1200 ck_1400
private theorem ck_1600 : iterGuardedStack stepStack 200 st_1400 = some st_1600 :=
  iter_step_eq 200 st_1400 st_1600 (by decide +kernel)
private theorem reach_1600 : iterGuardedStack stepStack 1600 s₀ = some st_1600 :=
  iter_add stepStack 1400 200 s₀ st_1400 st_1600 reach_1400 ck_1600
private theorem ck_1800 : iterGuardedStack stepStack 200 st_1600 = some st_1800 :=
  iter_step_eq 200 st_1600 st_1800 (by decide +kernel)
private theorem reach_1800 : iterGuardedStack stepStack 1800 s₀ = some st_1800 :=
  iter_add stepStack 1600 200 s₀ st_1600 st_1800 reach_1600 ck_1800
private theorem ck_2000 : iterGuardedStack stepStack 200 st_1800 = some st_2000 :=
  iter_step_eq 200 st_1800 st_2000 (by decide +kernel)
private theorem reach_2000 : iterGuardedStack stepStack 2000 s₀ = some st_2000 :=
  iter_add stepStack 1800 200 s₀ st_1800 st_2000 reach_1800 ck_2000
private theorem ck_2200 : iterGuardedStack stepStack 200 st_2000 = some st_2200 :=
  iter_step_eq 200 st_2000 st_2200 (by decide +kernel)
private theorem reach_2200 : iterGuardedStack stepStack 2200 s₀ = some st_2200 :=
  iter_add stepStack 2000 200 s₀ st_2000 st_2200 reach_2000 ck_2200
private theorem ck_2400 : iterGuardedStack stepStack 200 st_2200 = some st_2400 :=
  iter_step_eq 200 st_2200 st_2400 (by decide +kernel)
private theorem reach_2400 : iterGuardedStack stepStack 2400 s₀ = some st_2400 :=
  iter_add stepStack 2200 200 s₀ st_2200 st_2400 reach_2200 ck_2400
private theorem ck_2600 : iterGuardedStack stepStack 200 st_2400 = some st_2600 :=
  iter_step_eq 200 st_2400 st_2600 (by decide +kernel)
private theorem reach_2600 : iterGuardedStack stepStack 2600 s₀ = some st_2600 :=
  iter_add stepStack 2400 200 s₀ st_2400 st_2600 reach_2400 ck_2600
private theorem ck_2800 : iterGuardedStack stepStack 200 st_2600 = some st_2800 :=
  iter_step_eq 200 st_2600 st_2800 (by decide +kernel)
private theorem reach_2800 : iterGuardedStack stepStack 2800 s₀ = some st_2800 :=
  iter_add stepStack 2600 200 s₀ st_2600 st_2800 reach_2600 ck_2800
private theorem ck_3000 : iterGuardedStack stepStack 200 st_2800 = some st_3000 :=
  iter_step_eq 200 st_2800 st_3000 (by decide +kernel)
private theorem reach_3000 : iterGuardedStack stepStack 3000 s₀ = some st_3000 :=
  iter_add stepStack 2800 200 s₀ st_2800 st_3000 reach_2800 ck_3000
private theorem ck_3200 : iterGuardedStack stepStack 200 st_3000 = some st_3200 :=
  iter_step_eq 200 st_3000 st_3200 (by decide +kernel)
private theorem reach_3200 : iterGuardedStack stepStack 3200 s₀ = some st_3200 :=
  iter_add stepStack 3000 200 s₀ st_3000 st_3200 reach_3000 ck_3200
private theorem ck_3400 : iterGuardedStack stepStack 200 st_3200 = some st_3400 :=
  iter_step_eq 200 st_3200 st_3400 (by decide +kernel)
private theorem reach_3400 : iterGuardedStack stepStack 3400 s₀ = some st_3400 :=
  iter_add stepStack 3200 200 s₀ st_3200 st_3400 reach_3200 ck_3400
private theorem ck_3600 : iterGuardedStack stepStack 200 st_3400 = some st_3600 :=
  iter_step_eq 200 st_3400 st_3600 (by decide +kernel)
private theorem reach_3600 : iterGuardedStack stepStack 3600 s₀ = some st_3600 :=
  iter_add stepStack 3400 200 s₀ st_3400 st_3600 reach_3400 ck_3600
private theorem ck_3800 : iterGuardedStack stepStack 200 st_3600 = some st_3800 :=
  iter_step_eq 200 st_3600 st_3800 (by decide +kernel)
private theorem reach_3800 : iterGuardedStack stepStack 3800 s₀ = some st_3800 :=
  iter_add stepStack 3600 200 s₀ st_3600 st_3800 reach_3600 ck_3800
private theorem ck_4000 : iterGuardedStack stepStack 200 st_3800 = some st_4000 :=
  iter_step_eq 200 st_3800 st_4000 (by decide +kernel)
private theorem reach_4000 : iterGuardedStack stepStack 4000 s₀ = some st_4000 :=
  iter_add stepStack 3800 200 s₀ st_3800 st_4000 reach_3800 ck_4000
private theorem ck_4200 : iterGuardedStack stepStack 200 st_4000 = some st_4200 :=
  iter_step_eq 200 st_4000 st_4200 (by decide +kernel)
private theorem reach_4200 : iterGuardedStack stepStack 4200 s₀ = some st_4200 :=
  iter_add stepStack 4000 200 s₀ st_4000 st_4200 reach_4000 ck_4200
private theorem ck_4400 : iterGuardedStack stepStack 200 st_4200 = some st_4400 :=
  iter_step_eq 200 st_4200 st_4400 (by decide +kernel)
private theorem reach_4400 : iterGuardedStack stepStack 4400 s₀ = some st_4400 :=
  iter_add stepStack 4200 200 s₀ st_4200 st_4400 reach_4200 ck_4400
private theorem ck_4600 : iterGuardedStack stepStack 200 st_4400 = some st_4600 :=
  iter_step_eq 200 st_4400 st_4600 (by decide +kernel)
private theorem reach_4600 : iterGuardedStack stepStack 4600 s₀ = some st_4600 :=
  iter_add stepStack 4400 200 s₀ st_4400 st_4600 reach_4400 ck_4600
private theorem ck_4800 : iterGuardedStack stepStack 200 st_4600 = some st_4800 :=
  iter_step_eq 200 st_4600 st_4800 (by decide +kernel)
private theorem reach_4800 : iterGuardedStack stepStack 4800 s₀ = some st_4800 :=
  iter_add stepStack 4600 200 s₀ st_4600 st_4800 reach_4600 ck_4800
private theorem ck_5000 : iterGuardedStack stepStack 200 st_4800 = some st_5000 :=
  iter_step_eq 200 st_4800 st_5000 (by decide +kernel)
private theorem reach_5000 : iterGuardedStack stepStack 5000 s₀ = some st_5000 :=
  iter_add stepStack 4800 200 s₀ st_4800 st_5000 reach_4800 ck_5000
private theorem ck_5200 : iterGuardedStack stepStack 200 st_5000 = some st_5200 :=
  iter_step_eq 200 st_5000 st_5200 (by decide +kernel)
private theorem reach_5200 : iterGuardedStack stepStack 5200 s₀ = some st_5200 :=
  iter_add stepStack 5000 200 s₀ st_5000 st_5200 reach_5000 ck_5200
private theorem ck_5400 : iterGuardedStack stepStack 200 st_5200 = some st_5400 :=
  iter_step_eq 200 st_5200 st_5400 (by decide +kernel)
private theorem reach_5400 : iterGuardedStack stepStack 5400 s₀ = some st_5400 :=
  iter_add stepStack 5200 200 s₀ st_5200 st_5400 reach_5200 ck_5400
private theorem ck_5600 : iterGuardedStack stepStack 200 st_5400 = some st_5600 :=
  iter_step_eq 200 st_5400 st_5600 (by decide +kernel)
private theorem reach_5600 : iterGuardedStack stepStack 5600 s₀ = some st_5600 :=
  iter_add stepStack 5400 200 s₀ st_5400 st_5600 reach_5400 ck_5600
private theorem ck_5800 : iterGuardedStack stepStack 200 st_5600 = some st_5800 :=
  iter_step_eq 200 st_5600 st_5800 (by decide +kernel)
private theorem reach_5800 : iterGuardedStack stepStack 5800 s₀ = some st_5800 :=
  iter_add stepStack 5600 200 s₀ st_5600 st_5800 reach_5600 ck_5800
private theorem ck_6000 : iterGuardedStack stepStack 200 st_5800 = some st_6000 :=
  iter_step_eq 200 st_5800 st_6000 (by decide +kernel)
private theorem reach_6000 : iterGuardedStack stepStack 6000 s₀ = some st_6000 :=
  iter_add stepStack 5800 200 s₀ st_5800 st_6000 reach_5800 ck_6000
private theorem ck_6200 : iterGuardedStack stepStack 200 st_6000 = some st_6200 :=
  iter_step_eq 200 st_6000 st_6200 (by decide +kernel)
private theorem reach_6200 : iterGuardedStack stepStack 6200 s₀ = some st_6200 :=
  iter_add stepStack 6000 200 s₀ st_6000 st_6200 reach_6000 ck_6200
private theorem ck_6400 : iterGuardedStack stepStack 200 st_6200 = some st_6400 :=
  iter_step_eq 200 st_6200 st_6400 (by decide +kernel)
private theorem reach_6400 : iterGuardedStack stepStack 6400 s₀ = some st_6400 :=
  iter_add stepStack 6200 200 s₀ st_6200 st_6400 reach_6200 ck_6400
private theorem ck_6600 : iterGuardedStack stepStack 200 st_6400 = some st_6600 :=
  iter_step_eq 200 st_6400 st_6600 (by decide +kernel)
private theorem reach_6600 : iterGuardedStack stepStack 6600 s₀ = some st_6600 :=
  iter_add stepStack 6400 200 s₀ st_6400 st_6600 reach_6400 ck_6600
private theorem ck_6800 : iterGuardedStack stepStack 200 st_6600 = some st_6800 :=
  iter_step_eq 200 st_6600 st_6800 (by decide +kernel)
private theorem reach_6800 : iterGuardedStack stepStack 6800 s₀ = some st_6800 :=
  iter_add stepStack 6600 200 s₀ st_6600 st_6800 reach_6600 ck_6800
private theorem ck_7000 : iterGuardedStack stepStack 200 st_6800 = some st_7000 :=
  iter_step_eq 200 st_6800 st_7000 (by decide +kernel)
private theorem reach_7000 : iterGuardedStack stepStack 7000 s₀ = some st_7000 :=
  iter_add stepStack 6800 200 s₀ st_6800 st_7000 reach_6800 ck_7000
private theorem ck_7200 : iterGuardedStack stepStack 200 st_7000 = some st_7200 :=
  iter_step_eq 200 st_7000 st_7200 (by decide +kernel)
private theorem reach_7200 : iterGuardedStack stepStack 7200 s₀ = some st_7200 :=
  iter_add stepStack 7000 200 s₀ st_7000 st_7200 reach_7000 ck_7200
private theorem ck_7400 : iterGuardedStack stepStack 200 st_7200 = some st_7400 :=
  iter_step_eq 200 st_7200 st_7400 (by decide +kernel)
private theorem reach_7400 : iterGuardedStack stepStack 7400 s₀ = some st_7400 :=
  iter_add stepStack 7200 200 s₀ st_7200 st_7400 reach_7200 ck_7400
private theorem ck_7505 : iterGuardedStack stepStack 105 st_7400 = some st_7505 :=
  iter_step_eq 105 st_7400 st_7505 (by decide +kernel)
private theorem reach_7505 : iterGuardedStack stepStack 7505 s₀ = some st_7505 :=
  iter_add stepStack 7400 105 s₀ st_7400 st_7505 reach_7400 ck_7505
private theorem ck_7600 : iterGuardedStack stepStack 95 st_7505 = some st_7600 :=
  iter_step_eq 95 st_7505 st_7600 (by decide +kernel)
private theorem reach_7600 : iterGuardedStack stepStack 7600 s₀ = some st_7600 :=
  iter_add stepStack 7505 95 s₀ st_7505 st_7600 reach_7505 ck_7600
private theorem ck_7800 : iterGuardedStack stepStack 200 st_7600 = some st_7800 :=
  iter_step_eq 200 st_7600 st_7800 (by decide +kernel)
private theorem reach_7800 : iterGuardedStack stepStack 7800 s₀ = some st_7800 :=
  iter_add stepStack 7600 200 s₀ st_7600 st_7800 reach_7600 ck_7800
private theorem ck_8000 : iterGuardedStack stepStack 200 st_7800 = some st_8000 :=
  iter_step_eq 200 st_7800 st_8000 (by decide +kernel)
private theorem reach_8000 : iterGuardedStack stepStack 8000 s₀ = some st_8000 :=
  iter_add stepStack 7800 200 s₀ st_7800 st_8000 reach_7800 ck_8000
private theorem ck_8200 : iterGuardedStack stepStack 200 st_8000 = some st_8200 :=
  iter_step_eq 200 st_8000 st_8200 (by decide +kernel)
private theorem reach_8200 : iterGuardedStack stepStack 8200 s₀ = some st_8200 :=
  iter_add stepStack 8000 200 s₀ st_8000 st_8200 reach_8000 ck_8200
private theorem ck_8400 : iterGuardedStack stepStack 200 st_8200 = some st_8400 :=
  iter_step_eq 200 st_8200 st_8400 (by decide +kernel)
private theorem reach_8400 : iterGuardedStack stepStack 8400 s₀ = some st_8400 :=
  iter_add stepStack 8200 200 s₀ st_8200 st_8400 reach_8200 ck_8400
private theorem ck_8600 : iterGuardedStack stepStack 200 st_8400 = some st_8600 :=
  iter_step_eq 200 st_8400 st_8600 (by decide +kernel)
private theorem reach_8600 : iterGuardedStack stepStack 8600 s₀ = some st_8600 :=
  iter_add stepStack 8400 200 s₀ st_8400 st_8600 reach_8400 ck_8600
private theorem ck_8800 : iterGuardedStack stepStack 200 st_8600 = some st_8800 :=
  iter_step_eq 200 st_8600 st_8800 (by decide +kernel)
private theorem reach_8800 : iterGuardedStack stepStack 8800 s₀ = some st_8800 :=
  iter_add stepStack 8600 200 s₀ st_8600 st_8800 reach_8600 ck_8800
private theorem ck_9000 : iterGuardedStack stepStack 200 st_8800 = some st_9000 :=
  iter_step_eq 200 st_8800 st_9000 (by decide +kernel)
private theorem reach_9000 : iterGuardedStack stepStack 9000 s₀ = some st_9000 :=
  iter_add stepStack 8800 200 s₀ st_8800 st_9000 reach_8800 ck_9000
private theorem ck_9200 : iterGuardedStack stepStack 200 st_9000 = some st_9200 :=
  iter_step_eq 200 st_9000 st_9200 (by decide +kernel)
private theorem reach_9200 : iterGuardedStack stepStack 9200 s₀ = some st_9200 :=
  iter_add stepStack 9000 200 s₀ st_9000 st_9200 reach_9000 ck_9200
private theorem ck_9400 : iterGuardedStack stepStack 200 st_9200 = some st_9400 :=
  iter_step_eq 200 st_9200 st_9400 (by decide +kernel)
private theorem reach_9400 : iterGuardedStack stepStack 9400 s₀ = some st_9400 :=
  iter_add stepStack 9200 200 s₀ st_9200 st_9400 reach_9200 ck_9400
private theorem ck_9600 : iterGuardedStack stepStack 200 st_9400 = some st_9600 :=
  iter_step_eq 200 st_9400 st_9600 (by decide +kernel)
private theorem reach_9600 : iterGuardedStack stepStack 9600 s₀ = some st_9600 :=
  iter_add stepStack 9400 200 s₀ st_9400 st_9600 reach_9400 ck_9600
private theorem ck_9800 : iterGuardedStack stepStack 200 st_9600 = some st_9800 :=
  iter_step_eq 200 st_9600 st_9800 (by decide +kernel)
private theorem reach_9800 : iterGuardedStack stepStack 9800 s₀ = some st_9800 :=
  iter_add stepStack 9600 200 s₀ st_9600 st_9800 reach_9600 ck_9800
private theorem ck_10000 : iterGuardedStack stepStack 200 st_9800 = some st_10000 :=
  iter_step_eq 200 st_9800 st_10000 (by decide +kernel)
private theorem reach_10000 : iterGuardedStack stepStack 10000 s₀ = some st_10000 :=
  iter_add stepStack 9800 200 s₀ st_9800 st_10000 reach_9800 ck_10000
private theorem ck_10200 : iterGuardedStack stepStack 200 st_10000 = some st_10200 :=
  iter_step_eq 200 st_10000 st_10200 (by decide +kernel)
private theorem reach_10200 : iterGuardedStack stepStack 10200 s₀ = some st_10200 :=
  iter_add stepStack 10000 200 s₀ st_10000 st_10200 reach_10000 ck_10200
private theorem ck_10400 : iterGuardedStack stepStack 200 st_10200 = some st_10400 :=
  iter_step_eq 200 st_10200 st_10400 (by decide +kernel)
private theorem reach_10400 : iterGuardedStack stepStack 10400 s₀ = some st_10400 :=
  iter_add stepStack 10200 200 s₀ st_10200 st_10400 reach_10200 ck_10400
private theorem ck_10600 : iterGuardedStack stepStack 200 st_10400 = some st_10600 :=
  iter_step_eq 200 st_10400 st_10600 (by decide +kernel)
private theorem reach_10600 : iterGuardedStack stepStack 10600 s₀ = some st_10600 :=
  iter_add stepStack 10400 200 s₀ st_10400 st_10600 reach_10400 ck_10600
private theorem ck_10800 : iterGuardedStack stepStack 200 st_10600 = some st_10800 :=
  iter_step_eq 200 st_10600 st_10800 (by decide +kernel)
private theorem reach_10800 : iterGuardedStack stepStack 10800 s₀ = some st_10800 :=
  iter_add stepStack 10600 200 s₀ st_10600 st_10800 reach_10600 ck_10800
private theorem ck_11000 : iterGuardedStack stepStack 200 st_10800 = some st_11000 :=
  iter_step_eq 200 st_10800 st_11000 (by decide +kernel)
private theorem reach_11000 : iterGuardedStack stepStack 11000 s₀ = some st_11000 :=
  iter_add stepStack 10800 200 s₀ st_10800 st_11000 reach_10800 ck_11000
private theorem ck_11200 : iterGuardedStack stepStack 200 st_11000 = some st_11200 :=
  iter_step_eq 200 st_11000 st_11200 (by decide +kernel)
private theorem reach_11200 : iterGuardedStack stepStack 11200 s₀ = some st_11200 :=
  iter_add stepStack 11000 200 s₀ st_11000 st_11200 reach_11000 ck_11200
private theorem ck_11400 : iterGuardedStack stepStack 200 st_11200 = some st_11400 :=
  iter_step_eq 200 st_11200 st_11400 (by decide +kernel)
private theorem reach_11400 : iterGuardedStack stepStack 11400 s₀ = some st_11400 :=
  iter_add stepStack 11200 200 s₀ st_11200 st_11400 reach_11200 ck_11400
private theorem ck_11600 : iterGuardedStack stepStack 200 st_11400 = some st_11600 :=
  iter_step_eq 200 st_11400 st_11600 (by decide +kernel)
private theorem reach_11600 : iterGuardedStack stepStack 11600 s₀ = some st_11600 :=
  iter_add stepStack 11400 200 s₀ st_11400 st_11600 reach_11400 ck_11600
private theorem ck_11800 : iterGuardedStack stepStack 200 st_11600 = some st_11800 :=
  iter_step_eq 200 st_11600 st_11800 (by decide +kernel)
private theorem reach_11800 : iterGuardedStack stepStack 11800 s₀ = some st_11800 :=
  iter_add stepStack 11600 200 s₀ st_11600 st_11800 reach_11600 ck_11800
private theorem ck_12000 : iterGuardedStack stepStack 200 st_11800 = some st_12000 :=
  iter_step_eq 200 st_11800 st_12000 (by decide +kernel)
private theorem reach_12000 : iterGuardedStack stepStack 12000 s₀ = some st_12000 :=
  iter_add stepStack 11800 200 s₀ st_11800 st_12000 reach_11800 ck_12000
private theorem ck_12200 : iterGuardedStack stepStack 200 st_12000 = some st_12200 :=
  iter_step_eq 200 st_12000 st_12200 (by decide +kernel)
private theorem reach_12200 : iterGuardedStack stepStack 12200 s₀ = some st_12200 :=
  iter_add stepStack 12000 200 s₀ st_12000 st_12200 reach_12000 ck_12200
private theorem ck_12400 : iterGuardedStack stepStack 200 st_12200 = some st_12400 :=
  iter_step_eq 200 st_12200 st_12400 (by decide +kernel)
private theorem reach_12400 : iterGuardedStack stepStack 12400 s₀ = some st_12400 :=
  iter_add stepStack 12200 200 s₀ st_12200 st_12400 reach_12200 ck_12400
private theorem ck_12401 : iterGuardedStack stepStack 1 st_12400 = some st_12401 :=
  iter_step_eq 1 st_12400 st_12401 (by decide +kernel)
private theorem reach_12401 : iterGuardedStack stepStack 12401 s₀ = some st_12401 :=
  iter_add stepStack 12400 1 s₀ st_12400 st_12401 reach_12400 ck_12401

private def st_orbL_next : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 8), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], [(.R1, 9), (.RW, 0), (.R1, 5), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 1), (.R1, 2), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 0), (.R0, 5), (.RW, 0), (.R1, 14), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 14), (.RW, 0), (.R1, 2), (.R0, 5), (.RW, 1), (.R1, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R0, 2), (.RW, 1), (.R1, 8), (.R0, 2), (.RW, 1), (.R0, 2), (.RW, 0), (.R1, 2), (.RW, 0)]⟩
private def st_orbR_next : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L5, 4), (.L1, 8), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 3)], [(.R1, 5), (.RW, 2), (.R0, 8), (.RW, 0), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)]⟩

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have h1 := checkOrbitAt_exists stepStack s₀ 24
    (fun s => decide (12 ≤ guardedTotalBitLen specL specR s ∧ guardedTotalBitLen specL specR s ≤ 14 ∧ 2 ≤ s.L.length + s.R.length))
    (by decide +kernel)
  have h2 := checkOrbitAt_exists stepStack s₀ 100
    (fun s => decide (26 ≤ guardedTotalBitLen specL specR s))
    (by decide +kernel)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  rcases hp1 with ⟨h1a, h1b, h1c⟩
  exact ⟨24, 100, s1, s2, by decide, by decide, by decide, hs1, hs2, h1a, by omega, h1c⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.L.length ∧ 12 ≤ guardedStackBitLen specL s_nd1.L ∧ guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L) := by
  have h1 := checkOrbitAt_exists stepStack s₀ 24
    (fun s => decide (2 ≤ s.L.length ∧ 12 ≤ guardedStackBitLen specL s.L ∧ guardedStackBitLen specL s.L ≤ 13))
    (by decide +kernel)
  have h2 := checkOrbitAt_exists stepStack s₀ 100
    (fun s => decide (25 ≤ guardedStackBitLen specL s.L))
    (by decide +kernel)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  rcases hp1 with ⟨h1a, h1b, h1c⟩
  exact ⟨24, 100, s1, s2, by decide, by decide, by decide, hs1, hs2, h1a, h1b, by omega⟩

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L5, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  refine ⟨12401, st_12401, st_orbL_next, by decide, reach_12401,
    step_eq st_12401 st_orbL_next (by decide +kernel),
    3, [(.L1, 8), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 14), (.L5, 0), (.L1, 2), (.L5, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 2), (.L5, 0), (.L1, 2), (.L01, 0), (.L1, 0), (.L5, 0), (.L1, 3)], rfl, by decide, ⟨(.L5, 3), rfl⟩⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.RW, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  refine ⟨7505, st_7505, st_orbR_next, by decide, reach_7505,
    step_eq st_7505 st_orbR_next (by decide +kernel),
    4, [(.R1, 5), (.RW, 2), (.R0, 8), (.RW, 0), (.R1, 9), (.R0, 2), (.RW, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.RW, 0), (.R1, 10), (.R0, 2), (.RW, 0), (.R1, 2), (.R0, 14), (.RW, 0), (.R1, 2), (.R0, 8), (.RW, 0), (.R1, 2), (.RW, 0), (.R1, 17), (.R0, 2), (.RW, 0), (.R0, 0), (.R1, 6), (.R0, 2), (.RW, 0), (.R1, 8), (.R0, 8), (.RW, 0), (.R1, 11), (.RW, 0), (.R1, 2), (.R0, 11), (.RW, 0), (.R1, 8), (.R0, 5), (.RW, 0), (.R1, 2), (.RW, 0)], rfl, by decide, ⟨(.RW, 4), rfl⟩⟩

private theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mA =>
      rcases checkOrbitAt_exists stepStack s₀ 1 (fun s => s.mode == .mA) (by decide +kernel) with ⟨s, hs, hm⟩
      exact ⟨1, s, by decide, hs, beq_iff_eq.mp hm⟩
  | mB =>
      rcases checkOrbitAt_exists stepStack s₀ 3 (fun s => s.mode == .mB) (by decide +kernel) with ⟨s, hs, hm⟩
      exact ⟨3, s, by decide, hs, beq_iff_eq.mp hm⟩
  | mC =>
      rcases checkOrbitAt_exists stepStack s₀ 0 (fun s => s.mode == .mC) (by decide +kernel) with ⟨s, hs, hm⟩
      exact ⟨0, s, by decide, hs, beq_iff_eq.mp hm⟩
  | mD =>
      rcases checkOrbitAt_exists stepStack s₀ 10 (fun s => s.mode == .mD) (by decide +kernel) with ⟨s, hs, hm⟩
      exact ⟨10, s, by decide, hs, beq_iff_eq.mp hm⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L5, .RW,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    nd_truly_nowhere_dense,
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

end BusyBeaver.M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_HHH0LC
