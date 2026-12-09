/- 
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter

/-!
# Busy Beaver Machine `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 5, Stmt.write 0 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 5, 0 => none
  | 5, 1 => some (some 0, Stmt.write 0 Dir.right)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` (`1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`) — Official One-Sided Word-Stack Reduction

Standalone, self-contained pure-kernel `HasOneSidedWordStackReduction target_tm` (`Option B`)
for E1 Group 69 (`E1-149`), with ZERO dependency on `PriorGuarded` and ZERO `set_option`:
- **4 nullary control modes (`StackMode`, `4 ≤ 6`):** `mA` (`0`), `mB` (`1`),
  `mC` (`2`), `mD` (`3`), eliminating 2 raw TM states (`4` and `5`; `q_elim = 4`).
- **Nowhere-dense `R` alphabet (`TokR`, `3 ≤ 5`, `NoFactor [0, 0, 1]` on `.rightSide`):**
  `R1 = [1]`, `R01 = [0, 1]`, `R5 = [0, 1, 1, 1, 1, 1]`. All `stride = 1, offset = 1, base = []`.
- **Dense `L` alphabet (`TokL`, `3 ≤ 5`):**
  `L0 = [0]`, `L1 = [1]`, `LW = [0, 0, 1, 1, 1, 1]`. All `stride = 1, offset = 1, base = []`.
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47` on `.rightSide`):**
  every structural invariant is purely local (`winOkL`/`winOkR`/`tailOkL`/`tailOkR`).
- **Bilateral `PopsTop` multi-cell sweeps on the real blank-tape orbit:**
  - `orbit_word_sweep_L` (`tL = .LW`, `d = 4 ≥ 3`): `k_orbL = 3033`.
  - `orbit_word_sweep_R` (`tR = .R5`, `d = 4 ≥ 3`): `k_orbR = 3046`.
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
  | L0
  | L1
  | LW
  deriving DecidableEq, Repr

inductive TokR
  | R1
  | R01
  | R5
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L0, _), (.L0, _), _ => false
  | (.L1, _), (.L1, _), _ => false
  | (.LW, _), (.LW, _), _ => false
  | (.L0, (c₁, _)), (.L1, (c₂, _)), _ => decide (c₁.val = 0 ∨ c₂.val < 3)
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.L0, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R1, _), (.R1, _), _ => false
  | (.R01, _), (.R01, _), _ => false
  | (.R5, _), (.R5, _), _ => false
  | (.R01, _), (.R1, (c₂, _)), _ => decide (c₂.val < 3)
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | _ => true

def trivialDfaND : OneSidedWordStackDfa StackMode TokR TokL 0 where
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
  dfa := .rightSide trivialDfaND

-- ----- Isolated `stepStack` subtree (ZERO reference to `guardSpec` helpers) -----

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, xs => (.L1, n) :: xs

def pushLW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.LW, d) :: rest => (.LW, d + n + 1) :: rest
  | n + 1, xs => (.LW, n) :: xs

def pushL0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | _, [] => []
  | n + 1, (.L0, 0) :: (.L1, k + 3) :: tail =>
      let body := pushLW 1 (pushL1 k tail)
      match n with
      | 0 => body
      | m + 1 => (.L0, m) :: body
  | n + 1, (.L0, d) :: rest => (.L0, d + n + 1) :: rest
  | n + 1, (.LW, d) :: rest => (.L0, n) :: (.LW, d) :: rest
  | 1, (.L1, d) :: rest => (.L0, 0) :: (.L1, d) :: rest
  | n + 2, (.L1, k + 3) :: rest =>
      let body := pushLW 1 (pushL1 k rest)
      match n with
      | 0 => body
      | m + 1 => (.L0, m) :: body
  | n + 2, (.L1, d) :: rest => (.L0, n + 1) :: (.L1, d) :: rest

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, xs => (.R1, n) :: xs

def pushR5 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R5, d) :: rest => (.R5, d + n + 1) :: rest
  | n + 1, xs => (.R5, n) :: xs

def pushR01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R01, d) :: rest => (.R01, d + n + 1) :: rest
  | n + 1, (.R1, k + 3) :: rest =>
      let body := pushR5 1 (pushR1 k rest)
      match n with
      | 0 => body
      | m + 1 => (.R01, m) :: body
  | n + 1, xs => (.R01, n) :: xs

def pushR011 (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushR01 1 (pushR1 1 xs)

def pushR011Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | q + 1, xs => pushR011 (pushR011Rep q xs)

def pushR101 (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushR1 1 (pushR01 1 xs)

def pushR101Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | q + 1, xs => pushR101 (pushR101Rep q xs)

def pushL10_00_rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | m + 1, xs => pushL1 10 (pushL0 2 (pushL10_00_rep m xs))

def pushR101111_rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, xs => pushR1 1 (pushR5 k (pushR01 1 (pushR1 3 xs)))

def consL1Rem (rem : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match rem with
  | 0 => rest
  | r + 1 => (.L1, r) :: rest

def decTail {Tok : Type*} (t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) : List (Tok × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mA =>
      match s.R with
      | [] => some ⟨.mB, pushL1 1 s.L, []⟩
      | (.R1, d) :: restN => some ⟨.mA, pushL1 (d + 1) s.L, restN⟩
      | (.R01, 0) :: restN => some ⟨.mB, pushL1 1 (pushL0 1 s.L), restN⟩
      | (.R01, d + 1) :: restN =>
          let tail := decTail .R01 d restN
          match s.L with
          | [] => some ⟨.mC, [], pushR1 5 tail⟩
          | _ :: _ => some ⟨.mC, pushL1 1 (pushL0 1 s.L), pushR1 2 tail⟩
      | (.R5, d) :: restN =>
          let k := d + 1
          let half := k / 2
          if k % 2 == 0 then
            some ⟨.mA, pushL10_00_rep half s.L, restN⟩
          else
            some ⟨.mB, pushL1 1 (pushL0 5 (pushL10_00_rep half s.L)), restN⟩
  | .mB =>
      match s.R with
      | [] => some ⟨.mC, s.L, [(.R1, 0)]⟩
      | (.R01, d) :: restN =>
          some ⟨.mC, s.L, pushR1 2 (decTail .R01 d restN)⟩
      | (.R5, d) :: restN =>
          some ⟨.mC, s.L, pushR1 6 (decTail .R5 d restN)⟩
      | (.R1, d) :: restN =>
          match s.L with
          | [] => none
          | (.L0, _) :: _ => none
          | (.LW, _) :: _ => none
          | (.L1, 0) :: restD =>
              some ⟨.mB, pushL1 1 (pushL0 (d + 1) restD), restN⟩
          | (.L1, k + 1) :: restD =>
              some ⟨.mB, pushL1 1 (pushL0 (d + 1) ((.L1, k) :: restD)), restN⟩
  | .mC =>
      match s.L with
      | [] => some ⟨.mA, [(.L1, 0)], s.R⟩
      | (.L0, d) :: restD =>
          some ⟨.mA, pushL1 1 (decTail .L0 d restD), s.R⟩
      | (.LW, d) :: restD =>
          some ⟨.mA, pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d restD))), s.R⟩
      | (.L1, 0) :: restD => some ⟨.mD, restD, pushR1 1 s.R⟩
      | (.L1, 1) :: restD => some ⟨.mD, (.L1, 0) :: restD, pushR1 1 s.R⟩
      | (.L1, d + 2) :: restD =>
          let q := (d + 3) / 3
          let rem := (d + 3) % 3
          some ⟨.mC, consL1Rem rem restD, pushR011Rep q s.R⟩
  | .mD =>
      match s.L with
      | [] => some ⟨.mA, [(.L1, 0)], pushR1 2 s.R⟩
      | (.LW, d) :: restD =>
          some ⟨.mD, restD, pushR101111_rep (d + 1) s.R⟩
      | (.L1, d + 2) :: restD =>
          let q := (d + 3) / 3
          let rem := (d + 3) % 3
          some ⟨.mD, consL1Rem rem restD, pushR101Rep q s.R⟩
      | (.L1, 0) :: [] => some ⟨.mA, [(.L1, 0)], pushR1 2 s.R⟩
      | (.L1, 0) :: (.LW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 5 (decTail .LW d₂ rest₂), pushR1 2 s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, k₁) :: rest₃ =>
          some ⟨.mD, consL1Rem (k₁ % 3) rest₃, pushR101Rep (k₁ / 3) (pushR1 3 s.R)⟩
      | (.L1, 0) :: (.L0, 0) :: (.LW, d₃) :: rest₃ =>
          some ⟨.mA, pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d₃ rest₃))), pushR1 2 s.R⟩
      | (.L1, 0) :: (.L0, e + 1) :: rest₂ =>
          some ⟨.mA, pushL1 1 (decTail .L0 e rest₂), pushR1 2 s.R⟩
      | (.L1, 0) :: _ => none
      | (.L1, 1) :: [] => some ⟨.mA, [(.L1, 0)], pushR01 1 s.R⟩
      | (.L1, 1) :: (.L0, e) :: rest₂ =>
          some ⟨.mA, pushL1 1 (decTail .L0 e rest₂), pushR01 1 s.R⟩
      | (.L1, 1) :: (.LW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d₂ rest₂))), pushR01 1 s.R⟩
      | (.L1, 1) :: _ => none
      | (.L0, d + 2) :: restD =>
          some ⟨.mA, pushL1 1 (decTail .L0 d restD), pushR1 2 s.R⟩
      | (.L0, 1) :: (.L1, k₁) :: rest₂ =>
          some ⟨.mD, consL1Rem (k₁ % 3) rest₂, pushR101Rep (k₁ / 3) (pushR1 3 s.R)⟩
      | (.L0, 1) :: (.LW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d₂ rest₂))), pushR1 2 s.R⟩
      | (.L0, 0) :: (.L1, 0) :: _ => none
      | (.L0, 0) :: (.L1, k₁ + 1) :: rest₂ =>
          some ⟨.mB, pushL1 1 (pushL0 1 (decTail .L1 k₁ rest₂)), pushR1 1 s.R⟩
      | (.L0, 0) :: (.LW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 5 (decTail .LW d₂ rest₂), pushR1 2 s.R⟩
      | (.L0, _) :: _ => none

-- ----- Stack Specifications, Evaluator & Membership Predicate -----

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .LW => [0, 0, 1, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R1 => [1]
    | .R01 => [0, 1]
    | .R5 => [0, 1, 1, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def modeIsRight : StackMode → Bool
  | .mA => true
  | .mB => true
  | .mC => false
  | .mD => false

def modePfxL (_ : StackMode) : List (Fin 2) := []
def modePfxR (_ : StackMode) : List (Fin 2) := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mA => (l) {{(0 : Fin 6)}}> (r)
  | .mB => (l) {{(1 : Fin 6)}}> (r)
  | .mC => (l) <{{(2 : Fin 6)}} (r)
  | .mD => (l) <{{(3 : Fin 6)}} (r)

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mB, [(.L1, 0)], []⟩

-- ============================================================================
-- Section 2: `evalOneSidedValid` Equivalence, Tape & Bit-Length Algebra
-- ============================================================================

private def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.LW, _)] => true
  | (.L0, d₁) :: (.L1, d₂) :: rest =>
      decide (d₁ = 0 ∨ d₂ < 3) && validL ((.L1, d₂) :: rest)
  | (t₁, _) :: (t₂, d₂) :: rest =>
      decide (t₁ ≠ t₂) && validL ((t₂, d₂) :: rest)

private def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [_] => true
  | (.R01, _) :: (.R1, d₂) :: rest =>
      decide (d₂ < 3) && validR ((.R1, d₂) :: rest)
  | (t₁, _) :: (t₂, d₂) :: rest =>
      decide (t₁ ≠ t₂) && validR ((t₂, d₂) :: rest)

private theorem min4_eq_zero (d : ℕ) : min d 4 = 0 ↔ d = 0 := by
  simp only [Nat.min_def]
  split <;> omega

private theorem min4_lt_three (d : ℕ) : min d 4 < 3 ↔ d < 3 := by
  simp only [Nat.min_def]
  split <;> omega

private theorem winOkL_pair (t₁ t₂ : TokL) (d₁ d₂ : ℕ) (o : Option (TokL × WordStackCountTag)) :
    winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) o =
      match t₁, t₂ with
      | .L0, .L1 => decide (d₁ = 0 ∨ d₂ < 3)
      | _, _ => decide (t₁ ≠ t₂) := by
  cases t₁ <;> cases t₂
  · rfl
  · refine Bool.eq_iff_iff.mpr ?_
    simp only [winOkL, tagWordStackCount, decide_eq_true_eq, min4_eq_zero, min4_lt_three]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem winOkR_pair (t₁ t₂ : TokR) (d₁ d₂ : ℕ) (o : Option (TokR × WordStackCountTag)) :
    winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) o =
      match t₁, t₂ with
      | .R01, .R1 => decide (d₂ < 3)
      | _, _ => decide (t₁ ≠ t₂) := by
  cases t₁ <;> cases t₂
  · rfl
  · rfl
  · rfl
  · refine Bool.eq_iff_iff.mpr ?_
    simp only [winOkR, tagWordStackCount, decide_eq_true_eq, min4_lt_three]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem checkTailR_true : ∀ xs : List (TokR × ℕ),
    checkWordStackTail tailOkR xs = true
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => checkTailR_true (y :: rest)

private theorem tailOkL_eq_validL (t : TokL) (d : ℕ) :
    tailOkL (t, tagWordStackCount d) = validL [(t, d)] := by
  cases t <;> rfl

private theorem validL_iff_win_tail : ∀ xs : List (TokL × ℕ),
    validL xs = true ↔
      checkWordStackWindows winOkL xs = true ∧ checkWordStackTail tailOkL xs = true
  | [] => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | [(t, d)] => by
      simp only [checkWordStackWindows, checkWordStackTail, tailOkL_eq_validL, true_and]
  | [(t₁, d₁), (t₂, d₂)] => by
      have hw := winOkL_pair t₁ t₂ d₁ d₂ none
      simp only [checkWordStackWindows, checkWordStackTail, hw, tailOkL_eq_validL]
      cases t₁ <;> cases t₂ <;> simp only [validL, Bool.and_eq_true]
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := validL_iff_win_tail ((t₂, d₂) :: (t₃, d₃) :: rest)
      have hw := winOkL_pair t₁ t₂ d₁ d₂ (some (t₃, tagWordStackCount d₃))
      have hwin : checkWordStackWindows winOkL ((t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest) =
          (winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) (some (t₃, tagWordStackCount d₃)) &&
            checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) := rfl
      have htail : checkWordStackTail tailOkL ((t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest) =
          checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest) := rfl
      rw [hwin, htail, hw]
      cases t₁ <;> cases t₂
      · change (decide (TokL.L0 ≠ TokL.L0) && validL ((.L0, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (d₁ = 0 ∨ d₂ < 3) && validL ((.L1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokL.L0 ≠ TokL.LW) && validL ((.LW, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokL.L1 ≠ TokL.L0) && validL ((.L0, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokL.L1 ≠ TokL.L1) && validL ((.L1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokL.L1 ≠ TokL.LW) && validL ((.LW, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokL.LW ≠ TokL.L0) && validL ((.L0, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokL.LW ≠ TokL.L1) && validL ((.L1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]
      · change (decide (TokL.LW ≠ TokL.LW) && validL ((.LW, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih, and_assoc]

private theorem validR_iff_win : ∀ xs : List (TokR × ℕ),
    validR xs = true ↔ checkWordStackWindows winOkR xs = true
  | [] => Iff.rfl
  | [(_, _)] => Iff.rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      have hw := winOkR_pair t₁ t₂ d₁ d₂ none
      simp only [checkWordStackWindows, hw]
      cases t₁ <;> cases t₂ <;> simp only [validR, Bool.and_true]
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := validR_iff_win ((t₂, d₂) :: (t₃, d₃) :: rest)
      have hw := winOkR_pair t₁ t₂ d₁ d₂ (some (t₃, tagWordStackCount d₃))
      have hwin : checkWordStackWindows winOkR ((t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest) =
          (winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) (some (t₃, tagWordStackCount d₃)) &&
            checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) := rfl
      rw [hwin, hw]
      cases t₁ <;> cases t₂
      · change (decide (TokR.R1 ≠ TokR.R1) && validR ((.R1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokR.R1 ≠ TokR.R01) && validR ((.R01, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokR.R1 ≠ TokR.R5) && validR ((.R5, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (d₂ < 3) && validR ((.R1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokR.R01 ≠ TokR.R01) && validR ((.R01, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokR.R01 ≠ TokR.R5) && validR ((.R5, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokR.R5 ≠ TokR.R1) && validR ((.R1, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokR.R5 ≠ TokR.R01) && validR ((.R01, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]
      · change (decide (TokR.R5 ≠ TokR.R5) && validR ((.R5, d₂) :: (t₃, d₃) :: rest)) = true ↔ _
        simp only [Bool.and_eq_true, ih]

private theorem evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔ validL s.L = true ∧ validR s.R = true := by
  rw [OneSidedWordStack.evalOneSidedValid_iff_parts]
  simp only [guardSpec, evalOneSidedDfa, trivialDfaND, ite_true, true_and, and_true]
  constructor
  · rintro ⟨hwL, hwR, htL, htR⟩
    exact ⟨(validL_iff_win_tail s.L).mpr ⟨hwL, htL⟩, (validR_iff_win s.R).mpr hwR⟩
  · rintro ⟨hL, hR⟩
    rcases (validL_iff_win_tail s.L).mp hL with ⟨hwL, htL⟩
    exact ⟨hwL, (validR_iff_win s.R).mp hR, htL, checkTailR_true s.R⟩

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

private theorem validL_ne_head {t₁ t₂ : TokL} {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  cases t₁ <;> cases t₂ <;> simp [validL] at h ⊢

private theorem validR_ne_head {t₁ t₂ : TokR} {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t₁, d₁) :: (t₂, d₂) :: rest) = true) : t₁ ≠ t₂ := by
  cases t₁ <;> cases t₂ <;> simp [validR] at h ⊢

private theorem validL_D0_D1_bound {d₁ d₂ : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((.L0, d₁) :: (.L1, d₂) :: rest) = true) : d₁ = 0 ∨ d₂ < 3 := by
  simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem validR_N01_N1_bound {d₁ d₂ : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((.R01, d₁) :: (.R1, d₂) :: rest) = true) : d₂ < 3 := by
  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem validL_dec {t : TokL} {d : ℕ} {rest : List (TokL × ℕ)}
    (h : validL ((t, d + 1) :: rest) = true) : validL ((t, d) :: rest) = true := by
  cases rest with
  | nil => cases t <;> exact h
  | cons b rs =>
      rcases b with ⟨t₂, d₂⟩
      cases t <;> cases t₂
      · exact h
      · simp only [validL, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨Or.inr (by omega), h.2⟩
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h

private theorem validR_dec {t : TokR} {d : ℕ} {rest : List (TokR × ℕ)}
    (h : validR ((t, d + 1) :: rest) = true) : validR ((t, d) :: rest) = true := by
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
private theorem encL_nil : encGuardedHalf specL [] = default := rfl
private theorem encR_nil : encGuardedHalf specR [] = default := rfl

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

private theorem encL_L0 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: xs) =
      (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  simp only [encGuardedHalf, specL, Nat.one_mul]

private theorem encL_L1 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: xs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  simp only [encGuardedHalf, specL, Nat.one_mul]

private theorem encL_LW (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, d) :: xs) =
      (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  simp only [encGuardedHalf, specL, Nat.one_mul]

private theorem encR_R1 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: xs) =
      (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  simp only [encGuardedHalf, specR, Nat.one_mul]

private theorem encR_R01 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R01, d) :: xs) =
      (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  simp only [encGuardedHalf, specR, Nat.one_mul]

private theorem encR_R5 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R5, d) :: xs) =
      (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  simp only [encGuardedHalf, specR, Nat.one_mul]

private theorem frameLenL_L0 (d : ℕ) : guardedFrameBitLen specL (.L0, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem frameLenL_L1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem frameLenL_LW (d : ℕ) : guardedFrameBitLen specL (.LW, d) = 6 * (d + 1) := by
  change 6 * (1 * d + 1) = 6 * (d + 1); omega
private theorem frameLenR_R1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem frameLenR_R01 (d : ℕ) : guardedFrameBitLen specR (.R01, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega
private theorem frameLenR_R5 (d : ℕ) : guardedFrameBitLen specR (.R5, d) = 6 * (d + 1) := by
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

-- ----- Dense side `L` push helpers -----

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
          | L0 =>
              simp only [pushL1, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | LW =>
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
          | L0 => simp only [pushL1, encL_L1]
          | LW => simp only [pushL1, encL_L1]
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
          | L0 => simp only [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]
          | LW => simp only [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]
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
          | L0 =>
              exact Or.inl ⟨[], [(.L1, n)], (.L0, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl⟩
          | LW =>
              exact Or.inl ⟨[], [(.L1, n)], (.LW, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl⟩
          | L1 =>
              exact Or.inr ⟨[], [], .L1, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem validL_pushLW (n : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushLW n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              simp only [pushLW, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | L1 =>
              simp only [pushLW, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | LW =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simpa only [pushLW, validL] using h

private theorem enc_pushLW (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushLW n xs) =
      (([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushLW, encL_LW]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 => simp only [pushLW, encL_LW]
          | L1 => simp only [pushLW, encL_LW]
          | LW =>
              simp only [pushLW, encL_LW]
              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d + 1) = d + n + 1 + 1 by omega]

private theorem bitlen_pushLW (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushLW n xs) = 6 * n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp only [pushLW, Nat.mul_zero, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => simp only [pushLW, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 => simp only [pushLW, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW]
          | L1 => simp only [pushLW, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW]
          | LW => simp only [pushLW, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW]; omega

private theorem halfUpdate_pushLW (n : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushLW n xs) 0 (6 * n) false := by
  cases n with
  | zero => exact hu_refl specL xs
  | succ n =>
      cases xs with
      | nil =>
          exact Or.inl ⟨[], [(.LW, n)], [], rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW, Nat.add_zero], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              exact Or.inl ⟨[], [(.LW, n)], (.L0, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW, Nat.add_zero], rfl⟩
          | L1 =>
              exact Or.inl ⟨[], [(.LW, n)], (.L1, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW, Nat.add_zero], rfl⟩
          | LW =>
              exact Or.inr ⟨[], [], .LW, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem pushLW_head_is_LW (n : ℕ) (xs : List (TokL × ℕ)) :
    ∃ d rest, pushLW (n + 1) xs = (.LW, d) :: rest := by
  cases xs with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 => exact ⟨n, (.L0, d) :: rest, rfl⟩
      | L1 => exact ⟨n, (.L1, d) :: rest, rfl⟩
      | LW => exact ⟨d + n + 1, rest, rfl⟩

private theorem validL_cons_L0_before_body (n : ℕ) {body : List (TokL × ℕ)}
    (hb : validL body = true) (hhead : ∃ d rest, body = (.LW, d) :: rest) :
    validL (match n with | 0 => body | m + 1 => (.L0, m) :: body) = true := by
  cases n with
  | zero => exact hb
  | succ m =>
      rcases hhead with ⟨d, rest, rfl⟩
      simp only [validL, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, hb⟩

private theorem enc_cons_L0_before_body (n : ℕ) (body : List (TokL × ℕ)) :
    encGuardedHalf specL (match n with | 0 => body | m + 1 => (.L0, m) :: body) =
      (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specL body := by
  cases n with
  | zero => rfl
  | succ m => simp only [encL_L0]

private theorem bitlen_cons_L0_before_body (n : ℕ) (body : List (TokL × ℕ)) :
    guardedStackBitLen specL (match n with | 0 => body | m + 1 => (.L0, m) :: body) =
      n + guardedStackBitLen specL body := by
  cases n with
  | zero => simp only [Nat.zero_add]
  | succ m => simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]

private theorem validL_pushL0 (n : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL0 n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              cases rest with
              | nil => simp only [validL] at h; cases h
              | cons r₂ tail =>
                  rcases r₂ with ⟨t₂, k₂⟩
                  cases t₂ with
                  | L0 => exfalso; exact validL_ne_head h rfl
                  | LW =>
                      cases d <;> simpa only [pushL0, validL] using h
                  | L1 =>
                      cases d with
                      | zero =>
                          match k₂ with
                          | 0 | 1 | 2 =>
                              simp only [pushL0, validL, Bool.and_eq_true, decide_eq_true_eq]
                              exact ⟨Or.inr (by omega), validL_tail h⟩
                          | k + 3 =>
                              simp only [pushL0]
                              exact validL_cons_L0_before_body n
                                (validL_pushLW 1 (validL_pushL1 k (validL_tail (validL_tail h))))
                                (pushLW_head_is_LW 0 _)
                      | succ d' =>
                          have hbd := validL_D0_D1_bound h
                          have hk3 : k₂ < 3 := by omega
                          simp only [pushL0, validL, Bool.and_eq_true, decide_eq_true_eq]
                          exact ⟨Or.inr hk3, validL_tail h⟩
          | LW =>
              simp only [pushL0, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | L1 =>
              cases n with
              | zero =>
                  simp only [pushL0, validL, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨Or.inl trivial, h⟩
              | succ n' =>
                  match d with
                  | 0 | 1 | 2 =>
                      simp only [pushL0, validL, Bool.and_eq_true, decide_eq_true_eq]
                      exact ⟨Or.inr (by omega), h⟩
                  | k + 3 =>
                      simp only [pushL0]
                      exact validL_cons_L0_before_body n'
                        (validL_pushLW 1 (validL_pushL1 k (validL_tail h)))
                        (pushLW_head_is_LW 0 _)

private theorem enc_pushL0 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL0 n xs) =
      (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushL0, encL_nil, zeros_pow_default_lb]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              cases d with
              | zero =>
                  cases rest with
                  | nil =>
                      simp only [pushL0, encL_L0]
                      rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + 1 = 0 + n + 1 + 1 by omega]
                  | cons r₂ tail =>
                      rcases r₂ with ⟨t₂, k₂⟩
                      cases t₂ with
                      | L0 =>
                          simp only [pushL0]
                          rw [encL_L0 (0 + n + 1), encL_L0 0, ← append_assoc_lb, ← list_pow_add,
                            show (n + 1) + (0 + 1) = 0 + n + 1 + 1 by omega]
                      | LW =>
                          simp only [pushL0, encL_L0]
                          rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + 1 = 0 + n + 1 + 1 by omega]
                      | L1 =>
                          match k₂ with
                          | 0 | 1 | 2 =>
                              simp only [pushL0, encL_L0]
                              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + 1 = 0 + n + 1 + 1 by omega]
                          | k + 3 =>
                              simp only [pushL0, enc_cons_L0_before_body, enc_pushLW, enc_pushL1,
                                encL_L0, encL_L1, list_pow_one]
                              rw [show k + 3 + 1 = 4 + k by omega, list_pow_add ([1] : List (Fin 2)) 4 k,
                                ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb,
                                ← list_pow_add, show (n + 1) + (0 + 1) = n + 2 by omega,
                                list_pow_add ([0] : List (Fin 2)) n 2]
                              simp only [List.append_assoc]; rfl
              | succ d' =>
                  simp only [pushL0, encL_L0]
                  rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d' + 1 + 1) = d' + 1 + n + 1 + 1 by omega]
          | LW => simp only [pushL0, encL_L0]
          | L1 =>
              cases n with
              | zero => simp only [pushL0, encL_L0]
              | succ n' =>
                  match d with
                  | 0 | 1 | 2 => simp only [pushL0, encL_L0]
                  | k + 3 =>
                      simp only [pushL0, enc_cons_L0_before_body, enc_pushLW, enc_pushL1,
                        encL_L1, list_pow_one]
                      rw [show k + 3 + 1 = 4 + k by omega, list_pow_add ([1] : List (Fin 2)) 4 k,
                        list_pow_add ([0] : List (Fin 2)) n' 2,
                        ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb]
                      simp only [List.append_assoc]; rfl

private theorem bitlen_pushL0_ne_nil (n : ℕ) {xs : List (TokL × ℕ)} (hne : xs ≠ []) :
    guardedStackBitLen specL (pushL0 n xs) = n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp only [pushL0, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => exact absurd rfl hne
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              cases d with
              | zero =>
                  cases rest with
                  | nil => simp only [pushL0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]; omega
                  | cons r₂ tail =>
                      rcases r₂ with ⟨t₂, k₂⟩
                      cases t₂ with
                      | L0 => simp only [pushL0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]; omega
                      | LW => simp only [pushL0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]; omega
                      | L1 =>
                          match k₂ with
                          | 0 | 1 | 2 => simp only [pushL0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]; omega
                          | k + 3 =>
                              simp only [pushL0, bitlen_cons_L0_before_body, bitlen_pushLW, bitlen_pushL1,
                                guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, frameLenL_L1]
                              omega
              | succ d' => simp only [pushL0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]; omega
          | LW => simp only [pushL0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]
          | L1 =>
              cases n with
              | zero => simp only [pushL0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]
              | succ n' =>
                  match d with
                  | 0 | 1 | 2 => simp only [pushL0, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]
                  | k + 3 =>
                      simp only [pushL0, bitlen_cons_L0_before_body, bitlen_pushLW, bitlen_pushL1,
                        guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]
                      omega

private theorem hu_cons_L0_body (n : ℕ) (body : List (TokL × ℕ))
    {xs : List (TokL × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate specL xs body rd wr p) :
    HalfUpdate specL xs (match n with | 0 => body | m + 1 => (.L0, m) :: body) rd (n + wr) p := by
  cases n with
  | zero => simpa only [Nat.zero_add] using h
  | succ m =>
      have h' := hu_prepend_v specL [(.L0, m)] h
      simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero] using h'

private theorem pushL0_not_head_L1 (n : ℕ) (xs : List (TokL × ℕ)) :
    ∀ k r, pushL0 (n + 1) xs ≠ (.L1, k) :: r := by
  intro k r h
  cases xs with
  | nil => simp only [pushL0] at h; cases h
  | cons a rest =>
      rcases a with ⟨t, d⟩
      cases t with
      | L0 =>
          cases d with
          | zero =>
              cases rest with
              | nil => simp only [pushL0] at h; cases h
              | cons a₂ tail =>
                  rcases a₂ with ⟨t₂, k₂⟩
                  cases t₂ with
                  | L0 => simp only [pushL0] at h; cases h
                  | LW => simp only [pushL0] at h; cases h
                  | L1 =>
                      match k₂ with
                      | 0 | 1 | 2 => simp only [pushL0] at h; cases h
                      | j + 3 =>
                          simp only [pushL0] at h
                          cases n with
                          | zero =>
                              rcases pushLW_head_is_LW 0 (pushL1 j tail) with ⟨dw, rw', hdw⟩
                              rw [hdw] at h; cases h
                          | succ m => cases h
          | succ d' => simp only [pushL0] at h; cases h
      | LW => simp only [pushL0] at h; cases h
      | L1 =>
          cases n with
          | zero => simp only [pushL0] at h; cases h
          | succ n' =>
              match d with
              | 0 | 1 | 2 => simp only [pushL0] at h; cases h
              | j + 3 =>
                  simp only [pushL0] at h
                  cases n' with
                  | zero =>
                      rcases pushLW_head_is_LW 0 (pushL1 j rest) with ⟨dw, rw', hdw⟩
                      rw [hdw] at h; cases h
                  | succ m => cases h

private theorem halfUpdate_pushL0 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ n + 5 ∧
      HalfUpdate specL xs (pushL0 n xs) rd wr peel ∧
      (peel = true → 1 ≤ n ∧ xs ≠ []) := by
  cases n with
  | zero => exact ⟨0, 0, false, by omega, by omega, hu_refl specL xs, by simp⟩
  | succ n =>
      cases xs with
      | nil => exact ⟨0, 0, false, by omega, by omega, hu_refl specL [], by simp⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 =>
              cases d with
              | zero =>
                  cases rest with
                  | nil => simp only [validL] at hv; cases hv
                  | cons r₂ tail =>
                      rcases r₂ with ⟨t₂, k₂⟩
                      cases t₂ with
                      | L0 => exfalso; exact validL_ne_head hv rfl
                      | LW =>
                          refine ⟨0, n + 1, false, by omega, by omega,
                            Or.inr ⟨[], [], .L0, 0, 0 + n + 1, (.LW, k₂) :: tail, rfl, rfl, by decide,
                              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                              by symm; simp only [decide_eq_false_iff_not]; omega⟩, by simp⟩
                      | L1 =>
                          match k₂ with
                          | 0 | 1 | 2 =>
                              refine ⟨0, n + 1, false, by omega, by omega,
                                Or.inr ⟨[], [], .L0, 0, 0 + n + 1, (.L1, _) :: tail, rfl, rfl, by decide,
                                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                                  by symm; simp only [decide_eq_false_iff_not]; omega⟩, by simp⟩
                          | 3 =>
                              have hbody : HalfUpdate specL ((.L0, 0) :: (.L1, 3) :: tail)
                                  (pushLW 1 tail) 5 6 false := by
                                have h1 := hu_prepend_u specL [(.L0, 0), (.L1, 3)] (halfUpdate_pushLW 1 tail)
                                simpa only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                  frameLenL_L0, frameLenL_L1, Nat.add_zero] using h1
                              refine ⟨5, n + 6, false, by omega, by omega, ?_, by simp⟩
                              simp only [pushL0, pushL1]
                              exact hu_cons_L0_body n (pushLW 1 tail) hbody
                          | k + 4 =>
                              have hno : ∀ k' r', tail ≠ (.L1, k') :: r' := by
                                intro k' r' heq; subst heq; exact validL_ne_head (validL_tail hv) rfl
                              have hpush1 : pushL1 (k + 1) tail = (.L1, k) :: tail := by
                                cases tail with
                                | nil => rfl
                                | cons a as =>
                                    rcases a with ⟨ta, da⟩
                                    cases ta with
                                    | L1 => exact absurd rfl (hno da as)
                                    | L0 => rfl
                                    | LW => rfl
                              have hbody : HalfUpdate specL ((.L0, 0) :: (.L1, k + 4) :: tail)
                                  ((.LW, 0) :: (.L1, k) :: tail) 5 6 true :=
                                Or.inr ⟨[(.L0, 0)], [(.LW, 0)], .L1, k + 4, k, tail, rfl, rfl, by decide,
                                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                    List.length_cons, List.length_nil]; omega,
                                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                    List.length_cons, List.length_nil]; omega,
                                  by symm; simp only [decide_eq_true_eq]; omega⟩
                              refine ⟨5, n + 6, true, by omega, by omega, ?_, fun _ => ⟨by omega, by simp⟩⟩
                              simp only [pushL0]; rw [hpush1]; simp only [pushLW]
                              exact hu_cons_L0_body n ((.LW, 0) :: (.L1, k) :: tail) hbody
              | succ d' =>
                  refine ⟨0, n + 1, false, by omega, by omega,
                    Or.inr ⟨[], [], .L0, d' + 1, d' + 1 + n + 1, rest, rfl, rfl, by decide,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                      by symm; simp only [decide_eq_false_iff_not]; omega⟩, by simp⟩
          | LW =>
              refine ⟨0, n + 1, false, by omega, by omega,
                Or.inl ⟨[], [(.L0, n)], (.LW, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero], rfl⟩, by simp⟩
          | L1 =>
              cases n with
              | zero =>
                  refine ⟨0, 1, false, by omega, by omega,
                    Or.inl ⟨[], [(.L0, 0)], (.L1, d) :: rest, rfl, rfl, rfl,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero], rfl⟩, by simp⟩
              | succ n' =>
                  match d with
                  | 0 | 1 | 2 =>
                      refine ⟨0, n' + 2, false, by omega, by omega,
                        Or.inl ⟨[], [(.L0, n' + 1)], (.L1, _) :: rest, rfl, rfl, rfl,
                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero], rfl⟩, by simp⟩
                  | 3 =>
                      have hbody : HalfUpdate specL ((.L1, 3) :: rest) (pushLW 1 rest) 4 6 false := by
                        have h1 := hu_prepend_u specL [(.L1, 3)] (halfUpdate_pushLW 1 rest)
                        simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using h1
                      refine ⟨4, n' + 6, false, by omega, by omega, ?_, by simp⟩
                      simp only [pushL0, pushL1]
                      exact hu_cons_L0_body n' (pushLW 1 rest) hbody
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
                            | L0 => rfl
                            | LW => rfl
                      have hbody : HalfUpdate specL ((.L1, k + 4) :: rest)
                          ((.LW, 0) :: (.L1, k) :: rest) 4 6 true :=
                        Or.inr ⟨[], [(.LW, 0)], .L1, k + 4, k, rest, rfl, rfl, by decide,
                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                            List.length_cons, List.length_nil]; omega,
                          by symm; simp only [decide_eq_true_eq]; omega⟩
                      refine ⟨4, n' + 6, true, by omega, by omega, ?_, fun _ => ⟨by omega, by simp⟩⟩
                      simp only [pushL0]; rw [hpush1]; simp only [pushLW]
                      exact hu_cons_L0_body n' ((.LW, 0) :: (.L1, k) :: rest) hbody

private theorem pushL1_pushL0_eq (a b : ℕ) (xs : List (TokL × ℕ)) :
    pushL1 (a + 1) (pushL0 (b + 1) xs) = (.L1, a) :: pushL0 (b + 1) xs := by
  have hno := pushL0_not_head_L1 b xs
  cases h : pushL0 (b + 1) xs with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | L1 => exact absurd h (hno d rest)
      | L0 => rfl
      | LW => rfl

private theorem halfUpdate_pushL1_pushL0 (a b : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ a + 1 + (b + 1) + 5 ∧
      HalfUpdate specL xs (pushL1 (a + 1) (pushL0 (b + 1) xs)) rd wr peel ∧
      (peel = true → xs ≠ []) := by
  rcases halfUpdate_pushL0 (b + 1) hv with ⟨rd, wr, peel, hrd, hwr, hu, hpeel⟩
  rw [pushL1_pushL0_eq]
  have hu' := hu_prepend_v specL [(.L1, a)] hu
  refine ⟨rd, a + 1 + wr, peel, hrd, by omega, ?_, fun hp => (hpeel hp).2⟩
  simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using hu'

private theorem validL_pushL10_00_rep (m : ℕ) {xs : List (TokL × ℕ)} (h : validL xs = true) :
    validL (pushL10_00_rep m xs) = true := by
  induction m with
  | zero => exact h
  | succ m ih => exact validL_pushL1 10 (validL_pushL0 2 ih)

private theorem enc_pushL10_00_rep (m : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL10_00_rep m xs) =
      (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ m) +> encGuardedHalf specL xs := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [pushL10_00_rep, enc_pushL1, enc_pushL0, ih]
      rw [list_pow_succ_left, append_assoc_lb, ← append_assoc_lb]
      rfl

private def repLW1 : ℕ → List (TokL × ℕ)
  | 0 => []
  | m + 1 => (.LW, 0) :: (.L1, 5) :: repLW1 m

private theorem bitlen_repLW1 (m : ℕ) :
    guardedStackBitLen specL (repLW1 m) = 12 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [repLW1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW, frameLenL_L1, ih]
      omega

private theorem pushL1_repLW1_pushL0 (a m : ℕ) (xs : List (TokL × ℕ)) :
    pushL1 (a + 1) (repLW1 m ++ pushL0 2 xs) = (.L1, a) :: (repLW1 m ++ pushL0 2 xs) := by
  cases m with
  | zero => exact pushL1_pushL0_eq a 1 xs
  | succ _ => rfl

private theorem pushL10_00_rep_closed (m : ℕ) (xs : List (TokL × ℕ)) :
    pushL10_00_rep (m + 1) xs = (.L1, 9) :: (repLW1 m ++ pushL0 2 xs) := by
  induction m with
  | zero =>
      simp only [pushL10_00_rep, repLW1, List.nil_append]
      exact pushL1_pushL0_eq 9 1 xs
  | succ m ih =>
      change pushL1 10 (pushL0 2 (pushL10_00_rep (m + 1) xs)) = _
      rw [ih]
      change pushL1 10 (pushLW 1 (pushL1 6 (repLW1 m ++ pushL0 2 xs))) = _
      rw [pushL1_repLW1_pushL0 5 m xs]
      rfl

private theorem halfUpdate_pushL10_00_rep (m : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ 12 * (m + 1) + 5 ∧
      HalfUpdate specL xs (pushL10_00_rep (m + 1) xs) rd wr peel ∧
      (peel = true → xs ≠ []) := by
  rcases halfUpdate_pushL0 2 hv with ⟨rd, wr, peel, hrd, hwr, hu, hpeel⟩
  rw [pushL10_00_rep_closed]
  have hu' := hu_prepend_v specL ((.L1, 9) :: repLW1 m) hu
  refine ⟨rd, 10 + 12 * m + wr, peel, hrd, by omega, ?_, fun hp => (hpeel hp).2⟩
  simpa only [List.cons_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, bitlen_repLW1] using hu'

private theorem bitlen_pushL10_00_rep_ne_nil (m : ℕ) {xs : List (TokL × ℕ)} (hne : xs ≠ []) :
    guardedStackBitLen specL (pushL10_00_rep m xs) = 12 * m + guardedStackBitLen specL xs := by
  cases m with
  | zero => simp only [pushL10_00_rep, Nat.mul_zero, Nat.zero_add]
  | succ m =>
      rw [pushL10_00_rep_closed]
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, stackLen_append, bitlen_repLW1,
        bitlen_pushL0_ne_nil 2 hne]
      omega

private theorem halfUpdate_pushL10_00_rep_odd (m : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ 12 * m + 11 ∧
      HalfUpdate specL xs (pushL1 1 (pushL0 5 (pushL10_00_rep m xs))) rd wr peel ∧
      (peel = true → xs ≠ []) := by
  cases m with
  | zero =>
      rcases halfUpdate_pushL1_pushL0 0 4 hv with ⟨rd, wr, peel, hrd, hwr, hu, hp⟩
      exact ⟨rd, wr, peel, hrd, by omega, hu, hp⟩
  | succ m' =>
      rcases halfUpdate_pushL0 2 hv with ⟨rd, wr, peel, hrd, hwr, hu, hp⟩
      have heq : pushL1 1 (pushL0 5 (pushL10_00_rep (m' + 1) xs)) =
          [(.L1, 0), (.L0, 2), (.LW, 0), (.L1, 5)] ++ (repLW1 m' ++ pushL0 2 xs) := by
        rw [pushL10_00_rep_closed]
        change pushL1 1 ((.L0, 2) :: pushLW 1 (pushL1 6 (repLW1 m' ++ pushL0 2 xs))) = _
        rw [pushL1_repLW1_pushL0 5 m' xs]
        rfl
      rw [heq, ← List.append_assoc]
      have hu' := hu_prepend_v specL ([(.L1, 0), (.L0, 2), (.LW, 0), (.L1, 5)] ++ repLW1 m') hu
      refine ⟨rd, 16 + 12 * m' + wr, peel, hrd, by omega, ?_, fun h => (hp h).2⟩
      simpa only [stackLen_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L0,
        frameLenL_LW, bitlen_repLW1, Nat.add_zero] using hu'

private theorem validL_consL1Rem (rem : ℕ) {rest : List (TokL × ℕ)}
    (hrest : validL rest = true) (hno : ∀ d r, rest ≠ (.L1, d) :: r) :
    validL (consL1Rem rem rest) = true := by
  cases rem with
  | zero => exact hrest
  | succ r =>
      cases rest with
      | nil => rfl
      | cons a rest' =>
          rcases a with ⟨t, k⟩
          cases t with
          | L1 => exact absurd rfl (hno k rest')
          | L0 =>
              simp only [consL1Rem, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, hrest⟩
          | LW =>
              simp only [consL1Rem, validL, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, hrest⟩

private theorem enc_consL1Rem (rem : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (consL1Rem rem rest) =
      (([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest := by
  cases rem with
  | zero => rfl
  | succ r => simp only [consL1Rem, encL_L1]

private theorem pushL1_pushL0_pushL1_eq (a : ℕ) (xs : List (TokL × ℕ)) :
    pushL1 1 (pushL0 1 (pushL1 (a + 1) xs)) = (.L1, 0) :: (.L0, 0) :: pushL1 (a + 1) xs := by
  cases xs with
  | nil => rfl
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t <;> rfl

-- ----- Nowhere-dense side `R` push helpers -----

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
          | R01 =>
              simp only [pushR1, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | R5 =>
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
          | R01 => simp only [pushR1, encR_R1]
          | R5 => simp only [pushR1, encR_R1]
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
          | R01 => simp only [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]
          | R5 => simp only [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]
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
          | R01 =>
              exact Or.inl ⟨[], [(.R1, n)], (.R01, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl⟩
          | R5 =>
              exact Or.inl ⟨[], [(.R1, n)], (.R5, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl⟩
          | R1 =>
              exact Or.inr ⟨[], [], .R1, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem validR_pushR5 (n : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR5 n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              simp only [pushR5, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | R01 =>
              simp only [pushR5, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | R5 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simpa only [pushR5, validR] using h

private theorem enc_pushR5 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR5 n xs) =
      (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushR5, encR_R5]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp only [pushR5, encR_R5]
          | R01 => simp only [pushR5, encR_R5]
          | R5 =>
              simp only [pushR5, encR_R5]
              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d + 1) = d + n + 1 + 1 by omega]

private theorem bitlen_pushR5 (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR5 n xs) = 6 * n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp only [pushR5, Nat.mul_zero, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => simp only [pushR5, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp only [pushR5, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5]
          | R01 => simp only [pushR5, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5]
          | R5 => simp only [pushR5, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5]; omega

private theorem halfUpdate_pushR5 (n : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushR5 n xs) 0 (6 * n) false := by
  cases n with
  | zero => exact hu_refl specR xs
  | succ n =>
      cases xs with
      | nil =>
          exact Or.inl ⟨[], [(.R5, n)], [], rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5, Nat.add_zero], rfl⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 =>
              exact Or.inl ⟨[], [(.R5, n)], (.R1, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5, Nat.add_zero], rfl⟩
          | R01 =>
              exact Or.inl ⟨[], [(.R5, n)], (.R01, d) :: rest, rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5, Nat.add_zero], rfl⟩
          | R5 =>
              exact Or.inr ⟨[], [], .R5, d, d + n + 1, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_false_iff_not]; omega⟩

private theorem pushR5_head_is_R5 (n : ℕ) (xs : List (TokR × ℕ)) :
    ∃ d rest, pushR5 (n + 1) xs = (.R5, d) :: rest := by
  cases xs with
  | nil => exact ⟨n, [], rfl⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 => exact ⟨n, (.R1, d) :: rest, rfl⟩
      | R01 => exact ⟨n, (.R01, d) :: rest, rfl⟩
      | R5 => exact ⟨d + n + 1, rest, rfl⟩

private theorem validR_cons_R01_before_body (n : ℕ) {body : List (TokR × ℕ)}
    (hb : validR body = true) (hhead : ∃ d rest, body = (.R5, d) :: rest) :
    validR (match n with | 0 => body | m + 1 => (.R01, m) :: body) = true := by
  cases n with
  | zero => exact hb
  | succ m =>
      rcases hhead with ⟨d, rest, rfl⟩
      simp only [validR, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by decide, hb⟩

private theorem enc_cons_R01_before_body (n : ℕ) (body : List (TokR × ℕ)) :
    encGuardedHalf specR (match n with | 0 => body | m + 1 => (.R01, m) :: body) =
      (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR body := by
  cases n with
  | zero => rfl
  | succ m => simp only [encR_R01]

private theorem bitlen_cons_R01_before_body (n : ℕ) (body : List (TokR × ℕ)) :
    guardedStackBitLen specR (match n with | 0 => body | m + 1 => (.R01, m) :: body) =
      2 * n + guardedStackBitLen specR body := by
  cases n with
  | zero => simp only [Nat.mul_zero, Nat.zero_add]
  | succ m => simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]

private theorem validR_pushR01 (n : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR01 n xs) = true := by
  cases n with
  | zero => exact h
  | succ n =>
      cases xs with
      | nil => rfl
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 =>
              cases rest with
              | nil => rfl
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ <;> simpa only [pushR01, validR] using h
          | R5 =>
              simp only [pushR01, validR, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by decide, h⟩
          | R1 =>
              match d with
              | 0 | 1 | 2 =>
                  simp only [pushR01, validR, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by omega, h⟩
              | k + 3 =>
                  simp only [pushR01]
                  exact validR_cons_R01_before_body n
                    (validR_pushR5 1 (validR_pushR1 k (validR_tail h)))
                    (pushR5_head_is_R5 0 _)

private theorem enc_pushR01 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR01 n xs) =
      (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n =>
      cases xs with
      | nil => simp only [pushR01, encR_R01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 =>
              simp only [pushR01, encR_R01]
              rw [← append_assoc_lb, ← list_pow_add, show (n + 1) + (d + 1) = d + n + 1 + 1 by omega]
          | R5 => simp only [pushR01, encR_R01]
          | R1 =>
              match d with
              | 0 | 1 | 2 => simp only [pushR01, encR_R01]
              | k + 3 =>
                  simp only [pushR01, enc_cons_R01_before_body, enc_pushR5, enc_pushR1,
                    encR_R1, list_pow_one]
                  rw [show k + 3 + 1 = 4 + k by omega, list_pow_add ([1] : List (Fin 2)) 4 k,
                    list_pow_add ([0, 1] : List (Fin 2)) n 1, list_pow_one,
                    ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb]
                  simp only [List.append_assoc]; rfl

private theorem bitlen_pushR01 (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR01 n xs) = 2 * n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp only [pushR01, Nat.mul_zero, Nat.zero_add]
  | succ n =>
      cases xs with
      | nil => simp only [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 => simp only [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]; omega
          | R5 => simp only [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]
          | R1 =>
              match d with
              | 0 | 1 | 2 => simp only [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]
              | k + 3 =>
                  simp only [pushR01, bitlen_cons_R01_before_body, bitlen_pushR5, bitlen_pushR1,
                    guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]
                  omega

private theorem hu_cons_R01_body (n : ℕ) (body : List (TokR × ℕ))
    {xs : List (TokR × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate specR xs body rd wr p) :
    HalfUpdate specR xs (match n with | 0 => body | m + 1 => (.R01, m) :: body) rd (2 * n + wr) p := by
  cases n with
  | zero => simpa only [Nat.mul_zero, Nat.zero_add] using h
  | succ m =>
      have h' := hu_prepend_v specR [(.R01, m)] h
      simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, Nat.add_zero] using h'

private theorem pushR01_not_head_R1 (n : ℕ) (xs : List (TokR × ℕ)) :
    ∀ k r, pushR01 (n + 1) xs ≠ (.R1, k) :: r := by
  intro k r h
  cases xs with
  | nil => simp only [pushR01] at h; cases h
  | cons a rest =>
      rcases a with ⟨t, d⟩
      cases t with
      | R01 => simp only [pushR01] at h; cases h
      | R5 => simp only [pushR01] at h; cases h
      | R1 =>
          match d with
          | 0 | 1 | 2 => simp only [pushR01] at h; cases h
          | j + 3 =>
              simp only [pushR01] at h
              cases n with
              | zero =>
                  rcases pushR5_head_is_R5 0 (pushR1 j rest) with ⟨d5, r5, hd5⟩
                  rw [hd5] at h; cases h
              | succ m => cases h

private theorem halfUpdate_pushR01 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 4 ∧ wr ≤ 2 * n + 4 ∧
      HalfUpdate specR xs (pushR01 n xs) rd wr peel ∧
      (peel = true → 1 ≤ n) := by
  cases n with
  | zero => exact ⟨0, 0, false, by omega, by omega, hu_refl specR xs, by simp⟩
  | succ n =>
      cases xs with
      | nil =>
          exact ⟨0, 2 * (n + 1), false, by omega, by omega,
            Or.inl ⟨[], [(.R01, n)], [], rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, Nat.add_zero], rfl⟩, by simp⟩
      | cons r rest =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 =>
              exact ⟨0, 2 * (n + 1), false, by omega, by omega,
                Or.inr ⟨[], [], .R01, d, d + n + 1, rest, rfl, rfl, by decide,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                  by symm; simp only [decide_eq_false_iff_not]; omega⟩, by simp⟩
          | R5 =>
              exact ⟨0, 2 * (n + 1), false, by omega, by omega,
                Or.inl ⟨[], [(.R01, n)], (.R5, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, Nat.add_zero], rfl⟩, by simp⟩
          | R1 =>
              match d with
              | 0 | 1 | 2 =>
                  exact ⟨0, 2 * (n + 1), false, by omega, by omega,
                    Or.inl ⟨[], [(.R01, n)], (.R1, _) :: rest, rfl, rfl, rfl,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, Nat.add_zero], rfl⟩, by simp⟩
              | 3 =>
                  have hbody : HalfUpdate specR ((.R1, 3) :: rest) (pushR5 1 rest) 4 6 false := by
                    have h1 := hu_prepend_u specR [(.R1, 3)] (halfUpdate_pushR5 1 rest)
                    simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using h1
                  refine ⟨4, 2 * n + 6, false, by omega, by omega, ?_, by simp⟩
                  simp only [pushR01, pushR1]
                  exact hu_cons_R01_body n (pushR5 1 rest) hbody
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
                        | R01 => rfl
                        | R5 => rfl
                  have hbody : HalfUpdate specR ((.R1, k + 4) :: rest)
                      ((.R5, 0) :: (.R1, k) :: rest) 4 6 true :=
                    Or.inr ⟨[], [(.R5, 0)], .R1, k + 4, k, rest, rfl, rfl, by decide,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                        List.length_cons, List.length_nil]; omega,
                      by symm; simp only [decide_eq_true_eq]; omega⟩
                  refine ⟨4, 2 * n + 6, true, by omega, by omega, ?_, fun _ => by omega⟩
                  simp only [pushR01]; rw [hpush1]; simp only [pushR5]
                  exact hu_cons_R01_body n ((.R5, 0) :: (.R1, k) :: rest) hbody

private theorem validR_pushR011 {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR011 xs) = true :=
  validR_pushR01 1 (validR_pushR1 1 h)

private theorem validR_pushR011Rep (q : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR011Rep q xs) = true := by
  induction q with
  | zero => exact h
  | succ _ ih => exact validR_pushR011 ih

private theorem enc_pushR011 (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR011 xs) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs := by
  simp only [pushR011, enc_pushR01, enc_pushR1, list_pow_one]
  rfl

private theorem enc_pushR011Rep (q : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR011Rep q xs) =
      (([0, 1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specR xs := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [pushR011Rep, enc_pushR011, ih]
      rw [list_pow_succ_left, append_assoc_lb]; rfl

private theorem bitlen_pushR011Rep (q : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR011Rep q xs) = 3 * q + guardedStackBitLen specR xs := by
  induction q with
  | zero => simp only [pushR011Rep, Nat.mul_zero, Nat.zero_add]
  | succ q ih =>
      simp only [pushR011Rep, pushR011, bitlen_pushR01, bitlen_pushR1, ih]
      omega

private def repR011 : ℕ → List (TokR × ℕ)
  | 0 => []
  | m + 1 => (.R01, 0) :: (.R1, 0) :: repR011 m

private theorem bitlen_repR011 (m : ℕ) :
    guardedStackBitLen specR (repR011 m) = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [repR011, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, frameLenR_R1, ih]
      omega

private theorem pushR011_not_head_R1 (xs : List (TokR × ℕ)) :
    ∀ k r, pushR011 xs ≠ (.R1, k) :: r :=
  pushR01_not_head_R1 0 (pushR1 1 xs)

private theorem pushR011Rep_closed (m : ℕ) (xs : List (TokR × ℕ)) :
    pushR011Rep (m + 1) xs = repR011 m ++ pushR011 xs := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change pushR011 (pushR011Rep (m + 1) xs) = _
      rw [ih]
      cases m with
      | zero =>
          simp only [repR011, List.nil_append]
          have hno := pushR011_not_head_R1 xs
          cases h : pushR011 xs with
          | nil => rfl
          | cons a as =>
              rcases a with ⟨t, d⟩
              cases t with
              | R1 => exact absurd h (hno d as)
              | R01 => rfl
              | R5 => rfl
      | succ m' => rfl

private theorem halfUpdate_pushR011 {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 3 ∧ wr ≤ 6 ∧
      HalfUpdate specR xs (pushR011 xs) rd wr peel := by
  cases xs with
  | nil =>
      exact ⟨0, 3, false, by omega, by omega,
        Or.inl ⟨[], [(.R01, 0), (.R1, 0)], [], rfl, rfl, rfl,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, frameLenR_R1, Nat.add_zero], rfl⟩⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R01 =>
          exact ⟨0, 3, false, by omega, by omega,
            Or.inl ⟨[], [(.R01, 0), (.R1, 0)], (.R01, d) :: rest, rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, frameLenR_R1, Nat.add_zero], rfl⟩⟩
      | R5 =>
          exact ⟨0, 3, false, by omega, by omega,
            Or.inl ⟨[], [(.R01, 0), (.R1, 0)], (.R5, d) :: rest, rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, frameLenR_R1, Nat.add_zero], rfl⟩⟩
      | R1 =>
          match d with
          | 0 =>
              exact ⟨0, 3, false, by omega, by omega,
                Or.inr ⟨[], [(.R01, 0)], .R1, 0, 1, rest, rfl, rfl, by decide,
                  by decide, by decide, by decide⟩⟩
          | 1 =>
              exact ⟨0, 3, false, by omega, by omega,
                Or.inr ⟨[], [(.R01, 0)], .R1, 1, 2, rest, rfl, rfl, by decide,
                  by decide, by decide, by decide⟩⟩
          | 2 =>
              have h1 := hu_prepend_u specR [(.R1, 2)] (halfUpdate_pushR5 1 rest)
              refine ⟨3, 6, false, by omega, by omega, ?_⟩
              simpa only [pushR011, pushR1, pushR01, List.singleton_append,
                guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using h1
          | k + 3 =>
              have hno : ∀ k' r', rest ≠ (.R1, k') :: r' := by
                intro k' r' heq; subst heq; exact validR_ne_head hv rfl
              have hpush1 : pushR1 (k + 1) rest = (.R1, k) :: rest := by
                cases rest with
                | nil => rfl
                | cons a as =>
                    rcases a with ⟨ta, da⟩
                    cases ta with
                    | R1 => exact absurd rfl (hno da as)
                    | R01 => rfl
                    | R5 => rfl
              refine ⟨3, 6, true, by omega, by omega, ?_⟩
              change HalfUpdate specR ((.R1, k + 3) :: rest) (pushR01 1 ((.R1, k + 4) :: rest)) 3 6 true
              simp only [pushR01]; rw [hpush1]; simp only [pushR5]
              exact Or.inr ⟨[], [(.R5, 0)], .R1, k + 3, k, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                  List.length_cons, List.length_nil]; omega,
                by symm; simp only [decide_eq_true_eq]; omega⟩

private theorem halfUpdate_pushR011Rep (q : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 3 ∧ wr ≤ 3 * q + 3 ∧
      HalfUpdate specR xs (pushR011Rep q xs) rd wr peel ∧
      (peel = true → 1 ≤ q) := by
  cases q with
  | zero => exact ⟨0, 0, false, by omega, by omega, hu_refl specR xs, by simp⟩
  | succ m =>
      rcases halfUpdate_pushR011 hv with ⟨rd, wr, peel, hrd, hwr, hu⟩
      rw [pushR011Rep_closed]
      have hu' := hu_prepend_v specR (repR011 m) hu
      rw [bitlen_repR011] at hu'
      exact ⟨rd, 3 * m + wr, peel, hrd, by omega, hu', fun _ => by omega⟩

private theorem validR_pushR101 {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR101 xs) = true :=
  validR_pushR1 1 (validR_pushR01 1 h)

private theorem validR_pushR101Rep (q : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR101Rep q xs) = true := by
  induction q with
  | zero => exact h
  | succ _ ih => exact validR_pushR101 ih

private theorem enc_pushR101 (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR101 xs) =
      (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs := by
  simp only [pushR101, enc_pushR1, enc_pushR01, list_pow_one]
  rfl

private theorem enc_pushR101Rep (q : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR101Rep q xs) =
      (([1, 0, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specR xs := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp only [pushR101Rep, enc_pushR101, ih]
      rw [list_pow_succ_left, append_assoc_lb]; rfl

private theorem bitlen_pushR101Rep (q : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR101Rep q xs) = 3 * q + guardedStackBitLen specR xs := by
  induction q with
  | zero => simp only [pushR101Rep, Nat.mul_zero, Nat.zero_add]
  | succ q ih =>
      simp only [pushR101Rep, pushR101, bitlen_pushR1, bitlen_pushR01, ih]
      omega

private def repR101 : ℕ → List (TokR × ℕ)
  | 0 => []
  | m + 1 => (.R1, 0) :: (.R01, 0) :: repR101 m

private theorem bitlen_repR101 (m : ℕ) :
    guardedStackBitLen specR (repR101 m) = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [repR101, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R01, ih]
      omega

private theorem pushR101_eq (xs : List (TokR × ℕ)) :
    pushR101 xs = (.R1, 0) :: pushR01 1 xs := by
  have hno := pushR01_not_head_R1 0 xs
  simp only [pushR101]
  cases h : pushR01 1 xs with
  | nil => rfl
  | cons a as =>
      rcases a with ⟨t, d⟩
      cases t with
      | R1 => exact absurd h (hno d as)
      | R01 => rfl
      | R5 => rfl

private theorem pushR101Rep_closed (m : ℕ) (xs : List (TokR × ℕ)) :
    pushR101Rep (m + 1) xs = repR101 m ++ ((.R1, 0) :: pushR01 1 xs) := by
  induction m with
  | zero => exact pushR101_eq xs
  | succ m ih =>
      change pushR101 (pushR101Rep (m + 1) xs) = _
      rw [ih]
      cases m <;> rfl

private theorem halfUpdate_pushR101Rep (q : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 4 ∧ wr ≤ 3 * q + 4 ∧
      HalfUpdate specR xs (pushR101Rep q xs) rd wr peel ∧
      (peel = true → 1 ≤ q) := by
  cases q with
  | zero => exact ⟨0, 0, false, by omega, by omega, hu_refl specR xs, by simp⟩
  | succ m =>
      rcases halfUpdate_pushR01 1 hv with ⟨rd, wr, peel, hrd, hwr, hu, _⟩
      rw [pushR101Rep_closed]
      have hu1 := hu_prepend_v specR [(.R1, 0)] hu
      have hu2 := hu_prepend_v specR (repR101 m) hu1
      rw [bitlen_repR101] at hu2
      refine ⟨rd, 3 * m + (1 + wr), peel, hrd, by omega, ?_, fun _ => by omega⟩
      simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using hu2

private theorem halfUpdate_pushR101Rep_pushR1 (q : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 1 ∧ wr ≤ 3 * q + 4 ∧
      HalfUpdate specR xs (pushR101Rep q (pushR1 3 xs)) rd wr peel := by
  cases q with
  | zero =>
      exact ⟨0, 3, false, by omega, by omega, halfUpdate_pushR1 3 xs⟩
  | succ m =>
      rw [pushR101Rep_closed]
      have hbody : ∃ rd wr peel, rd ≤ 1 ∧ wr ≤ 7 ∧
          HalfUpdate specR xs ((.R1, 0) :: pushR01 1 (pushR1 3 xs)) rd wr peel := by
        cases xs with
        | nil =>
            exact ⟨0, 6, false, by omega, by omega,
              Or.inl ⟨[], [(.R1, 0), (.R01, 0), (.R1, 2)], [], rfl, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R01, Nat.add_zero], rfl⟩⟩
        | cons r rest =>
            rcases r with ⟨t, d⟩
            cases t with
            | R01 =>
                exact ⟨0, 6, false, by omega, by omega,
                  Or.inl ⟨[], [(.R1, 0), (.R01, 0), (.R1, 2)], (.R01, d) :: rest, rfl, rfl, rfl,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R01, Nat.add_zero], rfl⟩⟩
            | R5 =>
                exact ⟨0, 6, false, by omega, by omega,
                  Or.inl ⟨[], [(.R1, 0), (.R01, 0), (.R1, 2)], (.R5, d) :: rest, rfl, rfl, rfl,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R01, Nat.add_zero], rfl⟩⟩
            | R1 =>
                cases d with
                | zero =>
                    have h1 := hu_prepend_u specR [(.R1, 0)]
                      (hu_prepend_v specR [(.R1, 0)] (halfUpdate_pushR5 1 rest))
                    refine ⟨1, 7, false, by omega, by omega, ?_⟩
                    simpa only [pushR1, pushR01, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                      frameLenR_R1, Nat.add_zero] using h1
                | succ k =>
                    have hno : ∀ k' r', rest ≠ (.R1, k') :: r' := by
                      intro k' r' heq; subst heq; exact validR_ne_head hv rfl
                    have hpush1 : pushR1 (k + 1) rest = (.R1, k) :: rest := by
                      cases rest with
                      | nil => rfl
                      | cons a as =>
                          rcases a with ⟨ta, da⟩
                          cases ta with
                          | R1 => exact absurd rfl (hno da as)
                          | R01 => rfl
                          | R5 => rfl
                    refine ⟨1, 7, decide (k < k + 1 ∧ 2 ≤ k + 1), by omega, by omega, ?_⟩
                    change HalfUpdate specR ((.R1, k + 1) :: rest) ((.R1, 0) :: pushR01 1 ((.R1, k + 4) :: rest)) _ _ _
                    simp only [pushR01]; rw [hpush1]; simp only [pushR5]
                    exact Or.inr ⟨[], [(.R1, 0), (.R5, 0)], .R1, k + 1, k, rest, rfl, rfl, by decide,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                        List.length_cons, List.length_nil]; omega, rfl⟩
      rcases hbody with ⟨rd, wr, peel, hrd, hwr, hu⟩
      have hu' := hu_prepend_v specR (repR101 m) hu
      rw [bitlen_repR101] at hu'
      exact ⟨rd, 3 * m + wr, peel, hrd, by omega, hu'⟩

private theorem validR_pushR101111_rep (k : ℕ) {xs : List (TokR × ℕ)} (h : validR xs = true) :
    validR (pushR101111_rep k xs) = true := by
  cases k with
  | zero => exact h
  | succ k' =>
      exact validR_pushR1 1 (validR_pushR5 k' (validR_pushR01 1 (validR_pushR1 3 h)))

private theorem list_101111_decomp (k : ℕ) :
    ([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1) =
      [1] ++ (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) ++ [0, 1, 1, 1, 1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left ([1, 0, 1, 1, 1, 1] : List (Fin 2)) (k + 1), ih,
        list_pow_succ_left ([0, 1, 1, 1, 1, 1] : List (Fin 2)) k]
      simp only [List.cons_append, List.nil_append]

private theorem enc_pushR101111_rep (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR101111_rep k xs) =
      (([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specR xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      simp only [pushR101111_rep, enc_pushR1, enc_pushR5, enc_pushR01, list_pow_one]
      rw [list_101111_decomp k', append_assoc_lb, append_assoc_lb]
      rfl

private theorem bitlen_pushR101111_rep (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR101111_rep k xs) = 6 * k + guardedStackBitLen specR xs := by
  cases k with
  | zero => simp only [pushR101111_rep, Nat.mul_zero, Nat.zero_add]
  | succ k' =>
      simp only [pushR101111_rep, bitlen_pushR1, bitlen_pushR5, bitlen_pushR01]
      omega

private theorem halfUpdate_pushR101111_rep (k : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    ∃ rd wr peel, rd ≤ 1 ∧ wr ≤ 6 * (k + 1) + 1 ∧
      HalfUpdate specR xs (pushR101111_rep (k + 1) xs) rd wr peel := by
  cases xs with
  | nil =>
      cases k with
      | zero =>
          exact ⟨0, 6, false, by omega, by omega,
            Or.inl ⟨[], [(.R1, 0), (.R01, 0), (.R1, 2)], [], rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R01, Nat.add_zero], rfl⟩⟩
      | succ k' =>
          exact ⟨0, 6 * (k' + 2), false, by omega, by omega,
            Or.inl ⟨[], [(.R1, 0), (.R5, k'), (.R01, 0), (.R1, 2)], [], rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R5, frameLenR_R01, Nat.add_zero]; omega, rfl⟩⟩
  | cons r rest =>
      rcases r with ⟨t, d⟩
      cases t with
      | R01 =>
          cases k with
          | zero =>
              exact ⟨0, 6, false, by omega, by omega,
                Or.inl ⟨[], [(.R1, 0), (.R01, 0), (.R1, 2)], (.R01, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R01, Nat.add_zero], rfl⟩⟩
          | succ k' =>
              exact ⟨0, 6 * (k' + 2), false, by omega, by omega,
                Or.inl ⟨[], [(.R1, 0), (.R5, k'), (.R01, 0), (.R1, 2)], (.R01, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R5, frameLenR_R01, Nat.add_zero]; omega, rfl⟩⟩
      | R5 =>
          cases k with
          | zero =>
              exact ⟨0, 6, false, by omega, by omega,
                Or.inl ⟨[], [(.R1, 0), (.R01, 0), (.R1, 2)], (.R5, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R01, Nat.add_zero], rfl⟩⟩
          | succ k' =>
              exact ⟨0, 6 * (k' + 2), false, by omega, by omega,
                Or.inl ⟨[], [(.R1, 0), (.R5, k'), (.R01, 0), (.R1, 2)], (.R5, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, frameLenR_R5, frameLenR_R01, Nat.add_zero]; omega, rfl⟩⟩
      | R1 =>
          cases d with
          | zero =>
              have hmerge : pushR5 k (pushR5 1 rest) = pushR5 (k + 1) rest := by
                cases k with
                | zero => rfl
                | succ k' =>
                    cases rest with
                    | nil => simp only [pushR5, Nat.zero_add]
                    | cons a as =>
                        rcases a with ⟨ta, da⟩
                        cases ta with
                        | R1 => simp only [pushR5, Nat.zero_add]
                        | R01 => simp only [pushR5, Nat.zero_add]
                        | R5 =>
                            simp only [pushR5]
                            have he : da + 0 + 1 + k' + 1 = da + (k' + 1) + 1 := by omega
                            rw [he]
              have hpush1 : pushR1 1 (pushR5 (k + 1) rest) = (.R1, 0) :: pushR5 (k + 1) rest := by
                rcases pushR5_head_is_R5 k rest with ⟨d5, r5, h5⟩
                rw [h5]; rfl
              have h1 := hu_prepend_u specR [(.R1, 0)]
                (hu_prepend_v specR [(.R1, 0)] (halfUpdate_pushR5 (k + 1) rest))
              refine ⟨1, 1 + 6 * (k + 1), false, by omega, by omega, ?_⟩
              change HalfUpdate specR ((.R1, 0) :: rest) (pushR1 1 (pushR5 k (pushR5 1 rest))) _ _ _
              rw [hmerge, hpush1]
              simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero] using h1
          | succ j =>
              have hno : ∀ k' r', rest ≠ (.R1, k') :: r' := by
                intro k' r' heq; subst heq; exact validR_ne_head hv rfl
              have hpush1 : pushR1 (j + 1) rest = (.R1, j) :: rest := by
                cases rest with
                | nil => rfl
                | cons a as =>
                    rcases a with ⟨ta, da⟩
                    cases ta with
                    | R1 => exact absurd rfl (hno da as)
                    | R01 => rfl
                    | R5 => rfl
              have heq : pushR101111_rep (k + 1) ((.R1, j + 1) :: rest) =
                  (.R1, 0) :: (.R5, k) :: (.R1, j) :: rest := by
                change pushR1 1 (pushR5 k (pushR01 1 ((.R1, j + 4) :: rest))) = _
                simp only [pushR01]; rw [hpush1]
                cases k with
                | zero => rfl
                | succ k' =>
                    change (.R1, 0) :: (.R5, 0 + k' + 1) :: (.R1, j) :: rest = _
                    rw [Nat.zero_add]
              rw [heq]
              refine ⟨1, 1 + 6 * (k + 1), decide (j < j + 1 ∧ 2 ≤ j + 1), by omega, by omega, ?_⟩
              exact Or.inr ⟨[], [(.R1, 0), (.R5, k)], .R1, j + 1, j, rest, rfl, rfl, by decide,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                  List.length_cons, List.length_nil]; omega, rfl⟩

-- ============================================================================
-- Section 4: Frame Hygiene, `NoAdjNonPrimRawNonComm` & `GuardedCoalescedWord`
-- ============================================================================

private theorem merged_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → GuardedMergedFrames specL xs
  | [], _ => trivial
  | [(_, _)], _ => (fun h => by cases h)
  | (t₁, _) :: (t₂, d₂) :: rest, hv =>
      ⟨(fun h => by cases h),
        fun _ => validL_ne_head hv,
        merged_L (validL_tail hv)⟩

private theorem merged_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → GuardedMergedFrames specR xs
  | [], _ => trivial
  | [(_, _)], _ => (fun h => by cases h)
  | (t₁, _) :: (t₂, d₂) :: rest, hv =>
      ⟨(fun h => by cases h),
        fun _ => validR_ne_head hv,
        merged_R (validR_tail hv)⟩

private theorem noAdjStride0_L : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | _ :: f₂ :: rest => ⟨(fun h => by cases h), noAdjStride0_L (f₂ :: rest)⟩

private theorem noAdjStride0_R : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | _ :: f₂ :: rest => ⟨(fun h => by cases h), noAdjStride0_R (f₂ :: rest)⟩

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

private theorem no3Distinct_L : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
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

private theorem no3Distinct_R : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      intro ⟨h1, h2, h3, h12, h23, h13, _⟩
      cases t₁ <;> cases t₂ <;> cases t₃
      all_goals first | exact h12 rfl | exact h23 rfl | exact h13 rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide) | exact absurd h3 (by decide)

private theorem anchored_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → GuardedAnchoredFrames specL xs
  | [], _ => trivial
  | [(.L0, _)], hv => by simp only [validL] at hv; cases hv
  | [(.L1, _)], _ => Or.inl ⟨1, by dsimp [specR, specL]; decide, by dsimp [specR, specL]; decide⟩
  | [(.LW, _)], _ => Or.inl ⟨1, by dsimp [specR, specL]; decide, by dsimp [specR, specL]; decide⟩
  | _ :: f₂ :: rest, hv => anchored_L (xs := f₂ :: rest) (validL_tail hv)

private theorem anchored_R : ∀ xs : List (TokR × ℕ), GuardedAnchoredFrames specR xs
  | [] => trivial
  | [(t, _)] => by cases t <;> exact Or.inl ⟨1, by dsimp [specR, specL]; decide, by dsimp [specR, specL]; decide⟩
  | _ :: f₂ :: rest => anchored_R (f₂ :: rest)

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
      · exact not_pp_0_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_0_W (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_1_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact hne rfl
      · exact not_pp_1_W (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_W_0 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact not_pp_W_1 (d₁ + 1) (d₂ + 1) (by omega) (by omega) hpp
      · exact hne rfl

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
      anchored_L hL, anchored_R s.R⟩

-- Bilateral `GuardedCoalescedWord` (`No001111` on `L`, `No011111` on `R`)

private theorem takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (t_w : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec t_w xs 0 = [] := by
  cases xs <;> rfl

private theorem takeNonTw_L0 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.L0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .LW rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L0 * d + specL.offset .L0 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  change (if specL.word .L0 ≠ specL.word .LW then _ else []) = _
  rw [if_pos (by decide : specL.word .L0 ≠ specL.word .LW), he]; rfl

private theorem takeNonTw_L1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .LW rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  change (if specL.word .L1 ≠ specL.word .LW then _ else []) = _
  rw [if_pos (by decide : specL.word .L1 ≠ specL.word .LW), he]; rfl

private theorem takeNonTw_LW (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.LW, d) :: rest) (f + 1) = [] := by
  change (if specL.word .LW ≠ specL.word .LW then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private theorem takeNonTw_R1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R5 ((.R1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R5 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R1 * d + specR.offset .R1 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  change (if specR.word .R1 ≠ specR.word .R5 then _ else []) = _
  rw [if_pos (by decide : specR.word .R1 ≠ specR.word .R5), he]; rfl

private theorem takeNonTw_R01 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R5 ((.R01, d) :: rest) (f + 1) =
      ((([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R5 rest
          (f + 1 - ((([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R01 * d + specR.offset .R01 = d + 1 := by
    change 1 * d + 1 = d + 1; omega
  change (if specR.word .R01 ≠ specR.word .R5 then _ else []) = _
  rw [if_pos (by decide : specR.word .R01 ≠ specR.word .R5), he]; rfl

private theorem takeNonTw_R5 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R5 ((.R5, d) :: rest) (f + 1) = [] := by
  change (if specR.word .R5 ≠ specR.word .R5 then _ else []) = []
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

private theorem takeNonTw_L_not_head0 (rest : List (TokL × ℕ)) (f : ℕ)
    (hno0 : ∀ d r, rest ≠ (.L0, d) :: r) :
    (takeNonTwPrefix specL .LW rest f)[0]? ≠ some (0 : Fin 2) := by
  cases f with
  | zero => rw [takeNonTw_zero]; decide
  | succ f' =>
      cases rest with
      | nil => rw [takeNonTw_nil]; decide
      | cons a rs =>
          rcases a with ⟨t, d⟩
          cases t with
          | L0 => exact absurd rfl (hno0 d rs)
          | LW => rw [takeNonTw_LW]; decide
          | L1 =>
              rw [takeNonTw_L1,
                List.getElem?_append_left (by rw [List.length_take, len_pow1]; omega),
                List.getElem?_take_of_lt (by omega), getElem?_pow1 (d + 1) 0 (by omega)]
              decide

private theorem takeNonTw_L_not_1111 (rest : List (TokL × ℕ)) (f : ℕ)
    (hv : validL rest = true)
    (hno0 : ∀ d r, rest ≠ (.L0, d) :: r)
    (hbd : ∀ d r, rest = (.L1, d) :: r → d < 3) :
    ¬ ((takeNonTwPrefix specL .LW rest f)[0]? = some (1 : Fin 2) ∧
       (takeNonTwPrefix specL .LW rest f)[1]? = some 1 ∧
       (takeNonTwPrefix specL .LW rest f)[2]? = some 1 ∧
       (takeNonTwPrefix specL .LW rest f)[3]? = some 1) := by
  intro ⟨h0, h1, h2, h3⟩
  cases f with
  | zero => rw [takeNonTw_zero] at h0; exact absurd h0 (by decide)
  | succ f' =>
      cases rest with
      | nil => rw [takeNonTw_nil] at h0; cases h0
      | cons a rs =>
          rcases a with ⟨t, d⟩
          cases t with
          | L0 => exact absurd rfl (hno0 d rs)
          | LW => rw [takeNonTw_LW] at h0; exact absurd h0 (by decide)
          | L1 =>
              have hd3 : d < 3 := hbd d rs rfl
              have hrs_not1 : ∀ g, (takeNonTwPrefix specL .LW rs g)[0]? ≠ some (1 : Fin 2) := by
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
                        | LW => rw [takeNonTw_LW]; decide
                        | L0 =>
                            rw [takeNonTw_L0,
                              List.getElem?_append_left (by rw [List.length_take, len_pow0]; omega),
                              List.getElem?_take_of_lt (by omega), getElem?_pow0 (db + 1) 0 (by omega)]
                            decide
              have hstep : ∀ k, k ≤ 3 → (takeNonTwPrefix specL .LW ((.L1, d) :: rs) (f' + 1))[k]? = some 1 →
                  k = d + 1 → False := by
                intro k _ hk hkd
                rw [takeNonTw_L1] at hk
                by_cases hfl : f' + 1 ≤ d + 1
                · have hlen0 : ((([1] : List (Fin 2)) ^ (d + 1)).take (f' + 1) ++
                      takeNonTwPrefix specL .LW rs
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

private theorem takeNonTw_L_no001111 : ∀ (xs : List (TokL × ℕ)) (f : ℕ),
    validL xs = true → No001111 (takeNonTwPrefix specL .LW xs f)
  | [], f, _ => by cases f <;> exact no001111_nil
  | _ :: _, 0, _ => no001111_nil
  | (.LW, _) :: _, _ + 1, _ => by rw [takeNonTw_LW]; exact no001111_nil
  | (.L1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow1]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk := no001111_take (no001111_pow1 (d + 1) (xs := []) no001111_nil) (f + 1)
        rw [List.append_nil] at htk; exact htk
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow1]; omega)
        rw [htk]
        exact no001111_pow1 (d + 1) (takeNonTw_L_no001111 rest _ (validL_tail hv))
  | (.L0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L0]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow0]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk := no001111_take (no001111_pow0 d (xs := []) no001111_nil (by decide) (fun _ ⟨h0, _⟩ => by cases h0)) (f + 1)
        rw [List.append_nil] at htk; exact htk
      · have htk : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow0]; omega)
        rw [htk]
        have hno0 : ∀ d' r', rest ≠ (.L0, d') :: r' := by
          intro d' r' heq; subst heq; exact validL_ne_head hv rfl
        refine no001111_pow0 d (takeNonTw_L_no001111 rest _ (validL_tail hv))
          (takeNonTw_L_not_head0 rest _ hno0) ?_
        intro hd1
        refine takeNonTw_L_not_1111 rest _ (validL_tail hv) hno0 ?_
        intro k r heq; subst heq
        have hbd := validL_D0_D1_bound hv
        omega

private theorem coalesced_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → GuardedCoalescedWord specL .LW xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_L (validL_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_L_no001111 (f :: rest) (3 * (specL.word .LW).length) hv
      have hpow : (specL.word .LW ^ 2) = [(0 : Fin 2), 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1] := rfl
      have get_eq : ∀ k, k < 6 →
          (takeNonTwPrefix specL .LW (f :: rest) (3 * (specL.word .LW).length))[p.length + k]? =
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

private theorem takeNonTw_R_not_1111 (rest : List (TokR × ℕ)) (f : ℕ)
    (hv : validR rest = true)
    (hbd : ∀ d r, rest = (.R1, d) :: r → d < 3) :
    ¬ ((takeNonTwPrefix specR .R5 rest f)[0]? = some (1 : Fin 2) ∧
       (takeNonTwPrefix specR .R5 rest f)[1]? = some 1 ∧
       (takeNonTwPrefix specR .R5 rest f)[2]? = some 1 ∧
       (takeNonTwPrefix specR .R5 rest f)[3]? = some 1) := by
  intro ⟨h0, h1, h2, h3⟩
  cases f with
  | zero => rw [takeNonTw_zero] at h0; exact absurd h0 (by decide)
  | succ f' =>
      cases rest with
      | nil => rw [takeNonTw_nil] at h0; cases h0
      | cons a rs =>
          rcases a with ⟨t, d⟩
          cases t with
          | R5 => rw [takeNonTw_R5] at h0; exact absurd h0 (by decide)
          | R01 =>
              rw [takeNonTw_R01,
                List.getElem?_append_left (by rw [List.length_take, len_pow01]; omega),
                List.getElem?_take_of_lt (by omega), getElem?_pow01 (d + 1) 0 (by omega)] at h0
              exact absurd h0 (by decide)
          | R1 =>
              have hd3 : d < 3 := hbd d rs rfl
              have hrs_not1 : ∀ g, (takeNonTwPrefix specR .R5 rs g)[0]? ≠ some (1 : Fin 2) := by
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
                        | R5 => rw [takeNonTw_R5]; decide
                        | R01 =>
                            rw [takeNonTw_R01,
                              List.getElem?_append_left (by rw [List.length_take, len_pow01]; omega),
                              List.getElem?_take_of_lt (by omega), getElem?_pow01 (db + 1) 0 (by omega)]
                            decide
              have hstep : ∀ k, k ≤ 3 → (takeNonTwPrefix specR .R5 ((.R1, d) :: rs) (f' + 1))[k]? = some 1 →
                  k = d + 1 → False := by
                intro k _ hk hkd
                rw [takeNonTw_R1] at hk
                by_cases hfl : f' + 1 ≤ d + 1
                · have hlen0 : ((([1] : List (Fin 2)) ^ (d + 1)).take (f' + 1) ++
                      takeNonTwPrefix specR .R5 rs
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

private theorem takeNonTw_R_no011111 : ∀ (xs : List (TokR × ℕ)) (f : ℕ),
    validR xs = true → No011111 (takeNonTwPrefix specR .R5 xs f)
  | [], f, _ => by cases f <;> exact no011111_nil
  | _ :: _, 0, _ => no011111_nil
  | (.R5, _) :: _, _ + 1, _ => by rw [takeNonTw_R5]; exact no011111_nil
  | (.R1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow1]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk := no011111_take (no011111_pow1 (d + 1) (xs := []) no011111_nil) (f + 1)
        rw [List.append_nil] at htk; exact htk
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow1]; omega)
        rw [htk]
        exact no011111_pow1 (d + 1) (takeNonTw_R_no011111 rest _ (validR_tail hv))
  | (.R01, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R01]
      by_cases hf : f + 1 ≤ 2 * (d + 1)
      · have hrem : f + 1 - ((([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, len_pow01]; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        have htk := no011111_take (no011111_pow01 d (xs := []) no011111_nil (fun ⟨h0, _⟩ => by cases h0)) (f + 1)
        rw [List.append_nil] at htk; exact htk
      · have htk : (([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0, 1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [len_pow01]; omega)
        rw [htk]
        refine no011111_pow01 d (takeNonTw_R_no011111 rest _ (validR_tail hv)) ?_
        refine takeNonTw_R_not_1111 rest _ (validR_tail hv) ?_
        intro k r heq; subst heq
        exact validR_N01_N1_bound hv

private theorem coalesced_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → GuardedCoalescedWord specR .R5 xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_R (validR_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_R_no011111 (f :: rest) (3 * (specR.word .R5).length) hv
      have hpow : (specR.word .R5 ^ 2) = [(0 : Fin 2), 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] := rfl
      have get_eq : ∀ k, k < 6 →
          (takeNonTwPrefix specR .R5 (f :: rest) (3 * (specR.word .R5).length))[p.length + k]? =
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

private theorem encL_L0_zero (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, 0) :: xs) = (0 : Fin 2) >> encGuardedHalf specL xs := rfl

private theorem encL_L0_succ (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d + 1) :: xs) = (0 : Fin 2) >> encGuardedHalf specL ((.L0, d) :: xs) := by
  rw [encL_L0, encL_L0, lb_pow_0_succ]

private theorem encL_L1_zero (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, 0) :: xs) = (1 : Fin 2) >> encGuardedHalf specL xs := rfl

private theorem encL_L1_succ (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d + 1) :: xs) = (1 : Fin 2) >> encGuardedHalf specL ((.L1, d) :: xs) := by
  rw [encL_L1, encL_L1, lb_pow_1_succ]

private theorem encL_LW_zero (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, 0) :: xs) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specL xs := rfl

private theorem encL_LW_succ (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, d + 1) :: xs) =
      (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specL ((.LW, d) :: xs) := by
  rw [encL_LW, encL_LW, lb_pow_W_succ]

private theorem encR_R1_zero (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, 0) :: xs) = (1 : Fin 2) >> encGuardedHalf specR xs := rfl

private theorem encR_R1_succ (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d + 1) :: xs) = (1 : Fin 2) >> encGuardedHalf specR ((.R1, d) :: xs) := by
  rw [encR_R1, encR_R1, lb_pow_1_succ]

private theorem encR_R01_zero (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R01, 0) :: xs) = (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs := rfl

private theorem encR_R01_succ (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R01, d + 1) :: xs) =
      (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R01, d) :: xs) := by
  rw [encR_R01, encR_R01, lb_pow_01_succ]

private theorem encR_R5_zero (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R5, 0) :: xs) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specR xs := rfl

private theorem encR_R5_succ (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R5, d + 1) :: xs) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specR ((.R5, d) :: xs) := by
  rw [encR_R5, encR_R5, lb_pow_N5_succ]

private theorem encL_head_L0 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L0, d) :: xs)).head = 0 := by
  rw [encL_L0, lb_pow_0_succ, ListBlank.head_cons]

private theorem encL_head_L1 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L1, d) :: xs)).head = 1 := by
  rw [encL_L1, lb_pow_1_succ, ListBlank.head_cons]

private theorem encL_head_LW (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.LW, d) :: xs)).head = 0 := by
  rw [encL_LW, lb_pow_W_succ, ListBlank.head_cons]

private theorem encR_head_R1 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R1, d) :: xs)).head = 1 := by
  rw [encR_R1, lb_pow_1_succ, ListBlank.head_cons]

private theorem encR_head_R01 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R01, d) :: xs)).head = 0 := by
  rw [encR_R01, lb_pow_01_succ, ListBlank.head_cons]

private theorem encR_head_R5 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R5, d) :: xs)).head = 0 := by
  rw [encR_R5, lb_pow_N5_succ, ListBlank.head_cons]

private theorem encL_head_zero_of_not_L1 {xs : List (TokL × ℕ)}
    (hno : ∀ d r, xs ≠ (.L1, d) :: r) : (encGuardedHalf specL xs).head = 0 := by
  cases xs with
  | nil => rfl
  | cons a rs =>
      rcases a with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hno d rs)
      | L0 => exact encL_head_L0 d rs
      | LW => exact encL_head_LW d rs

private theorem encR_head_zero_of_not_R1 {xs : List (TokR × ℕ)}
    (hno : ∀ d r, xs ≠ (.R1, d) :: r) : (encGuardedHalf specR xs).head = 0 := by
  cases xs with
  | nil => rfl
  | cons a rs =>
      rcases a with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (hno d rs)
      | R01 => exact encR_head_R01 d rs
      | R5 => exact encR_head_R5 d rs

private theorem lb_pow0_nth (n : ℕ) (t : ListBlank (Fin 2)) (j : ℕ) :
    ((([0] : List (Fin 2)) ^ n) +> t).nth (n + j) = t.nth j := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
      rw [Nat.succ_add, lb_pow_0_succ, ListBlank.nth_succ, ListBlank.tail_cons, ih]

private theorem encL_ne_default {xs : List (TokL × ℕ)} (hv : validL xs = true) (hne : xs ≠ []) :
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
      | LW =>
          intro h
          have h2 := congrArg (fun x => x.nth 2) h
          rw [encL_LW, lb_pow_W_succ] at h2
          simp only [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons,
            default_head, default_tail] at h2
          cases h2
      | L0 =>
          cases rest with
          | nil => simp only [validL] at hv; cases hv
          | cons b rs2 =>
              rcases b with ⟨tb, kb⟩
              cases tb with
              | L0 => exfalso; exact validL_ne_head hv rfl
              | L1 =>
                  intro h
                  have hn := congrArg (fun x => x.nth (d + 1 + 0)) h
                  rw [encL_L0, lb_pow0_nth, ListBlank.nth_zero, encL_head_L1] at hn
                  have hd : (default : ListBlank (Fin 2)).nth (d + 1 + 0) = 0 := rfl
                  rw [hd] at hn; cases hn
              | LW =>
                  intro h
                  have hn := congrArg (fun x => x.nth (d + 1 + 2)) h
                  rw [encL_L0, lb_pow0_nth, encL_LW, lb_pow_W_succ] at hn
                  have hd : (default : ListBlank (Fin 2)).nth (d + 1 + 2) = 0 := rfl
                  rw [hd] at hn
                  simp only [ListBlank.nth_succ, ListBlank.nth_zero, ListBlank.head_cons, ListBlank.tail_cons] at hn
                  cases hn

private theorem encL_L0_ne_LW {d₁ d₂ : ℕ} {rs₁ rs₂ : List (TokL × ℕ)}
    (hv₁ : validL ((.L0, d₁) :: rs₁) = true) :
    encGuardedHalf specL ((.L0, d₁) :: rs₁) ≠ encGuardedHalf specL ((.LW, d₂) :: rs₂) := by
  intro h
  rw [encL_LW, lb_pow_W_succ] at h
  match d₁ with
  | 0 =>
      rw [encL_L0_zero] at h
      have ht := (cons_inj_lb h).2
      cases rs₁ with
      | nil => simp only [validL] at hv₁; cases hv₁
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L0 => exfalso; exact validL_ne_head hv₁ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L1, ListBlank.head_cons] at h0; cases h0
          | LW =>
              rw [encL_LW, lb_pow_W_succ] at ht
              have ht2 := (cons_inj_lb ht).2
              have h0 := congrArg ListBlank.head ht2
              simp only [ListBlank.head_cons] at h0; cases h0
  | 1 =>
      rw [encL_L0_succ, encL_L0_zero] at h
      have ht2 := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₁ with
      | nil => simp only [validL] at hv₁; cases hv₁
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L0 => exfalso; exact validL_ne_head hv₁ rfl
          | LW =>
              have h0 := congrArg ListBlank.head ht2
              rw [encL_head_LW, ListBlank.head_cons] at h0; cases h0
          | L1 =>
              have hbd := validL_D0_D1_bound hv₁
              have hkb : kb < 3 := by omega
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
  | d₁' + 2 =>
      rw [encL_L0_succ, encL_L0_succ] at h
      have ht2 := (cons_inj_lb (cons_inj_lb h).2).2
      have h0 := congrArg ListBlank.head ht2
      rw [encL_head_L0, ListBlank.head_cons] at h0; cases h0

private theorem encL_inj : ∀ {xs₁ xs₂ : List (TokL × ℕ)},
    validL xs₁ = true → validL xs₂ = true →
    encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, hv₂, h => absurd h.symm (encL_ne_default hv₂ (List.cons_ne_nil r rs))
  | r :: rs, [], hv₁, _, h => absurd h (encL_ne_default hv₁ (List.cons_ne_nil r rs))
  | (.L0, d₁) :: rs₁, (.L1, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_head_L0, encL_head_L1] at h0; cases h0
  | (.L1, d₁) :: rs₁, (.L0, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_head_L1, encL_head_L0] at h0; cases h0
  | (.LW, d₁) :: rs₁, (.L1, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_head_LW, encL_head_L1] at h0; cases h0
  | (.L1, d₁) :: rs₁, (.LW, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encL_head_L1, encL_head_LW] at h0; cases h0
  | (.L0, _) :: _, (.LW, _) :: _, hv₁, _, h => absurd h (encL_L0_ne_LW hv₁)
  | (.LW, _) :: _, (.L0, _) :: _, _, hv₂, h => absurd h.symm (encL_L0_ne_LW hv₂)
  | (.L0, 0) :: rs₁, (.L0, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L0_zero, encL_L0_zero] at h
      exact congrArg _ (encL_inj (validL_tail hv₁) (validL_tail hv₂) (cons_inj_lb h).2)
  | (.L0, 0) :: rs₁, (.L0, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L0_zero, encL_L0_succ] at h
      have ht := (cons_inj_lb h).2
      cases rs₁ with
      | nil => simp only [validL] at hv₁; cases hv₁
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L0 => exfalso; exact validL_ne_head hv₁ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L1, encL_head_L0] at h0; cases h0
          | LW => exact absurd ht.symm (encL_L0_ne_LW (validL_dec hv₂))
  | (.L0, d₁ + 1) :: rs₁, (.L0, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L0_succ, encL_L0_zero] at h
      have ht := (cons_inj_lb h).2
      cases rs₂ with
      | nil => simp only [validL] at hv₂; cases hv₂
      | cons b rs2' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | L0 => exfalso; exact validL_ne_head hv₂ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L0, encL_head_L1] at h0; cases h0
          | LW => exact absurd ht (encL_L0_ne_LW (validL_dec hv₁))
  | (.L0, d₁ + 1) :: rs₁, (.L0, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_L0_succ, encL_L0_succ] at h
      have heq := encL_inj (validL_dec hv₁) (validL_dec hv₂) (cons_inj_lb h).2
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]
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
  | (.LW, 0) :: rs₁, (.LW, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_LW_zero, encL_LW_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      exact congrArg _ (encL_inj (validL_tail hv₁) (validL_tail hv₂) ht)
  | (.LW, 0) :: rs₁, (.LW, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_LW_zero, encL_LW_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      cases rs₁ with
      | nil => exact absurd ht.symm (encL_ne_default (validL_dec hv₂) (List.cons_ne_nil _ _))
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | LW => exfalso; exact validL_ne_head hv₁ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_L1, encL_head_LW] at h0; cases h0
          | L0 => exact absurd ht (encL_L0_ne_LW (validL_tail hv₁))
  | (.LW, d₁ + 1) :: rs₁, (.LW, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encL_LW_succ, encL_LW_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      cases rs₂ with
      | nil => exact absurd ht (encL_ne_default (validL_dec hv₁) (List.cons_ne_nil _ _))
      | cons b rs2' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | LW => exfalso; exact validL_ne_head hv₂ rfl
          | L1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encL_head_LW, encL_head_L1] at h0; cases h0
          | L0 => exact absurd ht.symm (encL_L0_ne_LW (validL_tail hv₂))
  | (.LW, d₁ + 1) :: rs₁, (.LW, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encL_LW_succ, encL_LW_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      have heq := encL_inj (validL_dec hv₁) (validL_dec hv₂) ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]

private theorem encR_ne_default {xs : List (TokR × ℕ)} (hne : xs ≠ []) :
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
      | R01 =>
          intro h
          have h1 := congrArg (fun x => x.nth 1) h
          rw [encR_R01, lb_pow_01_succ, ListBlank.nth_succ, ListBlank.tail_cons,
            ListBlank.nth_zero, ListBlank.head_cons] at h1
          have hd : (default : ListBlank (Fin 2)).nth 1 = 0 := rfl
          rw [hd] at h1; cases h1
      | R5 =>
          intro h
          have h1 := congrArg (fun x => x.nth 1) h
          rw [encR_R5, lb_pow_N5_succ, ListBlank.nth_succ, ListBlank.tail_cons,
            ListBlank.nth_zero, ListBlank.head_cons] at h1
          have hd : (default : ListBlank (Fin 2)).nth 1 = 0 := rfl
          rw [hd] at h1; cases h1

private theorem encR_R01_ne_R5 {d₁ d₂ : ℕ} {rs₁ rs₂ : List (TokR × ℕ)}
    (hv₁ : validR ((.R01, d₁) :: rs₁) = true) :
    encGuardedHalf specR ((.R01, d₁) :: rs₁) ≠ encGuardedHalf specR ((.R5, d₂) :: rs₂) := by
  intro h
  rw [encR_R5, lb_pow_N5_succ] at h
  cases d₁ with
  | succ d₁' =>
      rw [encR_R01_succ] at h
      have ht2 := (cons_inj_lb (cons_inj_lb h).2).2
      have h0 := congrArg ListBlank.head ht2
      rw [encR_head_R01, ListBlank.head_cons] at h0; cases h0
  | zero =>
      rw [encR_R01_zero] at h
      have ht2 := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₁ with
      | nil =>
          have h0 := congrArg ListBlank.head ht2
          rw [encR_nil, default_head, ListBlank.head_cons] at h0; cases h0
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R01 => exfalso; exact validR_ne_head hv₁ rfl
          | R5 =>
              have h0 := congrArg ListBlank.head ht2
              rw [encR_head_R5, ListBlank.head_cons] at h0; cases h0
          | R1 =>
              have hkb : kb < 3 := validR_N01_N1_bound hv₁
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

private theorem encR_inj : ∀ {xs₁ xs₂ : List (TokR × ℕ)},
    validR xs₁ = true → validR xs₂ = true →
    encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], r :: rs, _, _, h => absurd h.symm (encR_ne_default (List.cons_ne_nil r rs))
  | r :: rs, [], _, _, h => absurd h (encR_ne_default (List.cons_ne_nil r rs))
  | (.R1, d₁) :: rs₁, (.R01, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_head_R1, encR_head_R01] at h0; cases h0
  | (.R01, d₁) :: rs₁, (.R1, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_head_R01, encR_head_R1] at h0; cases h0
  | (.R1, d₁) :: rs₁, (.R5, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_head_R1, encR_head_R5] at h0; cases h0
  | (.R5, d₁) :: rs₁, (.R1, d₂) :: rs₂, _, _, h => by
      have h0 := congrArg ListBlank.head h; rw [encR_head_R5, encR_head_R1] at h0; cases h0
  | (.R01, _) :: _, (.R5, _) :: _, hv₁, _, h => absurd h (encR_R01_ne_R5 hv₁)
  | (.R5, _) :: _, (.R01, _) :: _, _, hv₂, h => absurd h.symm (encR_R01_ne_R5 hv₂)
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
  | (.R01, 0) :: rs₁, (.R01, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R01_zero, encR_R01_zero] at h
      exact congrArg _ (encR_inj (validR_tail hv₁) (validR_tail hv₂) (cons_inj_lb (cons_inj_lb h).2).2)
  | (.R01, 0) :: rs₁, (.R01, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R01_zero, encR_R01_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₁ with
      | nil => exact absurd ht.symm (encR_ne_default (List.cons_ne_nil _ _))
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R01 => exfalso; exact validR_ne_head hv₁ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_R1, encR_head_R01] at h0; cases h0
          | R5 => exact absurd ht.symm (encR_R01_ne_R5 (validR_dec hv₂))
  | (.R01, d₁ + 1) :: rs₁, (.R01, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R01_succ, encR_R01_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      cases rs₂ with
      | nil => exact absurd ht (encR_ne_default (List.cons_ne_nil _ _))
      | cons b rs2' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R01 => exfalso; exact validR_ne_head hv₂ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_R01, encR_head_R1] at h0; cases h0
          | R5 => exact absurd ht (encR_R01_ne_R5 (validR_dec hv₁))
  | (.R01, d₁ + 1) :: rs₁, (.R01, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R01_succ, encR_R01_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb h).2).2
      have heq := encR_inj (validR_dec hv₁) (validR_dec hv₂) ht
      injection heq with hhd htl
      injection hhd with _ hd
      rw [hd, htl]
  | (.R5, 0) :: rs₁, (.R5, 0) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R5_zero, encR_R5_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      exact congrArg _ (encR_inj (validR_tail hv₁) (validR_tail hv₂) ht)
  | (.R5, 0) :: rs₁, (.R5, d₂ + 1) :: rs₂, hv₁, _, h => by
      rw [encR_R5_zero, encR_R5_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      cases rs₁ with
      | nil => exact absurd ht.symm (encR_ne_default (List.cons_ne_nil _ _))
      | cons b rs1' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R5 => exfalso; exact validR_ne_head hv₁ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_R1, encR_head_R5] at h0; cases h0
          | R01 => exact absurd ht (encR_R01_ne_R5 (validR_tail hv₁))
  | (.R5, d₁ + 1) :: rs₁, (.R5, 0) :: rs₂, _, hv₂, h => by
      rw [encR_R5_succ, encR_R5_zero] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      cases rs₂ with
      | nil => exact absurd ht (encR_ne_default (List.cons_ne_nil _ _))
      | cons b rs2' =>
          rcases b with ⟨tb, kb⟩
          cases tb with
          | R5 => exfalso; exact validR_ne_head hv₂ rfl
          | R1 =>
              have h0 := congrArg ListBlank.head ht
              rw [encR_head_R5, encR_head_R1] at h0; cases h0
          | R01 => exact absurd ht.symm (encR_R01_ne_R5 (validR_tail hv₂))
  | (.R5, d₁ + 1) :: rs₁, (.R5, d₂ + 1) :: rs₂, hv₁, hv₂, h => by
      rw [encR_R5_succ, encR_R5_succ] at h
      have ht := (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb (cons_inj_lb h).2).2).2).2).2).2
      have heq := encR_inj (validR_dec hv₁) (validR_dec hv₂) ht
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
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := congrArg Tape.left ht
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.right ht)
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · -- mB, mB
    have ht := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ := congrArg Tape.left ht
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.right ht)
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · -- mC, mC
    have ht := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.left ht)
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := congrArg Tape.right ht
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · have hq := congrArg Cfg.q heq; cases hq
  · -- mD, mD
    have ht := congrArg Cfg.tape heq
    have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
      listblank_eq_of_head_tail (congrArg Tape.head ht) (congrArg Tape.left ht)
    have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := congrArg Tape.right ht
    rw [encL_inj hv₁.1 hv₂.1 hL, encR_inj hv₁.2 hv₂.2 hR]

-- True Cantor nowhere density on `R` (`NoFactor [0, 0, 1]`)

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

private theorem no001_encR : ∀ (xs : List (TokR × ℕ)) (pos : ℕ),
    ¬((encGuardedHalf specR xs).nth pos = 0 ∧
      (encGuardedHalf specR xs).nth (pos + 1) = 0 ∧
      (encGuardedHalf specR xs).nth (pos + 2) = 1)
  | [], pos => by
      intro ⟨_, _, h2⟩
      have hd : (default : ListBlank (Fin 2)).nth (pos + 2) = 0 := rfl
      rw [encR_nil, hd] at h2; cases h2
  | (.R1, d) :: rs, pos => by rw [encR_R1]; exact no001_pow1 (d + 1) (no001_encR rs) pos
  | (.R01, d) :: rs, pos => by rw [encR_R01]; exact no001_pow01 (d + 1) (no001_encR rs) pos
  | (.R5, d) :: rs, pos => by rw [encR_R5]; exact no001_powN5 (d + 1) (no001_encR rs) pos

private theorem nd_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specR s.R) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  exact no001_encR s.R pos ⟨h0, h1, h2⟩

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
    ((d) {{q}}> ((a >> n))) = ⟨some q, ⟨a, d, n⟩⟩ := by
  rw [ListBlank.head_cons, ListBlank.tail_cons]

private theorem headD_cons (q : Fin 6) (a : Fin 2) (d n : ListBlank (Fin 2)) :
    (((a >> d)) <{{q}} (n)) = ⟨some q, ⟨a, d, n⟩⟩ := by
  rw [ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_headN {q : Fin 6} {a : Fin 2} {d n : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, d, n⟩⟩ = some c') :
    step target_tm ((d) {{q}}> ((a >> n))) = some c' := by
  rw [headN_cons]; exact h

private theorem step_headD {q : Fin 6} {a : Fin 2} {d n : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, d, n⟩⟩ = some c') :
    step target_tm (((a >> d)) <{{q}} (n)) = some c' := by
  rw [headD_cons]; exact h

private theorem raw_A0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨0, d, n⟩⟩ =
      some (((1 : Fin 2) >> d) {{(1 : Fin 6)}}> (n)) := rfl
private theorem raw_A1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨1, d, n⟩⟩ =
      some (((1 : Fin 2) >> d) {{(0 : Fin 6)}}> (n)) := rfl
private theorem raw_B0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, d, n⟩⟩ =
      some ((d) <{{(2 : Fin 6)}} ((1 : Fin 2) >> n)) := rfl
private theorem raw_B1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, d, n⟩⟩ =
      some ((d) <{{(5 : Fin 6)}} ((0 : Fin 2) >> n)) := rfl
private theorem raw_C0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, d, n⟩⟩ =
      some (((1 : Fin 2) >> d) {{(0 : Fin 6)}}> (n)) := rfl
private theorem raw_C1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, d, n⟩⟩ =
      some ((d) <{{(3 : Fin 6)}} ((1 : Fin 2) >> n)) := rfl
private theorem raw_D0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, d, n⟩⟩ =
      some ((d) <{{(1 : Fin 6)}} ((1 : Fin 2) >> n)) := rfl
private theorem raw_D1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, d, n⟩⟩ =
      some ((d) <{{(4 : Fin 6)}} ((1 : Fin 2) >> n)) := rfl
private theorem raw_E0 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, d, n⟩⟩ =
      some ((d) <{{(2 : Fin 6)}} ((1 : Fin 2) >> n)) := rfl
private theorem raw_E1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, d, n⟩⟩ =
      some ((d) <{{(2 : Fin 6)}} ((0 : Fin 2) >> n)) := rfl
private theorem raw_F1 (d n : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, d, n⟩⟩ =
      some (((0 : Fin 2) >> d) {{(0 : Fin 6)}}> (n)) := rfl

private theorem raw_F0_halt (d n : ListBlank (Fin 2)) :
    (step target_tm ⟨some 5, ⟨0, d, n⟩⟩).isNone = true := rfl

private theorem dir_B0 (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ⟨some 1, ⟨0, d, n⟩⟩ = some Dir.left := rfl
private theorem dir_C0 (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ⟨some 2, ⟨0, d, n⟩⟩ = some Dir.right := rfl
private theorem dir_A0 (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ⟨some 0, ⟨0, d, n⟩⟩ = some Dir.right := rfl

private theorem dir_B0_headN (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((d) {{(1 : Fin 6)}}> (((0 : Fin 2) >> n))) = some Dir.left := by
  rw [headN_cons]; exact dir_B0 d n

private theorem dir_B0_defaultN (d : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((d) {{(1 : Fin 6)}}> (default)) = some Dir.left := dir_B0 d default

private theorem dir_B0_defaultD (n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((default) <{{(1 : Fin 6)}} (n)) = some Dir.left := dir_B0 default n

private theorem dir_C0_headD (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((((0 : Fin 2) >> d)) <{{(2 : Fin 6)}} (n)) = some Dir.right := by
  rw [headD_cons]; exact dir_C0 d n

private theorem dir_C0_defaultD (n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((default) <{{(2 : Fin 6)}} (n)) = some Dir.right := dir_C0 default n

private theorem dir_A0_headN (d n : ListBlank (Fin 2)) :
    gsStepMoveDir target_tm ((d) {{(0 : Fin 6)}}> (((0 : Fin 2) >> n))) = some Dir.right := by
  rw [headN_cons]; exact dir_A0 d n

-- Live Inductive Sweep 1: `mA` sweeps `1^k` in direction `R` (`k` steps)
private theorem walk_A_1 (k : ℕ) (d n : ListBlank (Fin 2)) :
    ((d) {{(0 : Fin 6)}}> (((([1] : List (Fin 2)) ^ k) +> n))) [target_tm]⊢^{k}
      ((((([1] : List (Fin 2)) ^ k) +> d)) {{(0 : Fin 6)}}> (n)) := by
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

-- Live Inductive Sweep 2: `mB` sweeps `1^k` in direction `R` (`3 * k` steps)
private theorem step_B_1 (d n : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> d)) {{(1 : Fin 6)}}> (((1 : Fin 2) >> n))) [target_tm]⊢^{3}
      ((((1 : Fin 2) >> (0 : Fin 2) >> d)) {{(1 : Fin 6)}}> (n)) :=
  mstep_cons (step_headN (raw_B1 ((1 : Fin 2) >> d) n))
    (mstep_cons (step_headD (raw_F1 d ((0 : Fin 2) >> n)))
      (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> d) n))
        (mstep_0 _)))

private theorem walk_B_1 (k : ℕ) (d n : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> d)) {{(1 : Fin 6)}}> (((([1] : List (Fin 2)) ^ k) +> n))) [target_tm]⊢^{3 * k}
      ((((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ k) +> d))) {{(1 : Fin 6)}}> (n)) := by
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

-- Live Inductive Sweep 3: `mC` sweeps `1^(3*q)` in direction `L` (`3 * q` steps)
private theorem step_C_111 (d n : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d)) <{{(2 : Fin 6)}} (n)) [target_tm]⊢^{3}
      ((d) <{{(2 : Fin 6)}} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))) :=
  mstep_cons (step_headD (raw_C1 ((1 : Fin 2) >> (1 : Fin 2) >> d) n))
    (mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> d) ((1 : Fin 2) >> n)))
      (mstep_cons (step_headD (raw_E1 d ((1 : Fin 2) >> (1 : Fin 2) >> n)))
        (mstep_0 _)))

private theorem walk_C_111 (q : ℕ) (d n : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ (3 * q)) +> d)) <{{(2 : Fin 6)}} (n)) [target_tm]⊢^{3 * q}
      ((d) <{{(2 : Fin 6)}} (((([0, 1, 1] : List (Fin 2)) ^ q) +> n))) := by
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

-- Live Inductive Sweep 4: `mD` sweeps `1^(3*q)` in direction `L` (`3 * q` steps)
private theorem step_D_111 (d n : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d)) <{{(3 : Fin 6)}} (n)) [target_tm]⊢^{3}
      ((d) <{{(3 : Fin 6)}} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> n))) :=
  mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (1 : Fin 2) >> d) n))
    (mstep_cons (step_headD (raw_E1 ((1 : Fin 2) >> d) ((1 : Fin 2) >> n)))
      (mstep_cons (step_headD (raw_C1 d ((0 : Fin 2) >> (1 : Fin 2) >> n)))
        (mstep_0 _)))

private theorem walk_D_111 (q : ℕ) (d n : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ (3 * q)) +> d)) <{{(3 : Fin 6)}} (n)) [target_tm]⊢^{3 * q}
      ((d) <{{(3 : Fin 6)}} (((([1, 0, 1] : List (Fin 2)) ^ q) +> n))) := by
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

-- Live Inductive Sweep 5: `mD` sweeps `[0,0,1,1,1,1]^k` in direction `L` (`6 * k` steps)
private theorem step_D_W (d n : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d)) <{{(3 : Fin 6)}} (n)) [target_tm]⊢^{6}
      ((d) <{{(3 : Fin 6)}} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))) :=
  mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d) n))
    (mstep_cons (step_headD (raw_B0 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d) ((1 : Fin 2) >> n)))
      (mstep_cons (step_headD (raw_C1 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> d) ((1 : Fin 2) >> (1 : Fin 2) >> n)))
        (step_D_111 d ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))))

private theorem walk_D_W (k : ℕ) (d n : ListBlank (Fin 2)) :
    ((((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> d)) <{{(3 : Fin 6)}} (n)) [target_tm]⊢^{6 * k}
      ((d) <{{(3 : Fin 6)}} (((([1, 0, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> n))) := by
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

-- Live Inductive Sweep 6: `mA` sweeps `[0,1,1,1,1,1]^(2*m)` in direction `R` (`30 * m` steps)
private theorem step_A_N5_one (d n : ListBlank (Fin 2)) :
    ((d) {{(0 : Fin 6)}}> (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))) [target_tm]⊢^{16}
      ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d)) {{(1 : Fin 6)}}> (n)) := by
  have h1 := step_headN (raw_A0 d ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))
  have h2 := walk_B_1 5 d n
  exact mstep_cons h1 h2

private theorem step_B_N5_one (d n : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d)) {{(1 : Fin 6)}}> (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))) [target_tm]⊢^{14}
      ((((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ 1) +> d)) {{(0 : Fin 6)}}> (n)) := by
  have h5 :
      ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d)) {{(1 : Fin 6)}}> (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> n))) [target_tm]⊢^{5}
      ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> d)) {{(0 : Fin 6)}}> (((([1] : List (Fin 2)) ^ 9) +> n))) :=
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
    ((d) {{(0 : Fin 6)}}> (((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (2 * m)) +> n))) [target_tm]⊢^{30 * m}
      ((((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ m) +> d)) {{(0 : Fin 6)}}> (n)) := by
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

private theorem jblu_same_N {D D' : List (TokL × ℕ)} {N N' : List (TokR × ℕ)}
    {rdD wrD rdN wrN n : ℕ} {peelD : Bool}
    (hn : 1 ≤ n)
    (hD : HalfUpdate specL D D' rdD wrD peelD)
    (hN : HalfUpdate specR N N' rdN wrN false)
    (hrd : rdD + rdN ≤ n + 16) (hwr : wrD + wrN ≤ n + 16)
    (hmono : D' = [] ∨ guardedStackBitLen specL D ≤ guardedStackBitLen specL D')
    (hpeel : peelD = true → guardedStackBitLen specL D < guardedStackBitLen specL D') :
    UnifiedJBLU specL specR true true 0 0 0 0 D D' N N' n := by
  refine ⟨hn, rdD, wrD, rdN, wrN, peelD, false, hD, hN, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · intro ⟨_, hR⟩; cases hR.1
  · intro _; simp only [ite_true, Nat.zero_add]; exact ⟨hmono, trivial⟩
  · intro hp; left; simp only [Nat.zero_add]; exact hpeel hp
  · intro hf; cases hf

private theorem jblu_same_D {D D' : List (TokL × ℕ)} {N N' : List (TokR × ℕ)}
    {rdD wrD rdN wrN n : ℕ} {peelN : Bool}
    (hn : 1 ≤ n)
    (hD : HalfUpdate specL D D' rdD wrD false)
    (hN : HalfUpdate specR N N' rdN wrN peelN)
    (hrd : rdD + rdN ≤ n + 16) (hwr : wrD + wrN ≤ n + 16)
    (hmono : N' = [] ∨ guardedStackBitLen specR N ≤ guardedStackBitLen specR N')
    (hpeel : peelN = true → guardedStackBitLen specR N < guardedStackBitLen specR N') :
    UnifiedJBLU specL specR false false 0 0 0 0 D D' N N' n := by
  refine ⟨hn, rdD, wrD, rdN, wrN, false, peelN, hD, hN, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · intro ⟨hL, _⟩; cases hL.1
  · intro _; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact ⟨hmono, trivial⟩
  · intro hf; cases hf
  · intro hp; left; simp only [Nat.zero_add]; exact hpeel hp

private theorem jblu_flip_N_D {D D' : List (TokL × ℕ)} {N N' : List (TokR × ℕ)}
    {rdD wrD rdN wrN n : ℕ} {peelD peelN : Bool}
    (hn : 1 ≤ n)
    (hD : HalfUpdate specL D D' rdD wrD peelD)
    (hN : HalfUpdate specR N N' rdN wrN peelN)
    (hrd : rdD + rdN ≤ n + 16) (hwr : wrD + wrN ≤ n + 16)
    (hpeelD : peelD = true → guardedStackBitLen specL D < guardedStackBitLen specL D')
    (hcons : peelN = true →
      guardedStackBitLen specR N < guardedStackBitLen specR N' ∨
      guardedStackBitLen specL D + guardedStackBitLen specR N ≤
        guardedStackBitLen specL D' + guardedStackBitLen specR N') :
    UnifiedJBLU specL specR true false 0 0 0 0 D D' N N' n := by
  refine ⟨hn, rdD, wrD, rdN, wrN, peelD, peelN, hD, hN, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨hpD, hngD⟩, _⟩; exact hngD (by simp only [Nat.zero_add]; exact hpeelD hpD)
  · intro h; cases h
  · intro hp; left; simp only [Nat.zero_add]; exact hpeelD hp
  · intro hp
    rcases hcons hp with hlt | htot
    · left; simpa only [Nat.zero_add] using hlt
    · right; refine ⟨rfl, rfl, ?_⟩; simpa only [Nat.zero_add] using htot

private theorem jblu_flip_D_N {D D' : List (TokL × ℕ)} {N N' : List (TokR × ℕ)}
    {rdD wrD rdN wrN n : ℕ} {peelD peelN : Bool}
    (hn : 1 ≤ n)
    (hD : HalfUpdate specL D D' rdD wrD peelD)
    (hN : HalfUpdate specR N N' rdN wrN peelN)
    (hrd : rdD + rdN ≤ n + 16) (hwr : wrD + wrN ≤ n + 16)
    (hpeelN : peelN = true → guardedStackBitLen specR N < guardedStackBitLen specR N')
    (hcons : peelD = true →
      guardedStackBitLen specL D < guardedStackBitLen specL D' ∨
      guardedStackBitLen specL D + guardedStackBitLen specR N ≤
        guardedStackBitLen specL D' + guardedStackBitLen specR N') :
    UnifiedJBLU specL specR false true 0 0 0 0 D D' N N' n := by
  refine ⟨hn, rdD, wrD, rdN, wrN, peelD, peelN, hD, hN, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · intro ⟨_, ⟨hpN, hngN⟩⟩; exact hngN (by simp only [Nat.zero_add]; exact hpeelN hpN)
  · intro h; cases h
  · intro hp
    rcases hcons hp with hlt | htot
    · left; simpa only [Nat.zero_add] using hlt
    · right; refine ⟨rfl, rfl, ?_⟩; simpa only [Nat.zero_add] using htot
  · intro hp; left; simp only [Nat.zero_add]; exact hpeelN hp

private theorem step_pack {A B C D : Prop} (ha : A) (hbc : B ∧ C) (hd : D) : A ∧ B ∧ C ∧ D :=
  ⟨ha, hbc.1, hbc.2, hd⟩

private def consR1Opt (k : ℕ) : List (TokR × ℕ) :=
  match k with
  | 0 => []
  | k' + 1 => [(.R1, k')]

-- Helper for `mB` on `(.L1, k + 1) :: restD`
private theorem halfUpdate_mB_L1_succ (d k : ℕ) {restD : List (TokL × ℕ)}
    (hv : validL ((.L1, k + 1) :: restD) = true) :
    ∃ rd wr peel, rd ≤ 5 ∧ wr ≤ d + 6 ∧
      HalfUpdate specL ((.L1, k + 1) :: restD)
        (pushL1 1 (pushL0 (d + 1) ((.L1, k) :: restD))) rd wr peel ∧
      guardedStackBitLen specL ((.L1, k + 1) :: restD) <
        guardedStackBitLen specL (pushL1 1 (pushL0 (d + 1) ((.L1, k) :: restD))) := by
  have hbl : guardedStackBitLen specL (pushL1 1 (pushL0 (d + 1) ((.L1, k) :: restD))) =
      1 + (d + 1) + (k + 1 + guardedStackBitLen specL restD) := by
    rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ (List.cons_ne_nil _ _)]
    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]; omega
  have hbl_lt : guardedStackBitLen specL ((.L1, k + 1) :: restD) <
      guardedStackBitLen specL (pushL1 1 (pushL0 (d + 1) ((.L1, k) :: restD))) := by
    rw [hbl]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]; omega
  cases d with
  | zero =>
      refine ⟨1, 2, decide (k < k + 1 ∧ 2 ≤ k + 1), by omega, by omega, ?_, hbl_lt⟩
      exact Or.inr ⟨[], [(.L1, 0), (.L0, 0)], .L1, k + 1, k, restD, rfl, rfl, by decide,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
          List.length_cons, List.length_nil]; omega, rfl⟩
  | succ d' =>
      match k with
      | 0 =>
          refine ⟨1, d' + 3, false, by omega, by omega, ?_, hbl_lt⟩
          exact Or.inr ⟨[], [(.L1, 0), (.L0, d' + 1)], .L1, 1, 0, restD, rfl, rfl, by decide,
            by decide,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
              List.length_cons, List.length_nil]; omega, rfl⟩
      | 1 =>
          refine ⟨1, d' + 3, true, by omega, by omega, ?_, hbl_lt⟩
          exact Or.inr ⟨[], [(.L1, 0), (.L0, d' + 1)], .L1, 2, 1, restD, rfl, rfl, by decide,
            by decide,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
              List.length_cons, List.length_nil]; omega, rfl⟩
      | 2 =>
          refine ⟨1, d' + 3, true, by omega, by omega, ?_, hbl_lt⟩
          exact Or.inr ⟨[], [(.L1, 0), (.L0, d' + 1)], .L1, 3, 2, restD, rfl, rfl, by decide,
            by decide,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
              List.length_cons, List.length_nil]; omega, rfl⟩
      | 3 =>
          have hbody : HalfUpdate specL ((.L1, 4) :: restD) (pushLW 1 restD) 5 6 false := by
            have h1 := hu_prepend_u specL [(.L1, 4)] (halfUpdate_pushLW 1 restD)
            simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using h1
          have h2 := hu_cons_L0_body d' (pushLW 1 restD) hbody
          have h3 := hu_prepend_v specL [(.L1, 0)] h2
          refine ⟨5, 1 + (d' + 6), false, by omega, by omega, ?_, hbl_lt⟩
          rw [pushL1_pushL0_eq]
          simp only [pushL0, pushL1]
          simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using h3
      | j + 4 =>
          have hno : ∀ k' r', restD ≠ (.L1, k') :: r' := by
            intro k' r' heq; subst heq; exact validL_ne_head hv rfl
          have hpush1 : pushL1 (j + 1) restD = (.L1, j) :: restD := by
            cases restD with
            | nil => rfl
            | cons a as =>
                rcases a with ⟨ta, da⟩
                cases ta with
                | L1 => exact absurd rfl (hno da as)
                | L0 => rfl
                | LW => rfl
          have hbody : HalfUpdate specL ((.L1, j + 5) :: restD)
              ((.LW, 0) :: (.L1, j) :: restD) 5 6 true :=
            Or.inr ⟨[], [(.LW, 0)], .L1, j + 5, j, restD, rfl, rfl, by decide,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                List.length_cons, List.length_nil]; omega,
              by symm; simp only [decide_eq_true_eq]; omega⟩
          have h2 := hu_cons_L0_body d' ((.LW, 0) :: (.L1, j) :: restD) hbody
          have h3 := hu_prepend_v specL [(.L1, 0)] h2
          refine ⟨5, 1 + (d' + 6), true, by omega, by omega, ?_, hbl_lt⟩
          rw [pushL1_pushL0_eq]
          simp only [pushL0]; rw [hpush1]; simp only [pushLW]
          simpa only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] using h3

-- Helper for `mD` / `mC` popping `(.L1, d + 2)` -> `consL1Rem ((d + 3) % 3) restD`
private theorem halfUpdate_pop_L1_rem (d : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpdate specL ((.L1, d + 2) :: rest) (consL1Rem ((d + 3) % 3) rest)
      (d + 3) ((d + 3) % 3) false := by
  cases hrem : (d + 3) % 3 with
  | zero =>
      exact Or.inl ⟨[(.L1, d + 2)], [], rest, rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl, rfl⟩
  | succ r =>
      exact Or.inl ⟨[(.L1, d + 2)], [(.L1, r)], rest, rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero],
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl⟩

-- Helper for `mD` popping `(.L0, 0)`/`(.L0, 1)` before `(.L1, k₁)` -> `consL1Rem (k₁ % 3) rest`
private theorem halfUpdate_pop_prefix_L1_rem (pfx : List (TokL × ℕ)) (k₁ : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpdate specL (pfx ++ (.L1, k₁) :: rest) (consL1Rem (k₁ % 3) rest)
      (guardedStackBitLen specL pfx + (k₁ + 1)) (k₁ % 3) false := by
  cases hrem : k₁ % 3 with
  | zero =>
      refine Or.inl ⟨pfx ++ [(.L1, k₁)], [], rest, by rw [List.append_assoc]; rfl, rfl, ?_, rfl, rfl⟩
      rw [stackLen_append]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero]
  | succ r =>
      refine Or.inl ⟨pfx ++ [(.L1, k₁)], [(.L1, r)], rest, by rw [List.append_assoc]; rfl, rfl, ?_, ?_, rfl⟩
      · rw [stackLen_append]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero]
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero]

private theorem step_mA_sound (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (hD : validL D = true) (hN : validR N = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hst : stepStack ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)) = some s') :
    evalOneSidedValid guardSpec (s') = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) (modeIsRight (s').mode)
        (gsEffCushionLen specL (modePfxL ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).L)
        (gsEffCushionLen specR (modePfxR ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).R)
        (gsEffCushionLen specL (modePfxL (s').mode) (s').L)
        (gsEffCushionLen specR (modePfxR (s').mode) (s').R)
        ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).L (s').L ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).R (s').R n ∧
      (modeIsRight ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode = true → modeIsRight (s').mode = false →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR))) n Dir.left) ∧
      (modeIsRight ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode = false → modeIsRight (s').mode = true →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR))) n Dir.right) ∧
      ((evalStackCfg ((⟨.mA, D, N⟩ : GuardedStackState StackMode TokL TokR))) [target_tm]⊢^{n} evalStackCfg (s')) := by
  cases N with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 1 hD, rfl⟩, 1, step_pack ?_ ?_ ?_⟩
      · exact jblu_same_N (by omega) (halfUpdate_pushL1 1 D) (hu_refl specR [])
          (by omega) (by omega) (Or.inr (by rw [bitlen_pushL1]; omega)) (by simp)
      · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
      · simp only [evalStackCfg, encR_nil, enc_pushL1, list_pow_one]
        exact mstep_cons (raw_A0 (encGuardedHalf specL D) default) (mstep_0 _)
  | cons r restN =>
      rcases r with ⟨t, d⟩
      cases t with
      | R1 =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 (d + 1) hD, validR_tail hN⟩,
            d + 1, step_pack ?_ ?_ ?_⟩
          · have huN : HalfUpdate specR ((.R1, d) :: restN) restN (d + 1) 0 false :=
              Or.inl ⟨[(.R1, d)], [], restN, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl, rfl⟩
            exact jblu_same_N (by omega) (halfUpdate_pushL1 (d + 1) D) huN
              (by omega) (by omega) (Or.inr (by rw [bitlen_pushL1]; omega)) (by simp)
          · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
          · simp only [evalStackCfg, encR_R1, enc_pushL1]
            exact walk_A_1 (d + 1) (encGuardedHalf specL D) (encGuardedHalf specR restN)
      | R01 =>
          cases d with
          | zero =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              rcases halfUpdate_pushL1_pushL0 0 0 hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hpeelD⟩
              refine ⟨(evalValid_iff _).mpr
                ⟨validL_pushL1 1 (validL_pushL0 1 hD), validR_tail hN⟩,
                4, step_pack ?_ ?_ ?_⟩
              · have huN : HalfUpdate specR ((.R01, 0) :: restN) restN 2 0 false :=
                  Or.inl ⟨[(.R01, 0)], [], restN, rfl, rfl,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, Nat.add_zero], rfl, rfl⟩
                refine jblu_same_N (by omega) huD huN (by omega) (by omega) ?_ ?_
                · cases D with
                  | nil => exact Or.inr (by rw [bitlen_pushL1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                  | cons _ _ =>
                      exact Or.inr (by rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ (List.cons_ne_nil _ _)]; omega)
                · intro hp
                  have hne := hpeelD hp
                  rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ hne]; omega
              · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
              · simp only [evalStackCfg, encR_R01_zero, enc_pushL1, enc_pushL0, list_pow_one]
                exact mstep_cons (step_headN (raw_A0 (encGuardedHalf specL D) ((1 : Fin 2) >> encGuardedHalf specR restN)))
                  (mstep_cons (step_headN (raw_B1 ((1 : Fin 2) >> encGuardedHalf specL D) (encGuardedHalf specR restN)))
                    (mstep_cons (step_headD (raw_F1 (encGuardedHalf specL D) ((0 : Fin 2) >> encGuardedHalf specR restN)))
                      (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> encGuardedHalf specL D) (encGuardedHalf specR restN)))
                        (mstep_0 _))))
          | succ d' =>
              -- `(.R01, d' + 1) :: restN`
              have hvTail : validR (decTail .R01 d' restN) = true := by
                cases d' with
                | zero => exact validR_tail hN
                | succ d'' => exact validR_dec (validR_dec hN)
              have hEncTail : encGuardedHalf specR ((.R01, d' + 1) :: restN) =
                  (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                    encGuardedHalf specR (decTail .R01 d' restN) := by
                cases d' with
                | zero => rw [encR_R01_succ, encR_R01_zero]; rfl
                | succ d'' => rw [encR_R01_succ, encR_R01_succ]; rfl
              have huN_of : ∀ k : ℕ, ∃ rdN wrN peelN, rdN ≤ 4 ∧ wrN ≤ k ∧
                  HalfUpdate specR ((.R01, d' + 1) :: restN)
                    (pushR1 k (decTail .R01 d' restN)) rdN wrN peelN ∧
                  guardedStackBitLen specR (pushR1 k (decTail .R01 d' restN)) + 4 =
                    k + guardedStackBitLen specR ((.R01, d' + 1) :: restN) := by
                intro k
                cases d' with
                | zero =>
                    have h1 := hu_prepend_u specR [(.R01, 1)] (halfUpdate_pushR1 k restN)
                    refine ⟨4, k, false, by omega, by omega, ?_, ?_⟩
                    · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, Nat.add_zero] using h1
                    · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]; omega
                | succ d'' =>
                    have hpush : pushR1 k ((.R01, d'') :: restN) =
                        consR1Opt k ++ ((.R01, d'') :: restN) := by
                      cases k <;> rfl
                    refine ⟨4, k, decide (d'' < d'' + 2 ∧ 2 ≤ d'' + 2), by omega, by omega, ?_, ?_⟩
                    · change HalfUpdate specR ((.R01, d'' + 2) :: restN) (pushR1 k ((.R01, d'') :: restN)) _ _ _
                      rw [hpush]
                      exact Or.inr ⟨[], consR1Opt k, .R01, d'' + 2, d'', restN,
                        rfl, rfl, by decide,
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                        by cases k with
                          | zero => simp only [consR1Opt, guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega
                          | succ k' => simp only [consR1Opt, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                              List.length_cons, List.length_nil]; omega, rfl⟩
                    · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]; omega
              cases D with
              | nil =>
                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                  rcases huN_of 5 with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, hblN⟩
                  have h7 : ((default) {{(0 : Fin 6)}}> (encGuardedHalf specR ((.R01, d' + 1) :: restN))) [target_tm]⊢^{7}
                        ((default) <{{(1 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decTail .R01 d' restN)))) := by
                    rw [hEncTail]
                    have h1 := step_headN (raw_A0 (default : ListBlank (Fin 2)) ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specR (decTail .R01 d' restN)))
                    have h2 := step_headN (raw_B1 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) ((0 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specR (decTail .R01 d' restN)))
                    have h3 := step_headD (raw_F1 (default : ListBlank (Fin 2)) ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specR (decTail .R01 d' restN)))
                    rw [zero_cons_default_lb] at h3
                    have h4 := step_headN (raw_A0 (default : ListBlank (Fin 2)) ((0 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specR (decTail .R01 d' restN)))
                    have h5 := step_headN (raw_B0 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) ((1 : Fin 2) >>
                      encGuardedHalf specR (decTail .R01 d' restN)))
                    have h6 := step_headD (raw_C1 (default : ListBlank (Fin 2)) ((1 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specR (decTail .R01 d' restN)))
                    have h7' := raw_D0 (default : ListBlank (Fin 2)) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specR (decTail .R01 d' restN))
                    exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7' (mstep_0 _)))))))
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR1 5 hvTail⟩,
                    8, step_pack ?_ ?_ ?_⟩
                  · exact jblu_flip_N_D (by omega) (hu_refl specL []) huN (by omega) (by omega)
                      (by simp) (fun _ => Or.inl (by omega))
                  · refine ⟨fun _ _ => ⟨_, h7, dir_B0_defaultD _⟩, fun h _ => absurd h (by decide)⟩
                  · simp only [evalStackCfg, encL_nil, enc_pushR1]
                    have h8 := raw_B0 (default : ListBlank (Fin 2)) ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                      encGuardedHalf specR (decTail .R01 d' restN))
                    exact mstep_add h7 (mstep_cons h8 (mstep_0 _))
              | cons rD restD =>
                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                  rcases halfUpdate_pushL1_pushL0 0 0 hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, _⟩
                  rcases huN_of 2 with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, hblN⟩
                  have hblD : guardedStackBitLen specL (pushL1 1 (pushL0 1 (rD :: restD))) =
                      2 + guardedStackBitLen specL (rD :: restD) := by
                    rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ (List.cons_ne_nil _ _)]; omega
                  have h4 : ((encGuardedHalf specL (rD :: restD)) {{(0 : Fin 6)}}> (encGuardedHalf specR ((.R01, d' + 1) :: restN))) [target_tm]⊢^{4}
                        ((((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (rD :: restD))) {{(1 : Fin 6)}}> (((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decTail .R01 d' restN)))) := by
                    rw [hEncTail]
                    exact mstep_cons (step_headN (raw_A0 (encGuardedHalf specL (rD :: restD))
                        ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                          encGuardedHalf specR (decTail .R01 d' restN))))
                      (mstep_cons (step_headN (raw_B1 ((1 : Fin 2) >> encGuardedHalf specL (rD :: restD))
                          ((0 : Fin 2) >> (1 : Fin 2) >>
                            encGuardedHalf specR (decTail .R01 d' restN))))
                        (mstep_cons (step_headD (raw_F1 (encGuardedHalf specL (rD :: restD))
                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
                              encGuardedHalf specR (decTail .R01 d' restN))))
                          (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> encGuardedHalf specL (rD :: restD))
                              ((0 : Fin 2) >> (1 : Fin 2) >>
                                encGuardedHalf specR (decTail .R01 d' restN))))
                            (mstep_0 _))))
                  refine ⟨(evalValid_iff _).mpr
                    ⟨validL_pushL1 1 (validL_pushL0 1 hD), validR_pushR1 2 hvTail⟩,
                    5, step_pack ?_ ?_ ?_⟩
                  · exact jblu_flip_N_D (by omega) huD huN (by omega) (by omega)
                      (fun _ => by omega) (fun _ => Or.inr (by omega))
                  · refine ⟨fun _ _ => ⟨_, h4, dir_B0_headN _ _⟩, fun h _ => absurd h (by decide)⟩
                  · simp only [evalStackCfg, enc_pushL1, enc_pushL0, enc_pushR1, list_pow_one]
                    exact mstep_add h4 (mstep_cons (step_headN (raw_B0
                      ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (rD :: restD))
                      ((1 : Fin 2) >> encGuardedHalf specR (decTail .R01 d' restN)))) (mstep_0 _))
      | R5 =>
          simp only [stepStack] at hst
          by_cases hpar : (d + 1) % 2 = 0
          · have hbeq : ((d + 1) % 2 == 0) = true := beq_iff_eq.mpr hpar
            simp only [hbeq, ite_true, Option.some.injEq] at hst; subst hst; dsimp only
            have hhalf_pos : 1 ≤ (d + 1) / 2 := by omega
            obtain ⟨m, hm⟩ : ∃ m, (d + 1) / 2 = m + 1 := ⟨(d + 1) / 2 - 1, by omega⟩
            have hd_eq : d + 1 = 2 * (m + 1) := by omega
            rcases halfUpdate_pushL10_00_rep m hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hpeelD⟩
            have huN : HalfUpdate specR ((.R5, d) :: restN) restN (6 * (d + 1)) 0 false :=
              Or.inl ⟨[(.R5, d)], [], restN, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5, Nat.add_zero], rfl, rfl⟩
            refine ⟨(evalValid_iff _).mpr
              ⟨validL_pushL10_00_rep _ hD, validR_tail hN⟩,
              30 * (m + 1), step_pack ?_ ?_ ?_⟩
            · rw [hm]
              refine jblu_same_N (by omega) huD huN (by omega) (by omega) ?_ ?_
              · cases D with
                | nil => exact Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                | cons _ _ => exact Or.inr (by rw [bitlen_pushL10_00_rep_ne_nil _ (List.cons_ne_nil _ _)]; omega)
              · intro hp; rw [bitlen_pushL10_00_rep_ne_nil _ (hpeelD hp)]; omega
            · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
            · rw [hm]
              simp only [evalStackCfg, encR_R5, hd_eq, enc_pushL10_00_rep]
              exact walk_A_N5_pair (m + 1) (encGuardedHalf specL D) (encGuardedHalf specR restN)
          · have hbeq : ((d + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr hpar
            simp only [hbeq, Bool.false_eq_true, ite_false, Option.some.injEq] at hst; subst hst; dsimp only
            set m := (d + 1) / 2
            have hd_eq : d + 1 = 2 * m + 1 := by omega
            rcases halfUpdate_pushL10_00_rep_odd m hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hpeelD⟩
            have huN : HalfUpdate specR ((.R5, d) :: restN) restN (6 * (d + 1)) 0 false :=
              Or.inl ⟨[(.R5, d)], [], restN, rfl, rfl,
                by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5, Nat.add_zero], rfl, rfl⟩
            refine ⟨(evalValid_iff _).mpr
              ⟨validL_pushL1 1 (validL_pushL0 5 (validL_pushL10_00_rep m hD)), validR_tail hN⟩,
              30 * m + 16, step_pack ?_ ?_ ?_⟩
            · refine jblu_same_N (by omega) huD huN (by omega) (by omega) ?_ ?_
              · cases D with
                | nil => exact Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega)
                | cons rD restD =>
                    have hne : pushL10_00_rep m (rD :: restD) ≠ [] := by
                      cases m with
                      | zero => exact List.cons_ne_nil _ _
                      | succ m' => rw [pushL10_00_rep_closed]; exact List.cons_ne_nil _ _
                    rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ hne,
                      bitlen_pushL10_00_rep_ne_nil _ (List.cons_ne_nil _ _)]
                    exact Or.inr (by omega)
              · intro hp
                have hneD := hpeelD hp
                have hne : pushL10_00_rep m D ≠ [] := by
                  cases m with
                  | zero => exact hneD
                  | succ m' => rw [pushL10_00_rep_closed]; exact List.cons_ne_nil _ _
                rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ hne, bitlen_pushL10_00_rep_ne_nil _ hneD]
                omega
            · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
            · simp only [evalStackCfg, encR_R5, hd_eq, enc_pushL1, enc_pushL0, enc_pushL10_00_rep, list_pow_one]
              rw [list_pow_add ([0, 1, 1, 1, 1, 1] : List (Fin 2)) (2 * m) 1, append_assoc_lb, list_pow_one]
              have h1 := walk_A_N5_pair m (encGuardedHalf specL D)
                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                  encGuardedHalf specR restN)
              have h2 := step_A_N5_one
                ((([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] : List (Fin 2)) ^ m) +> encGuardedHalf specL D)
                (encGuardedHalf specR restN)
              exact mstep_add h1 h2

private theorem step_mB_sound (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (hD : validL D = true) (hN : validR N = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hst : stepStack ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)) = some s') :
    evalOneSidedValid guardSpec (s') = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) (modeIsRight (s').mode)
        (gsEffCushionLen specL (modePfxL ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).L)
        (gsEffCushionLen specR (modePfxR ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).R)
        (gsEffCushionLen specL (modePfxL (s').mode) (s').L)
        (gsEffCushionLen specR (modePfxR (s').mode) (s').R)
        ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).L (s').L ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).R (s').R n ∧
      (modeIsRight ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode = true → modeIsRight (s').mode = false →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR))) n Dir.left) ∧
      (modeIsRight ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode = false → modeIsRight (s').mode = true →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR))) n Dir.right) ∧
      ((evalStackCfg ((⟨.mB, D, N⟩ : GuardedStackState StackMode TokL TokR))) [target_tm]⊢^{n} evalStackCfg (s')) := by
  cases N with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      refine ⟨(evalValid_iff _).mpr ⟨hD, rfl⟩, 1, step_pack ?_ ?_ ?_⟩
      · exact jblu_flip_N_D (by omega) (hu_refl specL D) (halfUpdate_pushR1 1 [])
          (by omega) (by omega) (by simp) (by simp)
      · exact ⟨fun _ _ => ⟨_, mstep_0 _, dir_B0_defaultN _⟩, fun h _ => absurd h (by decide)⟩
      · simp only [evalStackCfg, encR_nil, encR_R1_zero]
        exact mstep_cons (raw_B0 (encGuardedHalf specL D) default) (mstep_0 _)
  | cons r restN =>
      rcases r with ⟨t, d⟩
      cases t with
      | R01 =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hvTail : validR (decTail .R01 d restN) = true := by
            cases d with
            | zero => exact validR_tail hN
            | succ d' => exact validR_dec hN
          have huN : ∃ rdN wrN peelN, rdN ≤ 2 ∧ wrN ≤ 2 ∧
              HalfUpdate specR ((.R01, d) :: restN)
                (pushR1 2 (decTail .R01 d restN)) rdN wrN peelN ∧
              guardedStackBitLen specR ((.R01, d) :: restN) =
                guardedStackBitLen specR (pushR1 2 (decTail .R01 d restN)) := by
            cases d with
            | zero =>
                have h1 := hu_prepend_u specR [(.R01, 0)] (halfUpdate_pushR1 2 restN)
                refine ⟨2, 2, false, by omega, by omega, ?_, ?_⟩
                · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01, Nat.add_zero] using h1
                · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]
            | succ d' =>
                refine ⟨2, 2, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
                · exact Or.inr ⟨[], [(.R1, 1)], .R01, d' + 1, d', restN, rfl, rfl, by decide,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                      List.length_cons, List.length_nil]; omega, rfl⟩
                · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R01]; omega
          rcases huN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN', hblN⟩
          refine ⟨(evalValid_iff _).mpr ⟨hD, validR_pushR1 2 hvTail⟩,
            1, step_pack ?_ ?_ ?_⟩
          · exact jblu_flip_N_D (by omega) (hu_refl specL D) huN' (by omega) (by omega)
              (by simp) (fun _ => Or.inr (by omega))
          · exact ⟨fun _ _ => ⟨_, mstep_0 _, by simp only [evalStackCfg, encR_R01, lb_pow_01_succ]; exact dir_B0_headN _ _⟩, fun h _ => absurd h (by decide)⟩
          · simp only [evalStackCfg, enc_pushR1]
            cases d with
            | zero =>
                rw [encR_R01_zero]
                exact mstep_cons (step_headN (raw_B0 (encGuardedHalf specL D) ((1 : Fin 2) >> encGuardedHalf specR restN))) (mstep_0 _)
            | succ d' =>
                rw [encR_R01_succ]
                exact mstep_cons (step_headN (raw_B0 (encGuardedHalf specL D) ((1 : Fin 2) >> encGuardedHalf specR ((.R01, d') :: restN)))) (mstep_0 _)
      | R5 =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hvTail : validR (decTail .R5 d restN) = true := by
            cases d with
            | zero => exact validR_tail hN
            | succ d' => exact validR_dec hN
          have huN : ∃ rdN wrN peelN, rdN ≤ 6 ∧ wrN ≤ 6 ∧
              HalfUpdate specR ((.R5, d) :: restN)
                (pushR1 6 (decTail .R5 d restN)) rdN wrN peelN ∧
              guardedStackBitLen specR ((.R5, d) :: restN) =
                guardedStackBitLen specR (pushR1 6 (decTail .R5 d restN)) := by
            cases d with
            | zero =>
                have h1 := hu_prepend_u specR [(.R5, 0)] (halfUpdate_pushR1 6 restN)
                refine ⟨6, 6, false, by omega, by omega, ?_, ?_⟩
                · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5, Nat.add_zero] using h1
                · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5]
            | succ d' =>
                refine ⟨6, 6, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
                · exact Or.inr ⟨[], [(.R1, 5)], .R5, d' + 1, d', restN, rfl, rfl, by decide,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length_cons, List.length_nil]; omega,
                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR,
                      List.length_cons, List.length_nil]; omega, rfl⟩
                · simp only [decTail, bitlen_pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R5]; omega
          rcases huN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN', hblN⟩
          refine ⟨(evalValid_iff _).mpr ⟨hD, validR_pushR1 6 hvTail⟩,
            1, step_pack ?_ ?_ ?_⟩
          · exact jblu_flip_N_D (by omega) (hu_refl specL D) huN' (by omega) (by omega)
              (by simp) (fun _ => Or.inr (by omega))
          · exact ⟨fun _ _ => ⟨_, mstep_0 _, by simp only [evalStackCfg, encR_R5, lb_pow_N5_succ]; exact dir_B0_headN _ _⟩, fun h _ => absurd h (by decide)⟩
          · simp only [evalStackCfg, enc_pushR1]
            cases d with
            | zero =>
                rw [encR_R5_zero]
                exact mstep_cons (step_headN (raw_B0 (encGuardedHalf specL D)
                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR restN))) (mstep_0 _)
            | succ d' =>
                rw [encR_R5_succ]
                exact mstep_cons (step_headN (raw_B0 (encGuardedHalf specL D)
                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR ((.R5, d') :: restN)))) (mstep_0 _)
      | R1 =>
          cases D with
          | nil => simp only [stepStack] at hst; cases hst
          | cons rD restD =>
              rcases rD with ⟨tD, kD⟩
              cases tD with
              | L0 => simp only [stepStack] at hst; cases hst
              | LW => simp only [stepStack] at hst; cases hst
              | L1 =>
                  have huN : HalfUpdate specR ((.R1, d) :: restN) restN (d + 1) 0 false :=
                    Or.inl ⟨[(.R1, d)], [], restN, rfl, rfl,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl, rfl⟩
                  cases kD with
                  | zero =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      rcases halfUpdate_pushL1_pushL0 0 d (validL_tail hD) with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hpeelD⟩
                      have huD := hu_prepend_u specL [(.L1, 0)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_pushL1 1 (validL_pushL0 (d + 1) (validL_tail hD)), validR_tail hN⟩,
                        3 * (d + 1), step_pack ?_ ?_ ?_⟩
                      · refine jblu_same_N (by omega) huD huN (by omega) (by omega) ?_ ?_
                        · cases restD with
                          | nil => exact Or.inr (by simp only [pushL0, pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]; omega)
                          | cons _ _ =>
                              rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ (List.cons_ne_nil _ _)]
                              exact Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]; omega)
                        · intro hp
                          have hne := hpeelD hp
                          rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ hne]
                          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]; omega
                      · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encL_L1_zero, encR_R1, enc_pushL1, enc_pushL0, list_pow_one]
                        exact walk_B_1 (d + 1) (encGuardedHalf specL restD) (encGuardedHalf specR restN)
                  | succ k' =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      rcases halfUpdate_mB_L1_succ d k' hD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hltD⟩
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_pushL1 1 (validL_pushL0 (d + 1) (validL_dec hD)), validR_tail hN⟩,
                        3 * (d + 1), step_pack ?_ ?_ ?_⟩
                      · exact jblu_same_N (by omega) huD huN (by omega) (by omega)
                          (Or.inr (by omega)) (fun _ => hltD)
                      · exact ⟨fun _ h => absurd h (by decide), fun h _ => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encL_L1_succ, encR_R1, enc_pushL1, enc_pushL0, list_pow_one]
                        exact walk_B_1 (d + 1) (encGuardedHalf specL ((.L1, k') :: restD)) (encGuardedHalf specR restN)

-- Helper: `HalfUpdate` for `(.LW, d) :: rest` -> `pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d rest)))`
private theorem halfUpdate_pop_LW_to_101111 (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr peel, rd ≤ 6 ∧ wr ≤ 6 ∧
      HalfUpdate specL ((.LW, d) :: rest) (pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d rest)))) rd wr peel ∧
      guardedStackBitLen specL ((.LW, d) :: rest) =
        guardedStackBitLen specL (pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d rest)))) := by
  cases d with
  | zero =>
      change ∃ rd wr peel, rd ≤ 6 ∧ wr ≤ 6 ∧
        HalfUpdate specL ((.LW, 0) :: rest) (pushL1 1 (pushL0 1 (pushL1 4 rest))) rd wr peel ∧
        guardedStackBitLen specL ((.LW, 0) :: rest) =
          guardedStackBitLen specL (pushL1 1 (pushL0 1 (pushL1 4 rest)))
      rw [pushL1_pushL0_pushL1_eq]
      have h1 := hu_prepend_u specL [(.LW, 0)] (hu_prepend_v specL [(.L1, 0), (.L0, 0)] (halfUpdate_pushL1 4 rest))
      refine ⟨6, 6, false, by omega, by omega, ?_, ?_⟩
      · simpa only [List.singleton_append, List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
          frameLenL_LW, frameLenL_L1, frameLenL_L0, Nat.add_zero] using h1
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW, frameLenL_L1, frameLenL_L0, bitlen_pushL1]; omega
  | succ d' =>
      refine ⟨6, 6, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
      · exact Or.inr ⟨[], [(.L1, 0), (.L0, 0), (.L1, 3)], .LW, d' + 1, d', rest, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
            List.length_cons, List.length_nil]; omega, rfl⟩
      · change guardedStackBitLen specL ((.LW, d' + 1) :: rest) =
          guardedStackBitLen specL ((.L1, 0) :: (.L0, 0) :: (.L1, 3) :: (.LW, d') :: rest)
        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW, frameLenL_L1, frameLenL_L0]; omega

-- Helper: `HalfUpdate` for `(.LW, d) :: rest` -> `pushL1 5 (decTail .LW d rest)`
private theorem halfUpdate_pop_LW_to_11111 (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr peel, rd ≤ 6 ∧ wr ≤ 5 ∧
      HalfUpdate specL ((.LW, d) :: rest) (pushL1 5 (decTail .LW d rest)) rd wr peel ∧
      guardedStackBitLen specL ((.LW, d) :: rest) =
        1 + guardedStackBitLen specL (pushL1 5 (decTail .LW d rest)) := by
  cases d with
  | zero =>
      have h1 := hu_prepend_u specL [(.LW, 0)] (halfUpdate_pushL1 5 rest)
      refine ⟨6, 5, false, by omega, by omega, ?_, ?_⟩
      · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW, Nat.add_zero] using h1
      · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW]; omega
  | succ d' =>
      refine ⟨6, 5, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
      · exact Or.inr ⟨[], [(.L1, 4)], .LW, d' + 1, d', rest, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
            List.length_cons, List.length_nil]; omega, rfl⟩
      · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW]; omega

-- Helper: `HalfUpdate` for `(.L0, d) :: rest` -> `pushL1 1 (decTail .L0 d rest)`
private theorem halfUpdate_pop_L0_to_1 (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr peel, rd ≤ 1 ∧ wr ≤ 1 ∧
      HalfUpdate specL ((.L0, d) :: rest) (pushL1 1 (decTail .L0 d rest)) rd wr peel ∧
      guardedStackBitLen specL ((.L0, d) :: rest) =
        guardedStackBitLen specL (pushL1 1 (decTail .L0 d rest)) := by
  cases d with
  | zero =>
      have h1 := hu_prepend_u specL [(.L0, 0)] (halfUpdate_pushL1 1 rest)
      refine ⟨1, 1, false, by omega, by omega, ?_, ?_⟩
      · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero] using h1
      · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]
  | succ d' =>
      refine ⟨1, 1, decide (d' < d' + 1 ∧ 2 ≤ d' + 1), by omega, by omega, ?_, ?_⟩
      · exact Or.inr ⟨[], [(.L1, 0)], .L0, d' + 1, d', rest, rfl, rfl, by decide,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
            List.length_cons, List.length_nil]; omega, rfl⟩
      · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]; omega

private theorem step_mC_sound (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (hD : validL D = true) (hN : validR N = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hst : stepStack ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)) = some s') :
    evalOneSidedValid guardSpec (s') = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) (modeIsRight (s').mode)
        (gsEffCushionLen specL (modePfxL ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).L)
        (gsEffCushionLen specR (modePfxR ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).R)
        (gsEffCushionLen specL (modePfxL (s').mode) (s').L)
        (gsEffCushionLen specR (modePfxR (s').mode) (s').R)
        ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).L (s').L ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).R (s').R n ∧
      (modeIsRight ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode = true → modeIsRight (s').mode = false →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR))) n Dir.left) ∧
      (modeIsRight ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode = false → modeIsRight (s').mode = true →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR))) n Dir.right) ∧
      ((evalStackCfg ((⟨.mC, D, N⟩ : GuardedStackState StackMode TokL TokR))) [target_tm]⊢^{n} evalStackCfg (s')) := by
  cases D with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      refine ⟨(evalValid_iff _).mpr ⟨rfl, hN⟩, 1, step_pack ?_ ?_ ?_⟩
      · exact jblu_flip_D_N (by omega) (halfUpdate_pushL1 1 []) (hu_refl specR N)
          (by omega) (by omega) (by simp) (by simp)
      · exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, mstep_0 _, dir_C0_defaultD _⟩⟩
      · simp only [evalStackCfg, encL_nil, encL_L1_zero]
        exact mstep_cons (raw_C0 default (encGuardedHalf specR N)) (mstep_0 _)
  | cons r restD =>
      rcases r with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hvTail : validL (decTail .L0 d restD) = true := by
            cases d with
            | zero => exact validL_tail hD
            | succ d' => exact validL_dec hD
          rcases halfUpdate_pop_L0_to_1 d restD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hblD⟩
          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 1 hvTail, hN⟩, 1, step_pack ?_ ?_ ?_⟩
          · exact jblu_flip_D_N (by omega) huD (hu_refl specR N) (by omega) (by omega)
              (by simp) (fun _ => Or.inr (by omega))
          · exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, mstep_0 _, by simp only [evalStackCfg, encL_L0, lb_pow_0_succ]; exact dir_C0_headD _ _⟩⟩
          · simp only [evalStackCfg, enc_pushL1, list_pow_one]
            cases d with
            | zero =>
                rw [encL_L0_zero]
                exact mstep_cons (step_headD (raw_C0 (encGuardedHalf specL restD) (encGuardedHalf specR N))) (mstep_0 _)
            | succ d' =>
                rw [encL_L0_succ]
                exact mstep_cons (step_headD (raw_C0 (encGuardedHalf specL ((.L0, d') :: restD)) (encGuardedHalf specR N))) (mstep_0 _)
      | LW =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have hvTail : validL (decTail .LW d restD) = true := by
            cases d with
            | zero => exact validL_tail hD
            | succ d' => exact validL_dec hD
          rcases halfUpdate_pop_LW_to_101111 d restD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD, hblD⟩
          refine ⟨(evalValid_iff _).mpr
            ⟨validL_pushL1 1 (validL_pushL0 1 (validL_pushL1 4 hvTail)), hN⟩,
            1, step_pack ?_ ?_ ?_⟩
          · exact jblu_flip_D_N (by omega) huD (hu_refl specR N) (by omega) (by omega)
              (by simp) (fun _ => Or.inr (by omega))
          · exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, mstep_0 _, by simp only [evalStackCfg, encL_LW, lb_pow_W_succ]; exact dir_C0_headD _ _⟩⟩
          · simp only [evalStackCfg, enc_pushL1, enc_pushL0, list_pow_one]
            cases d with
            | zero =>
                rw [encL_LW_zero]
                exact mstep_cons (step_headD (raw_C0
                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restD)
                  (encGuardedHalf specR N))) (mstep_0 _)
            | succ d' =>
                rw [encL_LW_succ]
                exact mstep_cons (step_headD (raw_C0
                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: restD))
                  (encGuardedHalf specR N))) (mstep_0 _)
      | L1 =>
          match d with
          | 0 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have huD : HalfUpdate specL ((.L1, 0) :: restD) restD 1 0 false :=
                Or.inl ⟨[(.L1, 0)], [], restD, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero], rfl, rfl⟩
              refine ⟨(evalValid_iff _).mpr ⟨validL_tail hD, validR_pushR1 1 hN⟩,
                1, step_pack ?_ ?_ ?_⟩
              · exact jblu_same_D (by omega) huD (halfUpdate_pushR1 1 N) (by omega) (by omega)
                  (Or.inr (by rw [bitlen_pushR1]; omega)) (by simp)
              · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
              · simp only [evalStackCfg, encL_L1_zero, enc_pushR1, list_pow_one]
                exact mstep_cons (step_headD (raw_C1 (encGuardedHalf specL restD) (encGuardedHalf specR N))) (mstep_0 _)
          | 1 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have huD : HalfUpdate specL ((.L1, 1) :: restD) ((.L1, 0) :: restD) 1 0 false :=
                Or.inr ⟨[], [], .L1, 1, 0, restD, rfl, rfl, by decide,
                  by decide, by decide, by decide⟩
              refine ⟨(evalValid_iff _).mpr ⟨validL_dec hD, validR_pushR1 1 hN⟩,
                1, step_pack ?_ ?_ ?_⟩
              · exact jblu_same_D (by omega) huD (halfUpdate_pushR1 1 N) (by omega) (by omega)
                  (Or.inr (by rw [bitlen_pushR1]; omega)) (by simp)
              · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
              · simp only [evalStackCfg, encL_L1_succ, enc_pushR1, list_pow_one]
                exact mstep_cons (step_headD (raw_C1 (encGuardedHalf specL ((.L1, 0) :: restD)) (encGuardedHalf specR N))) (mstep_0 _)
          | d' + 2 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hno : ∀ k r', restD ≠ (.L1, k) :: r' := by
                intro k r' heq; subst heq; exact validL_ne_head hD rfl
              set q := (d' + 3) / 3
              set rem := (d' + 3) % 3
              have hq_pos : 1 ≤ q := by omega
              rcases halfUpdate_pushR011Rep q hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
              refine ⟨(evalValid_iff _).mpr
                ⟨validL_consL1Rem rem (validL_tail hD) hno, validR_pushR011Rep q hN⟩,
                3 * q, step_pack ?_ ?_ ?_⟩
              · exact jblu_same_D (by omega) (halfUpdate_pop_L1_rem d' restD) huN
                  (by omega) (by omega) (Or.inr (by rw [bitlen_pushR011Rep]; omega))
                  (fun _ => by rw [bitlen_pushR011Rep]; omega)
              · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
              · simp only [evalStackCfg, encL_L1, enc_consL1Rem, enc_pushR011Rep]
                rw [show d' + 2 + 1 = 3 * q + rem by omega,
                  list_pow_add ([1] : List (Fin 2)) (3 * q) rem, append_assoc_lb]
                exact walk_C_111 q ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL restD) (encGuardedHalf specR N)

private theorem step_mD_sound (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (hD : validL D = true) (hN : validR N = true)
    (s' : GuardedStackState StackMode TokL TokR)
    (hst : stepStack ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)) = some s') :
    evalOneSidedValid guardSpec (s') = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) (modeIsRight (s').mode)
        (gsEffCushionLen specL (modePfxL ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).L)
        (gsEffCushionLen specR (modePfxR ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode) ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).R)
        (gsEffCushionLen specL (modePfxL (s').mode) (s').L)
        (gsEffCushionLen specR (modePfxR (s').mode) (s').R)
        ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).L (s').L ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).R (s').R n ∧
      (modeIsRight ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode = true → modeIsRight (s').mode = false →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR))) n Dir.left) ∧
      (modeIsRight ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR)).mode = false → modeIsRight (s').mode = true →
        GSFinalStepDir target_tm (evalStackCfg ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR))) n Dir.right) ∧
      ((evalStackCfg ((⟨.mD, D, N⟩ : GuardedStackState StackMode TokL TokR))) [target_tm]⊢^{n} evalStackCfg (s')) := by
  cases D with
  | nil =>
      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
      refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR1 2 hN⟩, 3, step_pack ?_ ?_ ?_⟩
      · exact jblu_flip_D_N (by omega) (halfUpdate_pushL1 1 []) (halfUpdate_pushR1 2 N)
          (by omega) (by omega) (by simp) (by simp)
      · have h2 : ((default) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
            ((default) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) :=
          mstep_cons (raw_D0 default (encGuardedHalf specR N))
            (mstep_cons (raw_B0 default ((1 : Fin 2) >> encGuardedHalf specR N)) (mstep_0 _))
        exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, dir_C0_defaultD _⟩⟩
      · simp only [evalStackCfg, encL_nil, encL_L1_zero, enc_pushR1]
        exact mstep_cons (raw_D0 default (encGuardedHalf specR N))
          (mstep_cons (raw_B0 default ((1 : Fin 2) >> encGuardedHalf specR N))
            (mstep_cons (raw_C0 default ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N)) (mstep_0 _)))
  | cons r restD =>
      rcases r with ⟨t, d⟩
      cases t with
      | LW =>
          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
          have huD : HalfUpdate specL ((.LW, d) :: restD) restD (6 * (d + 1)) 0 false :=
            Or.inl ⟨[(.LW, d)], [], restD, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_LW, Nat.add_zero], rfl, rfl⟩
          rcases halfUpdate_pushR101111_rep d hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN⟩
          refine ⟨(evalValid_iff _).mpr
            ⟨validL_tail hD, validR_pushR101111_rep (d + 1) hN⟩,
            6 * (d + 1), step_pack ?_ ?_ ?_⟩
          · exact jblu_same_D (by omega) huD huN (by omega) (by omega)
              (Or.inr (by rw [bitlen_pushR101111_rep]; omega))
              (fun _ => by rw [bitlen_pushR101111_rep]; omega)
          · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
          · simp only [evalStackCfg, encL_LW, enc_pushR101111_rep]
            exact walk_D_W (d + 1) (encGuardedHalf specL restD) (encGuardedHalf specR N)
      | L1 =>
          match d with
          | d' + 2 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hno : ∀ k r', restD ≠ (.L1, k) :: r' := by
                intro k r' heq; subst heq; exact validL_ne_head hD rfl
              set q := (d' + 3) / 3
              set rem := (d' + 3) % 3
              have hq_pos : 1 ≤ q := by omega
              rcases halfUpdate_pushR101Rep q hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
              refine ⟨(evalValid_iff _).mpr
                ⟨validL_consL1Rem rem (validL_tail hD) hno, validR_pushR101Rep q hN⟩,
                3 * q, step_pack ?_ ?_ ?_⟩
              · exact jblu_same_D (by omega) (halfUpdate_pop_L1_rem d' restD) huN
                  (by omega) (by omega) (Or.inr (by rw [bitlen_pushR101Rep]; omega))
                  (fun _ => by rw [bitlen_pushR101Rep]; omega)
              · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
              · simp only [evalStackCfg, encL_L1, enc_consL1Rem, enc_pushR101Rep]
                rw [show d' + 2 + 1 = 3 * q + rem by omega,
                  list_pow_add ([1] : List (Fin 2)) (3 * q) rem, append_assoc_lb]
                exact walk_D_111 q ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL restD) (encGuardedHalf specR N)
          | 0 =>
              cases restD with
              | nil =>
                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR1 2 hN⟩, 3, step_pack ?_ ?_ ?_⟩
                  · exact jblu_flip_D_N (by omega) (hu_refl specL [(.L1, 0)]) (halfUpdate_pushR1 2 N)
                      (by omega) (by omega) (by simp) (by simp)
                  · have h2 : ((((1 : Fin 2) >> (default : ListBlank (Fin 2)))) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                        ((default) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) :=
                      mstep_cons (step_headD (raw_D1 default (encGuardedHalf specR N)))
                        (mstep_cons (raw_E0 default ((1 : Fin 2) >> encGuardedHalf specR N)) (mstep_0 _))
                    exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, dir_C0_defaultD _⟩⟩
                  · simp only [evalStackCfg, encL_L1_zero, encL_nil, enc_pushR1]
                    exact mstep_cons (step_headD (raw_D1 default (encGuardedHalf specR N)))
                      (mstep_cons (raw_E0 default ((1 : Fin 2) >> encGuardedHalf specR N))
                        (mstep_cons (raw_C0 default ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N)) (mstep_0 _)))
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | L1 => exfalso; exact validL_ne_head hD rfl
                  | LW =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validL (decTail .LW d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validL_tail (validL_tail hD)
                        | succ d' => exact validL_dec (validL_tail hD)
                      rcases halfUpdate_pop_LW_to_11111 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specL [(.L1, 0)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 5 hvTail₂, validR_pushR1 2 hN⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD (halfUpdate_pushR1 2 N) (by omega) (by omega)
                          (by simp) (fun _ => Or.inr (by rw [bitlen_pushR1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL ((.L1, 0) :: (.LW, d₂) :: rest₂)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                            ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decTail .LW d₂ rest₂))) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                          rw [encL_L1_zero]
                          cases d₂ with
                          | zero =>
                              rw [encL_LW_zero]
                              exact mstep_cons (step_headD (raw_D1
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                (encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_E0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                  ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                          | succ d' =>
                              rw [encL_LW_succ]
                              exact mstep_cons (step_headD (raw_D1
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                (encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_E0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                  ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                        exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, dir_C0_headD _ _⟩⟩
                      · simp only [evalStackCfg, encL_L1_zero, enc_pushL1, enc_pushR1]
                        cases d₂ with
                        | zero =>
                            rw [encL_LW_zero]
                            exact mstep_cons (step_headD (raw_D1
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                              (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_E0
                                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encL_LW_succ]
                            exact mstep_cons (step_headD (raw_D1
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                              (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_E0
                                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                  | L0 =>
                      cases d₂ with
                      | zero =>
                          cases rest₂ with
                          | nil => have ht := validL_tail hD; simp only [validL] at ht; cases ht
                          | cons r₃ rest₃ =>
                              rcases r₃ with ⟨t₃, d₃⟩
                              cases t₃ with
                              | L0 => exfalso; exact validL_ne_head (validL_tail hD) rfl
                              | L1 =>
                                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                                  have hno : ∀ k r', rest₃ ≠ (.L1, k) :: r' := by
                                    intro k r' heq; subst heq; exact validL_ne_head (validL_tail (validL_tail hD)) rfl
                                  set q := d₃ / 3
                                  set rem := d₃ % 3
                                  rcases halfUpdate_pushR101Rep_pushR1 q hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN⟩
                                  have huD := halfUpdate_pop_prefix_L1_rem [(.L1, 0), (.L0, 0)] d₃ rest₃
                                  simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                    frameLenL_L1, frameLenL_L0, Nat.add_zero] at huD
                                  refine ⟨(evalValid_iff _).mpr
                                    ⟨validL_consL1Rem rem (validL_tail (validL_tail (validL_tail hD))) hno, validR_pushR101Rep q (validR_pushR1 3 hN)⟩,
                                    3 + 3 * q, step_pack ?_ ?_ ?_⟩
                                  · exact jblu_same_D (by omega) huD huN (by omega) (by omega)
                                      (Or.inr (by rw [bitlen_pushR101Rep, bitlen_pushR1]; omega))
                                      (fun _ => by rw [bitlen_pushR101Rep, bitlen_pushR1]; omega)
                                  · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
                                  · simp only [evalStackCfg, encL_L0_zero, encL_L1,
                                      enc_consL1Rem, enc_pushR101Rep, enc_pushR1]
                                    rw [show d₃ + 1 = 1 + (3 * q + rem) by omega,
                                      list_pow_add ([1] : List (Fin 2)) 1 (3 * q + rem), append_assoc_lb, list_pow_one,
                                      list_pow_add ([1] : List (Fin 2)) (3 * q) rem, append_assoc_lb]
                                    have h3 : ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₃)))) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{3}
                                        ((((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₃))) <{{(3 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) :=
                                      mstep_cons (step_headD (raw_D1
                                        ((0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₃)))
                                        (encGuardedHalf specR N)))
                                        (mstep_cons (step_headD (raw_E0
                                          ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₃)))
                                          ((1 : Fin 2) >> encGuardedHalf specR N)))
                                          (mstep_cons (step_headD (raw_C1
                                            (((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₃)))
                                            ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                                    exact mstep_add h3 (walk_D_111 q ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₃)
                                      ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))
                              | LW =>
                                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                                  have hvTail₃ : validL (decTail .LW d₃ rest₃) = true := by
                                    cases d₃ with
                                    | zero => exact validL_tail (validL_tail (validL_tail hD))
                                    | succ d' => exact validL_dec (validL_tail (validL_tail hD))
                                  rcases halfUpdate_pop_LW_to_101111 d₃ rest₃ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                                  have huD := hu_prepend_u specL [(.L1, 0), (.L0, 0)] huD'
                                  simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                    frameLenL_L1, frameLenL_L0, Nat.add_zero] at huD
                                  refine ⟨(evalValid_iff _).mpr
                                    ⟨validL_pushL1 1 (validL_pushL0 1 (validL_pushL1 4 hvTail₃)), validR_pushR1 2 hN⟩,
                                    3, step_pack ?_ ?_ ?_⟩
                                  · exact jblu_flip_D_N (by omega) huD (halfUpdate_pushR1 2 N) (by omega) (by omega)
                                      (by simp) (fun _ => Or.inr (by rw [bitlen_pushR1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L0] at hblD ⊢; omega))
                                  · have h2 : ((encGuardedHalf specL ((.L1, 0) :: (.L0, 0) :: (.LW, d₃) :: rest₃)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                                        ((encGuardedHalf specL ((.LW, d₃) :: rest₃)) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                                      rw [encL_L1_zero, encL_L0_zero]
                                      exact mstep_cons (step_headD (raw_D1 ((0 : Fin 2) >> encGuardedHalf specL ((.LW, d₃) :: rest₃)) (encGuardedHalf specR N)))
                                        (mstep_cons (step_headD (raw_E0 (encGuardedHalf specL ((.LW, d₃) :: rest₃)) ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                                    exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, by rw [encL_LW, lb_pow_W_succ]; exact dir_C0_headD _ _⟩⟩
                                  · simp only [evalStackCfg, encL_L1_zero, encL_L0_zero, enc_pushL1, enc_pushL0, enc_pushR1, list_pow_one]
                                    cases d₃ with
                                    | zero =>
                                        rw [encL_LW_zero]
                                        exact mstep_cons (step_headD (raw_D1
                                          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₃)
                                          (encGuardedHalf specR N)))
                                          (mstep_cons (step_headD (raw_E0
                                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₃)
                                            ((1 : Fin 2) >> encGuardedHalf specR N)))
                                            (mstep_cons (step_headD (raw_C0
                                              ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₃)
                                              ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                                    | succ d' =>
                                        rw [encL_LW_succ]
                                        exact mstep_cons (step_headD (raw_D1
                                          ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₃))
                                          (encGuardedHalf specR N)))
                                          (mstep_cons (step_headD (raw_E0
                                            ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₃))
                                            ((1 : Fin 2) >> encGuardedHalf specR N)))
                                            (mstep_cons (step_headD (raw_C0
                                              ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₃))
                                              ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                      | succ e =>
                          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                          have hvTail₂ : validL (decTail .L0 e rest₂) = true := by
                            cases e with
                            | zero => exact validL_tail (validL_tail hD)
                            | succ e' => exact validL_dec (validL_dec (validL_tail hD))
                          have huD : ∃ rdD wrD peelD, rdD ≤ 3 ∧ wrD ≤ 1 ∧
                              HalfUpdate specL ((.L1, 0) :: (.L0, e + 1) :: rest₂)
                                (pushL1 1 (decTail .L0 e rest₂)) rdD wrD peelD ∧
                              guardedStackBitLen specL ((.L1, 0) :: (.L0, e + 1) :: rest₂) =
                                2 + guardedStackBitLen specL (pushL1 1 (decTail .L0 e rest₂)) := by
                            cases e with
                            | zero =>
                                have h1 := hu_prepend_u specL [(.L1, 0), (.L0, 1)] (halfUpdate_pushL1 1 rest₂)
                                refine ⟨3, 1, false, by omega, by omega, ?_, ?_⟩
                                · simpa only [decTail, List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                    frameLenL_L1, frameLenL_L0, Nat.add_zero] using h1
                                · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L0]; omega
                            | succ e' =>
                                refine ⟨3, 1, decide (e' < e' + 2 ∧ 2 ≤ e' + 2), by omega, by omega, ?_, ?_⟩
                                · exact Or.inr ⟨[(.L1, 0)], [(.L1, 0)], .L0, e' + 2, e', rest₂, rfl, rfl, by decide,
                                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                      List.length_cons, List.length_nil]; omega,
                                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                      List.length_cons, List.length_nil]; omega, rfl⟩
                                · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, frameLenL_L0]; omega
                          rcases huD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                          refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 1 hvTail₂, validR_pushR1 2 hN⟩,
                            3, step_pack ?_ ?_ ?_⟩
                          · exact jblu_flip_D_N (by omega) huD' (halfUpdate_pushR1 2 N) (by omega) (by omega)
                              (by simp) (fun _ => Or.inr (by rw [bitlen_pushR1]; omega))
                          · have h2 : ((encGuardedHalf specL ((.L1, 0) :: (.L0, e + 1) :: rest₂)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                                ((encGuardedHalf specL ((.L0, e) :: rest₂)) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                              rw [encL_L1_zero, encL_L0_succ]
                              exact mstep_cons (step_headD (raw_D1 ((0 : Fin 2) >> encGuardedHalf specL ((.L0, e) :: rest₂)) (encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_E0 (encGuardedHalf specL ((.L0, e) :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                            exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, by rw [encL_L0, lb_pow_0_succ]; exact dir_C0_headD _ _⟩⟩
                          · simp only [evalStackCfg, encL_L1_zero, encL_L0_succ, enc_pushL1, enc_pushR1, list_pow_one]
                            cases e with
                            | zero =>
                                rw [encL_L0_zero]
                                exact mstep_cons (step_headD (raw_D1 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest₂) (encGuardedHalf specR N)))
                                  (mstep_cons (step_headD (raw_E0 ((0 : Fin 2) >> encGuardedHalf specL rest₂) ((1 : Fin 2) >> encGuardedHalf specR N)))
                                    (mstep_cons (step_headD (raw_C0 (encGuardedHalf specL rest₂) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                            | succ e' =>
                                rw [encL_L0_succ]
                                exact mstep_cons (step_headD (raw_D1 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ((.L0, e') :: rest₂)) (encGuardedHalf specR N)))
                                  (mstep_cons (step_headD (raw_E0 ((0 : Fin 2) >> encGuardedHalf specL ((.L0, e') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N)))
                                    (mstep_cons (step_headD (raw_C0 (encGuardedHalf specL ((.L0, e') :: rest₂)) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
          | 1 =>
              cases restD with
              | nil =>
                  simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                  rcases halfUpdate_pushR01 1 hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
                  have huD : HalfUpdate specL [(.L1, 1)] [(.L1, 0)] 1 0 false :=
                    Or.inr ⟨[], [], .L1, 1, 0, [], rfl, rfl, by decide,
                      by decide, by decide, by decide⟩
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_pushR01 1 hN⟩, 3, step_pack ?_ ?_ ?_⟩
                  · exact jblu_flip_D_N (by omega) huD huN (by omega) (by omega)
                      (fun _ => by rw [bitlen_pushR01]; omega) (by simp)
                  · have h2 : ((((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                        ((default) <{{(2 : Fin 6)}} (((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) :=
                      mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) (encGuardedHalf specR N)))
                        (mstep_cons (step_headD (raw_E1 default ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                    exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, dir_C0_defaultD _⟩⟩
                  · simp only [evalStackCfg, encL_L1_succ, encL_L1_zero, encL_nil, enc_pushR01, list_pow_one]
                    exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (default : ListBlank (Fin 2))) (encGuardedHalf specR N)))
                      (mstep_cons (step_headD (raw_E1 default ((1 : Fin 2) >> encGuardedHalf specR N)))
                        (mstep_cons (raw_C0 default ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N)) (mstep_0 _)))
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | L1 => exfalso; exact validL_ne_head hD rfl
                  | L0 =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validL (decTail .L0 d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validL_tail (validL_tail hD)
                        | succ d' => exact validL_dec (validL_tail hD)
                      rcases halfUpdate_pop_L0_to_1 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specL [(.L1, 1)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] at huD
                      rcases halfUpdate_pushR01 1 hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 1 hvTail₂, validR_pushR01 1 hN⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD huN (by omega) (by omega)
                          (fun _ => by rw [bitlen_pushR01]; omega)
                          (fun _ => Or.inr (by rw [bitlen_pushR01]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL ((.L1, 1) :: (.L0, d₂) :: rest₂)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                            ((encGuardedHalf specL ((.L0, d₂) :: rest₂)) <{{(2 : Fin 6)}} (((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                          rw [encL_L1_succ, encL_L1_zero]
                          exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> encGuardedHalf specL ((.L0, d₂) :: rest₂)) (encGuardedHalf specR N)))
                            (mstep_cons (step_headD (raw_E1 (encGuardedHalf specL ((.L0, d₂) :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                        exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, by rw [encL_L0, lb_pow_0_succ]; exact dir_C0_headD _ _⟩⟩
                      · simp only [evalStackCfg, encL_L1_succ, encL_L1_zero, enc_pushL1, enc_pushR01, list_pow_one]
                        cases d₂ with
                        | zero =>
                            rw [encL_L0_zero]
                            exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest₂) (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_E1 ((0 : Fin 2) >> encGuardedHalf specL rest₂) ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0 (encGuardedHalf specL rest₂) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encL_L0_succ]
                            exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ((.L0, d') :: rest₂)) (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_E1 ((0 : Fin 2) >> encGuardedHalf specL ((.L0, d') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0 (encGuardedHalf specL ((.L0, d') :: rest₂)) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                  | LW =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validL (decTail .LW d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validL_tail (validL_tail hD)
                        | succ d' => exact validL_dec (validL_tail hD)
                      rcases halfUpdate_pop_LW_to_101111 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specL [(.L1, 1)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1, Nat.add_zero] at huD
                      rcases halfUpdate_pushR01 1 hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN, _⟩
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_pushL1 1 (validL_pushL0 1 (validL_pushL1 4 hvTail₂)), validR_pushR01 1 hN⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD huN (by omega) (by omega)
                          (fun _ => by rw [bitlen_pushR01]; omega)
                          (fun _ => Or.inr (by rw [bitlen_pushR01]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL ((.L1, 1) :: (.LW, d₂) :: rest₂)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                            ((encGuardedHalf specL ((.LW, d₂) :: rest₂)) <{{(2 : Fin 6)}} (((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                          rw [encL_L1_succ, encL_L1_zero]
                          exact mstep_cons (step_headD (raw_D1 ((1 : Fin 2) >> encGuardedHalf specL ((.LW, d₂) :: rest₂)) (encGuardedHalf specR N)))
                            (mstep_cons (step_headD (raw_E1 (encGuardedHalf specL ((.LW, d₂) :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                        exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, by rw [encL_LW, lb_pow_W_succ]; exact dir_C0_headD _ _⟩⟩
                      · simp only [evalStackCfg, encL_L1_succ, encL_L1_zero, enc_pushL1, enc_pushL0, enc_pushR01, list_pow_one]
                        cases d₂ with
                        | zero =>
                            rw [encL_LW_zero]
                            exact mstep_cons (step_headD (raw_D1
                              ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                              (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_E1
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                  ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encL_LW_succ]
                            exact mstep_cons (step_headD (raw_D1
                              ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                              (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_E1
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                  ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
      | L0 =>
          match d with
          | d' + 2 =>
              simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
              have hvTail : validL (decTail .L0 d' restD) = true := by
                cases d' with
                | zero => exact validL_tail hD
                | succ d'' => exact validL_dec (validL_dec (validL_dec hD))
              have huD : ∃ rdD wrD peelD, rdD ≤ 3 ∧ wrD ≤ 1 ∧
                  HalfUpdate specL ((.L0, d' + 2) :: restD)
                    (pushL1 1 (decTail .L0 d' restD)) rdD wrD peelD ∧
                  guardedStackBitLen specL ((.L0, d' + 2) :: restD) =
                    2 + guardedStackBitLen specL (pushL1 1 (decTail .L0 d' restD)) := by
                cases d' with
                | zero =>
                    have h1 := hu_prepend_u specL [(.L0, 2)] (halfUpdate_pushL1 1 restD)
                    refine ⟨3, 1, false, by omega, by omega, ?_, ?_⟩
                    · simpa only [decTail, List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero] using h1
                    · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]; omega
                | succ d'' =>
                    refine ⟨3, 1, decide (d'' < d'' + 3 ∧ 2 ≤ d'' + 3), by omega, by omega, ?_, ?_⟩
                    · exact Or.inr ⟨[], [(.L1, 0)], .L0, d'' + 3, d'', restD, rfl, rfl, by decide,
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length_cons, List.length_nil]; omega,
                        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                          List.length_cons, List.length_nil]; omega, rfl⟩
                    · simp only [decTail, bitlen_pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0]; omega
              rcases huD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
              refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 1 hvTail, validR_pushR1 2 hN⟩,
                3, step_pack ?_ ?_ ?_⟩
              · exact jblu_flip_D_N (by omega) huD' (halfUpdate_pushR1 2 N) (by omega) (by omega)
                  (by simp) (fun _ => Or.inr (by rw [bitlen_pushR1]; omega))
              · have h2 : ((encGuardedHalf specL ((.L0, d' + 2) :: restD)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                    ((encGuardedHalf specL ((.L0, d') :: restD)) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                  rw [encL_L0_succ, encL_L0_succ]
                  exact mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> encGuardedHalf specL ((.L0, d') :: restD)) (encGuardedHalf specR N)))
                    (mstep_cons (step_headD (raw_B0 (encGuardedHalf specL ((.L0, d') :: restD)) ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, by rw [encL_L0, lb_pow_0_succ]; exact dir_C0_headD _ _⟩⟩
              · simp only [evalStackCfg, encL_L0_succ, enc_pushL1, enc_pushR1, list_pow_one]
                cases d' with
                | zero =>
                    rw [encL_L0_zero]
                    exact mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL restD) (encGuardedHalf specR N)))
                      (mstep_cons (step_headD (raw_B0 ((0 : Fin 2) >> encGuardedHalf specL restD) ((1 : Fin 2) >> encGuardedHalf specR N)))
                        (mstep_cons (step_headD (raw_C0 (encGuardedHalf specL restD) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                | succ d'' =>
                    rw [encL_L0_succ]
                    exact mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ((.L0, d'') :: restD)) (encGuardedHalf specR N)))
                      (mstep_cons (step_headD (raw_B0 ((0 : Fin 2) >> encGuardedHalf specL ((.L0, d'') :: restD)) ((1 : Fin 2) >> encGuardedHalf specR N)))
                        (mstep_cons (step_headD (raw_C0 (encGuardedHalf specL ((.L0, d'') :: restD)) ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
          | 1 =>
              cases restD with
              | nil => simp only [validL] at hD; cases hD
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | L0 => exfalso; exact validL_ne_head hD rfl
                  | L1 =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hno : ∀ k r', rest₂ ≠ (.L1, k) :: r' := by
                        intro k r' heq; subst heq; exact validL_ne_head (validL_tail hD) rfl
                      set q := d₂ / 3
                      set rem := d₂ % 3
                      rcases halfUpdate_pushR101Rep_pushR1 q hN with ⟨rdN, wrN, peelN, hrdN, hwrN, huN⟩
                      have huD := halfUpdate_pop_prefix_L1_rem [(.L0, 1)] d₂ rest₂
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_consL1Rem rem (validL_tail (validL_tail hD)) hno, validR_pushR101Rep q (validR_pushR1 3 hN)⟩,
                        3 + 3 * q, step_pack ?_ ?_ ?_⟩
                      · exact jblu_same_D (by omega) huD huN (by omega) (by omega)
                          (Or.inr (by rw [bitlen_pushR101Rep, bitlen_pushR1]; omega))
                          (fun _ => by rw [bitlen_pushR101Rep, bitlen_pushR1]; omega)
                      · exact ⟨fun h _ => absurd h (by decide), fun _ h => absurd h (by decide)⟩
                      · simp only [evalStackCfg, encL_L0_succ, encL_L0_zero, encL_L1,
                          enc_consL1Rem, enc_pushR101Rep, enc_pushR1]
                        rw [show d₂ + 1 = 1 + (3 * q + rem) by omega,
                          list_pow_add ([1] : List (Fin 2)) 1 (3 * q + rem), append_assoc_lb, list_pow_one,
                          list_pow_add ([1] : List (Fin 2)) (3 * q) rem, append_assoc_lb]
                        have h3 : ((((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₂)))) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{3}
                            ((((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₂))) <{{(3 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) :=
                          mstep_cons (step_headD (raw_D0
                            ((0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₂)))
                            (encGuardedHalf specR N)))
                            (mstep_cons (step_headD (raw_B0
                              ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₂)))
                              ((1 : Fin 2) >> encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_C1
                                (((([1] : List (Fin 2)) ^ (3 * q)) +> ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₂)))
                                ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                        exact mstep_add h3 (walk_D_111 q ((([1] : List (Fin 2)) ^ rem) +> encGuardedHalf specL rest₂)
                          ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))
                  | LW =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validL (decTail .LW d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validL_tail (validL_tail hD)
                        | succ d' => exact validL_dec (validL_tail hD)
                      rcases halfUpdate_pop_LW_to_101111 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specL [(.L0, 1)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr
                        ⟨validL_pushL1 1 (validL_pushL0 1 (validL_pushL1 4 hvTail₂)), validR_pushR1 2 hN⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD (halfUpdate_pushR1 2 N) (by omega) (by omega)
                          (by simp) (fun _ => Or.inr (by rw [bitlen_pushR1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL ((.L0, 1) :: (.LW, d₂) :: rest₂)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                            ((encGuardedHalf specL ((.LW, d₂) :: rest₂)) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                          rw [encL_L0_succ, encL_L0_zero]
                          exact mstep_cons (step_headD (raw_D0 ((0 : Fin 2) >> encGuardedHalf specL ((.LW, d₂) :: rest₂)) (encGuardedHalf specR N)))
                            (mstep_cons (step_headD (raw_B0 (encGuardedHalf specL ((.LW, d₂) :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                        exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, by rw [encL_LW, lb_pow_W_succ]; exact dir_C0_headD _ _⟩⟩
                      · simp only [evalStackCfg, encL_L0_succ, encL_L0_zero, enc_pushL1, enc_pushL0, enc_pushR1, list_pow_one]
                        cases d₂ with
                        | zero =>
                            rw [encL_LW_zero]
                            exact mstep_cons (step_headD (raw_D0
                              ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                              (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_B0
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encL_LW_succ]
                            exact mstep_cons (step_headD (raw_D0
                              ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                              (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_B0
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
          | 0 =>
              cases restD with
              | nil => simp only [validL] at hD; cases hD
              | cons r₂ rest₂ =>
                  rcases r₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | L0 => exfalso; exact validL_ne_head hD rfl
                  | L1 =>
                      cases d₂ with
                      | zero => simp only [stepStack] at hst; cases hst
                      | succ k₁ =>
                          simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                          have hvTail₂ : validL (decTail .L1 k₁ rest₂) = true := by
                            cases k₁ with
                            | zero => exact validL_tail (validL_tail hD)
                            | succ k' => exact validL_dec (validL_dec (validL_tail hD))
                          have huD : ∃ rdD wrD peelD, rdD ≤ 8 ∧ wrD ≤ 7 ∧
                              HalfUpdate specL ((.L0, 0) :: (.L1, k₁ + 1) :: rest₂)
                                (pushL1 1 (pushL0 1 (decTail .L1 k₁ rest₂))) rdD wrD peelD ∧
                              (peelD = true → guardedStackBitLen specL ((.L0, 0) :: (.L1, k₁ + 1) :: rest₂) ≤
                                1 + guardedStackBitLen specL (pushL1 1 (pushL0 1 (decTail .L1 k₁ rest₂)))) := by
                            cases k₁ with
                            | zero =>
                                rcases halfUpdate_pushL1_pushL0 0 0 (validL_tail (validL_tail hD)) with
                                  ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hpeelD⟩
                                have h1 := hu_prepend_u specL [(.L0, 0), (.L1, 1)] huD'
                                simp only [List.cons_append, List.nil_append, guardedStackBitLen_nil, guardedStackBitLen_cons,
                                  frameLenL_L0, frameLenL_L1, Nat.add_zero] at h1
                                refine ⟨3 + rdD, wrD, peelD, by omega, by omega, h1, ?_⟩
                                intro hp
                                have hne := hpeelD hp
                                change guardedStackBitLen specL ((.L0, 0) :: (.L1, 1) :: rest₂) ≤
                                  1 + guardedStackBitLen specL (pushL1 1 (pushL0 1 rest₂))
                                rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ hne]
                                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, frameLenL_L1]; omega
                            | succ k' =>
                                refine ⟨3, 2, decide (k' < k' + 2 ∧ 2 ≤ k' + 2), by omega, by omega, ?_, ?_⟩
                                · exact Or.inr ⟨[(.L0, 0)], [(.L1, 0), (.L0, 0)], .L1, k' + 2, k', rest₂, rfl, rfl, by decide,
                                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                      List.length_cons, List.length_nil]; omega,
                                    by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL,
                                      List.length_cons, List.length_nil]; omega, rfl⟩
                                · intro _
                                  change guardedStackBitLen specL ((.L0, 0) :: (.L1, k' + 2) :: rest₂) ≤
                                    1 + guardedStackBitLen specL (pushL1 1 (pushL0 1 ((.L1, k') :: rest₂)))
                                  rw [bitlen_pushL1, bitlen_pushL0_ne_nil _ (List.cons_ne_nil _ _)]
                                  simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, frameLenL_L1]; omega
                          rcases huD with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                          refine ⟨(evalValid_iff _).mpr
                            ⟨validL_pushL1 1 (validL_pushL0 1 hvTail₂), validR_pushR1 1 hN⟩,
                            4, step_pack ?_ ?_ ?_⟩
                          · exact jblu_flip_D_N (by omega) huD' (halfUpdate_pushR1 1 N) (by omega) (by omega)
                              (by simp) (fun hp => Or.inr (by have := hblD hp; rw [bitlen_pushR1]; omega))
                          · have h3 : ((encGuardedHalf specL ((.L0, 0) :: (.L1, k₁ + 1) :: rest₂)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{3}
                                ((((0 : Fin 2) >> encGuardedHalf specL (decTail .L1 k₁ rest₂))) {{(0 : Fin 6)}}> (((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                              rw [encL_L0_zero]
                              cases k₁ with
                              | zero =>
                                  rw [encL_L1_succ, encL_L1_zero]
                                  exact mstep_cons (step_headD (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂) (encGuardedHalf specR N)))
                                    (mstep_cons (step_headD (raw_B1 ((1 : Fin 2) >> encGuardedHalf specL rest₂) ((1 : Fin 2) >> encGuardedHalf specR N)))
                                      (mstep_cons (step_headD (raw_F1 (encGuardedHalf specL rest₂) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                              | succ k' =>
                                  rw [encL_L1_succ, encL_L1_succ]
                                  exact mstep_cons (step_headD (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L1, k') :: rest₂)) (encGuardedHalf specR N)))
                                    (mstep_cons (step_headD (raw_B1 ((1 : Fin 2) >> encGuardedHalf specL ((.L1, k') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N)))
                                      (mstep_cons (step_headD (raw_F1 (encGuardedHalf specL ((.L1, k') :: rest₂)) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                            exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h3, dir_A0_headN _ _⟩⟩
                          · simp only [evalStackCfg, encL_L0_zero, enc_pushL1, enc_pushL0, enc_pushR1, list_pow_one]
                            cases k₁ with
                            | zero =>
                                rw [encL_L1_succ, encL_L1_zero]
                                exact mstep_cons (step_headD (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂) (encGuardedHalf specR N)))
                                  (mstep_cons (step_headD (raw_B1 ((1 : Fin 2) >> encGuardedHalf specL rest₂) ((1 : Fin 2) >> encGuardedHalf specR N)))
                                    (mstep_cons (step_headD (raw_F1 (encGuardedHalf specL rest₂) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N)))
                                      (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> encGuardedHalf specL rest₂) ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))))
                            | succ k' =>
                                rw [encL_L1_succ, encL_L1_succ]
                                exact mstep_cons (step_headD (raw_D0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.L1, k') :: rest₂)) (encGuardedHalf specR N)))
                                  (mstep_cons (step_headD (raw_B1 ((1 : Fin 2) >> encGuardedHalf specL ((.L1, k') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N)))
                                    (mstep_cons (step_headD (raw_F1 (encGuardedHalf specL ((.L1, k') :: rest₂)) ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N)))
                                      (mstep_cons (step_headN (raw_A0 ((0 : Fin 2) >> encGuardedHalf specL ((.L1, k') :: rest₂)) ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))))
                  | LW =>
                      simp only [stepStack, Option.some.injEq] at hst; subst hst; dsimp only
                      have hvTail₂ : validL (decTail .LW d₂ rest₂) = true := by
                        cases d₂ with
                        | zero => exact validL_tail (validL_tail hD)
                        | succ d' => exact validL_dec (validL_tail hD)
                      rcases halfUpdate_pop_LW_to_11111 d₂ rest₂ with ⟨rdD, wrD, peelD, hrdD, hwrD, huD', hblD⟩
                      have huD := hu_prepend_u specL [(.L0, 0)] huD'
                      simp only [List.singleton_append, guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0, Nat.add_zero] at huD
                      refine ⟨(evalValid_iff _).mpr ⟨validL_pushL1 5 hvTail₂, validR_pushR1 2 hN⟩,
                        3, step_pack ?_ ?_ ?_⟩
                      · exact jblu_flip_D_N (by omega) huD (halfUpdate_pushR1 2 N) (by omega) (by omega)
                          (by simp) (fun _ => Or.inr (by rw [bitlen_pushR1]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L0] at hblD ⊢; omega))
                      · have h2 : ((encGuardedHalf specL ((.L0, 0) :: (.LW, d₂) :: rest₂)) <{{(3 : Fin 6)}} (encGuardedHalf specR N)) [target_tm]⊢^{2}
                            ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decTail .LW d₂ rest₂))) <{{(2 : Fin 6)}} (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) := by
                          rw [encL_L0_zero]
                          cases d₂ with
                          | zero =>
                              rw [encL_LW_zero]
                              exact mstep_cons (step_headD (raw_D0
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                (encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_B0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                  ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                          | succ d' =>
                              rw [encL_LW_succ]
                              exact mstep_cons (step_headD (raw_D0
                                ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                (encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_B0
                                  ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                  ((1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _))
                        exact ⟨fun h _ => absurd h (by decide), fun _ _ => ⟨_, h2, dir_C0_headD _ _⟩⟩
                      · simp only [evalStackCfg, encL_L0_zero, enc_pushL1, enc_pushR1]
                        cases d₂ with
                        | zero =>
                            rw [encL_LW_zero]
                            exact mstep_cons (step_headD (raw_D0
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                              (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_B0
                                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₂)
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))
                        | succ d' =>
                            rw [encL_LW_succ]
                            exact mstep_cons (step_headD (raw_D0
                              ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                              (encGuardedHalf specR N)))
                              (mstep_cons (step_headD (raw_B0
                                ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                ((1 : Fin 2) >> encGuardedHalf specR N)))
                                (mstep_cons (step_headD (raw_C0
                                  ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.LW, d') :: rest₂))
                                  ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR N))) (mstep_0 _)))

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
  | mA => exact step_mA_sound L R hL hR s' hst
  | mB => exact step_mB_sound L R hL hR s' hst
  | mC => exact step_mC_sound L R hL hR s' hst
  | mD => exact step_mD_sound L R hL hR s' hst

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
      cases R with
      | nil => simp only [stepStack] at hnone; cases hnone
      | cons r restN =>
          rcases r with ⟨t, d⟩
          cases t with
          | R1 => simp only [stepStack] at hnone; cases hnone
          | R01 =>
              cases d with
              | zero => simp only [stepStack] at hnone; cases hnone
              | succ d' => cases L <;> (simp only [stepStack] at hnone; cases hnone)
          | R5 =>
              simp only [stepStack] at hnone
              split at hnone <;> cases hnone
  | mC =>
      cases L with
      | nil => simp only [stepStack] at hnone; cases hnone
      | cons r restD =>
          rcases r with ⟨t, d⟩
          cases t with
          | L0 => simp only [stepStack] at hnone; cases hnone
          | LW => simp only [stepStack] at hnone; cases hnone
          | L1 =>
              match d with
              | 0 | 1 | _ + 2 => simp only [stepStack] at hnone; cases hnone
  | mB =>
      cases R with
      | nil => simp only [stepStack] at hnone; cases hnone
      | cons r restN =>
          rcases r with ⟨t, d⟩
          cases t with
          | R01 => simp only [stepStack] at hnone; cases hnone
          | R5 => simp only [stepStack] at hnone; cases hnone
          | R1 =>
              cases L with
              | nil =>
                  refine ⟨1, ⟨some 5, ⟨(0 : Fin 2), default, ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specR restN))⟩⟩,
                    by decide, ?_, raw_F0_halt _ _⟩
                  simp only [evalStackCfg, encL_nil, encR_R1, lb_pow_1_succ]
                  exact mstep_cons (step_headN (raw_B1 default ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specR restN))) (mstep_0 _)
              | cons rD restD =>
                  rcases rD with ⟨tD, kD⟩
                  cases tD with
                  | L1 => cases kD <;> (simp only [stepStack] at hnone; cases hnone)
                  | L0 =>
                      refine ⟨1, ⟨some 5, ⟨(0 : Fin 2), ((([0] : List (Fin 2)) ^ kD) +> encGuardedHalf specL restD), ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specR restN))⟩⟩,
                        by decide, ?_, raw_F0_halt _ _⟩
                      simp only [evalStackCfg, encL_L0, lb_pow_0_succ, encR_R1, lb_pow_1_succ]
                      have h1 := step_headN (raw_B1 ((0 : Fin 2) >> ((([0] : List (Fin 2)) ^ kD) +> encGuardedHalf specL restD))
                        ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specR restN))
                      rw [headD_cons] at h1
                      exact mstep_cons h1 (mstep_0 _)
                  | LW =>
                      refine ⟨1, ⟨some 5, ⟨(0 : Fin 2), ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ kD) +> encGuardedHalf specL restD)), ((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specR restN))⟩⟩,
                        by decide, ?_, raw_F0_halt _ _⟩
                      simp only [evalStackCfg, encL_LW, lb_pow_W_succ, encR_R1, lb_pow_1_succ]
                      have h1 := step_headN (raw_B1
                        ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                          ((([0, 0, 1, 1, 1, 1] : List (Fin 2)) ^ kD) +> encGuardedHalf specL restD))
                        ((([1] : List (Fin 2)) ^ d) +> encGuardedHalf specR restN))
                      rw [headD_cons] at h1
                      exact mstep_cons h1 (mstep_0 _)
  | mD =>
      cases L with
      | nil => simp only [stepStack] at hnone; cases hnone
      | cons r restD =>
          rcases r with ⟨t, d⟩
          cases t with
          | LW => simp only [stepStack] at hnone; cases hnone
          | L1 =>
              match d with
              | _ + 2 => simp only [stepStack] at hnone; cases hnone
              | 0 =>
                  cases restD with
                  | nil => simp only [stepStack] at hnone; cases hnone
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | L1 => exfalso; exact validL_ne_head hL rfl
                      | LW => simp only [stepStack] at hnone; cases hnone
                      | L0 =>
                          cases d₂ with
                          | succ _ => simp only [stepStack] at hnone; cases hnone
                          | zero =>
                              cases rest₂ with
                              | nil => have ht := validL_tail hL; simp only [validL] at ht; cases ht
                              | cons r₃ rest₃ =>
                                  rcases r₃ with ⟨t₃, _⟩
                                  cases t₃ with
                                  | L0 => exfalso; exact validL_ne_head (validL_tail hL) rfl
                                  | L1 => simp only [stepStack] at hnone; cases hnone
                                  | LW => simp only [stepStack] at hnone; cases hnone
              | 1 =>
                  cases restD with
                  | nil => simp only [stepStack] at hnone; cases hnone
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, _⟩
                      cases t₂ with
                      | L1 => exfalso; exact validL_ne_head hL rfl
                      | L0 => simp only [stepStack] at hnone; cases hnone
                      | LW => simp only [stepStack] at hnone; cases hnone
          | L0 =>
              match d with
              | _ + 2 => simp only [stepStack] at hnone; cases hnone
              | 1 =>
                  cases restD with
                  | nil => simp only [validL] at hL; cases hL
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, _⟩
                      cases t₂ with
                      | L0 => exfalso; exact validL_ne_head hL rfl
                      | L1 => simp only [stepStack] at hnone; cases hnone
                      | LW => simp only [stepStack] at hnone; cases hnone
              | 0 =>
                  cases restD with
                  | nil => simp only [validL] at hL; cases hL
                  | cons r₂ rest₂ =>
                      rcases r₂ with ⟨t₂, d₂⟩
                      cases t₂ with
                      | L0 => exfalso; exact validL_ne_head hL rfl
                      | LW => simp only [stepStack] at hnone; cases hnone
                      | L1 =>
                          cases d₂ with
                          | succ _ => simp only [stepStack] at hnone; cases hnone
                          | zero =>
                              have hno : ∀ k r', rest₂ ≠ (.L1, k) :: r' := by
                                intro k r' heq; subst heq; exact validL_ne_head (validL_tail hL) rfl
                              have hhd0 : (encGuardedHalf specL rest₂).head = 0 :=
                                encL_head_zero_of_not_L1 hno
                              refine ⟨2, ⟨some 5, ⟨(0 : Fin 2), (encGuardedHalf specL rest₂).tail, ((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)⟩⟩,
                                by decide, ?_, raw_F0_halt _ _⟩
                              simp only [evalStackCfg, encL_L0_zero, encL_L1_zero]
                              have h1 := step_headD (raw_D0 ((1 : Fin 2) >> encGuardedHalf specL rest₂) (encGuardedHalf specR R))
                              have h2 := step_headD (raw_B1 (encGuardedHalf specL rest₂) ((1 : Fin 2) >> encGuardedHalf specR R))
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
    exact raw_A0 default default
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
  refine ⟨[.L0, .L1, .LW], [.R1, .R01, .R5],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L0 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | LW =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
  · intro t
    cases t with
    | R1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R01 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | R5 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide,
          fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩

private theorem audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mA => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mB => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mC => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mD => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨4, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mA => change (some (0 : Fin 6) ≠ some 4); decide
  | mB => change (some (1 : Fin 6) ≠ some 4); decide
  | mC => change (some (2 : Fin 6) ≠ some 4); decide
  | mD => change (some (3 : Fin 6) ≠ some 4); decide

private def depthRPair : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.R01, 0) :: (.R5, 0) :: depthRPair k

private theorem validR_depthRPair : ∀ k : ℕ, validR (depthRPair k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => validR_depthRPair (k + 1)

private theorem length_depthRPair : ∀ k : ℕ, (depthRPair k).length = 2 * k
  | 0 => rfl
  | k + 1 => by change (depthRPair k).length + 2 = 2 * (k + 1); rw [length_depthRPair k]; omega

private theorem audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mA, [], depthRPair D⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, validR_depthRPair D⟩, ?_⟩
  change D ≤ 0 + (depthRPair D).length
  rw [length_depthRPair D]; omega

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
  refine ⟨fun D => ⟨.mA, [], [(.R1, D)]⟩, fun D => ?_⟩
  dsimp only
  refine ⟨(evalValid_iff _).mpr ⟨rfl, rfl⟩, ⟨.mA, [(.L1, D)], []⟩, D + 1, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    have huN : HalfUpdate specR [(.R1, D)] [] (D + 1) 0 false :=
      Or.inl ⟨[(.R1, D)], [], [], rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1, Nat.add_zero], rfl, rfl⟩
    exact jblu_same_N (by omega) (halfUpdate_pushL1 (D + 1) []) huN
      (by omega) (by omega) (Or.inr (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenL_L1]; omega)) (by simp)
  · intro _ h; cases h
  · intro h _; cases h
  · simp only [evalStackCfg, encL_nil, encR_R1, encL_L1, encR_nil]
    exact walk_A_1 (D + 1) default default
  · right
    refine ⟨[(.R1, D)], [], [], rfl, rfl, ?_⟩
    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, frameLenR_R1]; omega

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

private def st_200 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 5), (.L0, 3), (.LW, 0), (.L1, 24)], [(.R1, 0)]⟩
private def st_400 : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 0), (.L0, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 2), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R5, 1), (.R1, 2), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 1)]⟩
private def st_600 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 6), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_800 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 5), (.R5, 1), (.R1, 14), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_1000 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L0, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 3), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 11), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_1200 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 0), (.L0, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 2), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_1400 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 6), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_1600 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_1800 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 5), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R5, 1), (.R1, 8), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_2000 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L0, 5), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 3), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 8), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_2200 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 29), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 5), (.R01, 0), (.R1, 0), (.R5, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_2400 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.LW, 1), (.L1, 4), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 3), (.R5, 0), (.R1, 14), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 9)]⟩
private def st_2600 : GuardedStackState StackMode TokL TokR := ⟨.mC, [(.L1, 0), (.L0, 0), (.LW, 0), (.L1, 12), (.LW, 0), (.L0, 2), (.LW, 0), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 1)]⟩
private def st_2800 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 0), (.L0, 14), (.LW, 0), (.L0, 2), (.LW, 0), (.L1, 1), (.L0, 2), (.LW, 0), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 1), (.R1, 2), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 1)]⟩
private def st_3000 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 21), (.L0, 5), (.LW, 2), (.L1, 5), (.L0, 2), (.LW, 0), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_3033 : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.LW, 4), (.L1, 5), (.L0, 2), (.LW, 0), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 9), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_3046 : GuardedStackState StackMode TokL TokR := ⟨.mA, [(.L1, 12), (.LW, 1), (.L1, 5), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R5, 4), (.R1, 8), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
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
private theorem ck_3033 : iterGuardedStack stepStack 33 st_3000 = some st_3033 :=
  iter_step_eq 33 st_3000 st_3033 (by decide +kernel)
private theorem reach_3033 : iterGuardedStack stepStack 3033 s₀ = some st_3033 :=
  iter_add stepStack 3000 33 s₀ st_3000 st_3033 reach_3000 ck_3033
private theorem ck_3046 : iterGuardedStack stepStack 13 st_3033 = some st_3046 :=
  iter_step_eq 13 st_3033 st_3046 (by decide +kernel)
private theorem reach_3046 : iterGuardedStack stepStack 3046 s₀ = some st_3046 :=
  iter_add stepStack 3033 13 s₀ st_3033 st_3046 reach_3033 ck_3046

private def st_orbL_next : GuardedStackState StackMode TokL TokR := ⟨.mD, [(.L1, 5), (.L0, 2), (.LW, 0), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 0), (.R5, 4), (.R1, 8), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩
private def st_orbR_next : GuardedStackState StackMode TokL TokR := ⟨.mB, [(.L1, 0), (.L0, 2), (.LW, 0), (.L1, 5), (.LW, 0), (.L1, 5), (.LW, 0), (.L1, 8), (.LW, 1), (.L1, 5), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], [(.R1, 8), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)]⟩

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length := by
  have h1 := checkOrbitAt_exists stepStack s₀ 17
    (fun s => decide (12 ≤ guardedTotalBitLen specL specR s ∧ guardedTotalBitLen specL specR s ≤ 13 ∧ 2 ≤ s.L.length + s.R.length))
    (by decide +kernel)
  have h2 := checkOrbitAt_exists stepStack s₀ 49
    (fun s => decide (25 ≤ guardedTotalBitLen specL specR s))
    (by decide +kernel)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  rcases hp1 with ⟨h1a, h1b, h1c⟩
  exact ⟨17, 49, s1, s2, by decide, by decide, by decide, hs1, hs2, h1a, by omega, h1c⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.R.length ∧ 12 ≤ guardedStackBitLen specR s_nd1.R ∧ guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) := by
  have h1 := checkOrbitAt_exists stepStack s₀ 18
    (fun s => decide (2 ≤ s.R.length ∧ 12 ≤ guardedStackBitLen specR s.R ∧ guardedStackBitLen specR s.R ≤ 13))
    (by decide +kernel)
  have h2 := checkOrbitAt_exists stepStack s₀ 77
    (fun s => decide (25 ≤ guardedStackBitLen specR s.R))
    (by decide +kernel)
  rcases h1 with ⟨s1, hs1, hp1⟩; rcases h2 with ⟨s2, hs2, hp2⟩
  simp only [decide_eq_true_eq] at hp1 hp2
  rcases hp1 with ⟨h1a, h1b, h1c⟩
  exact ⟨18, 77, s1, s2, by decide, by decide, by decide, hs1, hs2, h1a, h1b, by omega⟩

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.LW, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L := by
  refine ⟨3033, st_3033, st_orbL_next, by decide, reach_3033,
    step_eq st_3033 st_orbL_next (by decide +kernel),
    4, [(.L1, 5), (.L0, 2), (.LW, 0), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 2), (.LW, 0), (.L1, 5), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0), (.L1, 2), (.LW, 0)], rfl, by decide, ⟨(.LW, 4), rfl⟩⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R5, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R := by
  refine ⟨3046, st_3046, st_orbR_next, by decide, reach_3046,
    step_eq st_3046 st_orbR_next (by decide +kernel),
    4, [(.R1, 8), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 2), (.R01, 0), (.R1, 0), (.R5, 0), (.R1, 3)], rfl, by decide, ⟨(.R5, 4), rfl⟩⟩

private theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mA =>
      rcases checkOrbitAt_exists stepStack s₀ 3 (fun s => s.mode == .mA) (by decide +kernel) with ⟨s, hs, hm⟩
      exact ⟨3, s, by decide, hs, beq_iff_eq.mp hm⟩
  | mB =>
      rcases checkOrbitAt_exists stepStack s₀ 0 (fun s => s.mode == .mB) (by decide +kernel) with ⟨s, hs, hm⟩
      exact ⟨0, s, by decide, hs, beq_iff_eq.mp hm⟩
  | mC =>
      rcases checkOrbitAt_exists stepStack s₀ 1 (fun s => s.mode == .mC) (by decide +kernel) with ⟨s, hs, hm⟩
      exact ⟨1, s, by decide, hs, beq_iff_eq.mp hm⟩
  | mD =>
      rcases checkOrbitAt_exists stepStack s₀ 2 (fun s => s.mode == .mD) (by decide +kernel) with ⟨s, hs, hm⟩
      exact ⟨2, s, by decide, hs, beq_iff_eq.mp hm⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .LW, .R5,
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

end BusyBeaver.M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA
