/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Basic
public import BusyBeaver.BB6.Accelerations.OneSidedWordStackReduction.M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE.PriorGuarded

/-!
# Busy Beaver Machine `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 2, 0 => none
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 1, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 0 Dir.left)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# Machine (`1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`) — Official One-Sided Word-Stack Reduction

Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm`
with ZERO dependency on `PriorGuarded` or `set_option`:
- **2 nullary control modes (`StackMode`, `2 ≤ 6`):** `mBR` (`q = 1`), `mFL` (`q = 5`),
  eliminating 4 raw TM states (witness `q_elim = 0`).
- **Zero cushions (`modePfxL = []`, `modePfxR = []`).**
- **Dense word-stack alphabet (`3 ≤ 5`):** `L0 = [0]`, `L1 = [1]`, `L01 = [0, 1]` (designated).
- **Nowhere-dense word-stack alphabet (`2 ≤ 5`, `NoFactor [0, 0, 1]`):** `R1 = [1]`, `R10 = [1, 0]` (designated).
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** purely local window/head/tail invariants.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- ============================================================================

inductive StackMode
  | mBR
  | mFL
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  | L01
  deriving DecidableEq, Repr

inductive TokR
  | R1
  | R10
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | .mBR, (.L1, _) :: _ => true
  | .mBR, _ => false
  | .mFL, _ => true

def headOkR (_ : StackMode) (_ : List (TokR × WordStackCountTag)) : Bool := true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L0, _), (.L0, _), _ => false
  | (.L1, _), (.L1, _), _ => false
  | (.L01, _), (.L01, _), _ => false
  | (.L0, _), (.L1, _), _ => false
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.L0, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R1, _), (.R1, _), _ => false
  | (.R10, _), (.R10, _), _ => false
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.R1, _) => false
  | _ => true

def trivialDfa : OneSidedWordStackDfa StackMode TokR TokL 0 where
  topDown := true
  seed := fun _ _ _ => ⟨0, Nat.zero_lt_one⟩
  step := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  acc := fun _ _ => true

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 0 where
  headOkL := headOkL
  headOkR := headOkR
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .rightSide trivialDfa

-- ----- Isolated `stepStack` subtree (ZERO reference to `guardSpec` helpers) -----

def pushD1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, xs => (.L1, n) :: xs

def pushD01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L01, d) :: rest => (.L01, d + n + 1) :: rest
  | n + 1, xs => (.L01, n) :: xs

def pushD0One : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L01, d) :: rest => (.L0, 0) :: (.L01, d) :: rest
  | (.L1, 0) :: rest => pushD01 1 rest
  | (.L1, d + 1) :: rest => (.L01, 0) :: (.L1, d) :: rest

def pushD10One (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushD1 1 (pushD0One xs)

def pushD10s : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, xs => pushD1 1 (pushD01 k (pushD0One xs))

def repD0_01 : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L0, 0) :: (.L01, 0) :: repD0_01 k

def pushD100s : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | q + 1, xs => (.L1, 0) :: (repD0_01 q ++ pushD0One (pushD0One xs))

def pushN10 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R10, d) :: rest => (.R10, d + n + 1) :: rest
  | n + 1, xs => (.R10, n) :: xs

def pushN1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, [] =>
      match n with
      | 0 => [(.R10, 0)]
      | n' + 1 => [(.R1, n'), (.R10, 0)]
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, (.R10, d) :: rest => (.R1, n) :: (.R10, d) :: rest

def pushN110 (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R1, 0) :: pushN10 1 xs

def decD01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L01, d) :: rest

def decN10 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R10, d) :: rest

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mBR =>
      match s.R with
      | [] =>
          match s.L with
          | (.L1, 0) :: [] =>
              some ⟨.mBR, [(.L1, 0)], [(.R1, 0), (.R10, 0)]⟩
          | (.L1, 0) :: (.L01, 0) :: rest2 =>
              some ⟨.mFL, (.L01, 0) :: pushD1 1 rest2, [(.R1, 0), (.R10, 0)]⟩
          | (.L1, 0) :: (.L01, d2 + 1) :: rest2 =>
              some ⟨.mFL, rest2, pushN10 d2 [(.R1, 0), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
          | (.L1, 0) :: (.L0, 0) :: rest2 =>
              some ⟨.mFL, pushD01 1 rest2, [(.R1, 0), (.R10, 0)]⟩
          | (.L1, 0) :: (.L0, 1) :: rest2 =>
              some ⟨.mFL, (.L01, 0) :: (.L0, 0) :: rest2, [(.R1, 0), (.R10, 0)]⟩
          | (.L1, 0) :: (.L0, 2) :: rest2 =>
              some ⟨.mFL, (.L01, 0) :: (.L0, 1) :: rest2, [(.R1, 0), (.R10, 0)]⟩
          | (.L1, 0) :: (.L0, 3) :: rest2 =>
              some ⟨.mFL, (.L01, 0) :: (.L0, 2) :: rest2, [(.R1, 0), (.R10, 0)]⟩
          | (.L1, 0) :: (.L0, d2 + 4) :: rest2 =>
              some ⟨.mBR, (.L1, 0) :: (.L0, 0) :: (.L01, 1) :: (.L0, d2) :: rest2, [(.R10, 0)]⟩
          | (.L1, 1) :: [] =>
              some ⟨.mBR, [(.L1, 0), (.L01, 0)], []⟩
          | (.L1, 1) :: f :: rest =>
              some ⟨.mBR, pushD10One (f :: rest), [(.R10, 0)]⟩
          | (.L1, 2) :: rest =>
              some ⟨.mBR, (.L1, 0) :: pushD01 2 rest, []⟩
          | (.L1, a + 3) :: rest =>
              some ⟨.mBR, (.L1, 0) :: (.L01, 1) :: (.L1, a) :: rest, []⟩
          | _ => none
      | (.R10, d) :: rs =>
          some ⟨.mBR, pushD10s (d + 1) s.L, rs⟩
      | (.R1, d) :: (.R10, e) :: rest2 =>
          let q := (d + 1) / 3
          let rem := (d + 1) % 3
          let dMid := pushD100s q s.L
          match rem with
          | 0 => some ⟨.mBR, pushD10s (e + 1) dMid, rest2⟩
          | 1 => some ⟨.mFL, pushD0One dMid, pushN1 2 (decN10 e rest2)⟩
          | _ => some ⟨.mBR, pushD10s (e + 1) dMid, pushN1 2 rest2⟩
      | (.R1, _) :: _ => none
  | .mFL =>
      match s.L with
      | [] =>
          some ⟨.mBR, [(.L1, 0)], pushN1 2 s.R⟩
      | (.L01, d) :: rest =>
          some ⟨.mFL, rest, pushN10 (d + 1) s.R⟩
      | (.L0, 0) :: (.L01, k) :: rest2 =>
          some ⟨.mBR, pushD10One (decD01 k rest2), pushN1 1 s.R⟩
      | (.L0, 1) :: (.L01, k) :: rest2 =>
          some ⟨.mBR, pushD1 2 (decD01 k rest2), pushN1 2 s.R⟩
      | (.L0, 2) :: (.L01, k) :: rest2 =>
          some ⟨.mBR, pushD1 1 ((.L01, k) :: rest2), pushN1 2 s.R⟩
      | (.L0, d + 3) :: (.L01, k) :: rest2 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, d) :: (.L01, k) :: rest2, pushN1 2 s.R⟩
      | (.L0, _) :: _ => none
      | (.L1, 0) :: [] =>
          some ⟨.mBR, [(.L1, 0)], pushN10 1 s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L01, k) :: rest3 =>
          some ⟨.mBR, pushD1 2 (decD01 k rest3), pushN10 1 s.R⟩
      | (.L1, 0) :: (.L0, 1) :: rest2 =>
          some ⟨.mBR, pushD1 1 rest2, pushN10 1 s.R⟩
      | (.L1, 0) :: (.L0, d2 + 2) :: rest2 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, d2) :: rest2, pushN10 1 s.R⟩
      | (.L1, 0) :: (.L01, d2) :: rest2 =>
          some ⟨.mFL, rest2, pushN10 d2 (pushN110 s.R)⟩
      | (.L1, 0) :: _ => none
      | (.L1, 1) :: (.L01, 0) :: [] =>
          some ⟨.mFL, [(.L01, 0)], pushN110 s.R⟩
      | (.L1, 1) :: (.L01, 0) :: (.L1, 0) :: rest3 =>
          some ⟨.mBR, pushD1 2 (pushD0One rest3), pushN1 2 s.R⟩
      | (.L1, 1) :: (.L01, 0) :: (.L1, d3 + 1) :: rest3 =>
          some ⟨.mBR, pushD1 2 (pushD0One ((.L1, d3) :: rest3)), pushN1 2 s.R⟩
      | (.L1, 1) :: (.L01, 0) :: (.L0, 0) :: rest3 =>
          some ⟨.mFL, pushD01 1 rest3, pushN110 s.R⟩
      | (.L1, 1) :: (.L01, 0) :: (.L0, 1) :: rest3 =>
          some ⟨.mFL, (.L01, 0) :: (.L0, 0) :: rest3, pushN110 s.R⟩
      | (.L1, 1) :: (.L01, 0) :: (.L0, 2) :: rest3 =>
          some ⟨.mFL, (.L01, 0) :: (.L0, 1) :: rest3, pushN110 s.R⟩
      | (.L1, 1) :: (.L01, 0) :: (.L0, 3) :: rest3 =>
          some ⟨.mBR, pushD1 1 rest3, (.R1, 1) :: (.R10, 0) :: pushN110 s.R⟩
      | (.L1, 1) :: (.L01, 0) :: (.L0, d3 + 4) :: rest3 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, d3) :: rest3, (.R1, 1) :: (.R10, 0) :: pushN110 s.R⟩
      | (.L1, 1) :: (.L01, 1) :: rest2 =>
          some ⟨.mFL, pushD1 1 rest2, pushN10 1 (pushN110 s.R)⟩
      | (.L1, 1) :: (.L01, d2 + 2) :: rest2 =>
          some ⟨.mFL, rest2, pushN10 d2 (pushN110 (pushN10 1 (pushN110 s.R)))⟩
      | (.L1, 1) :: _ => none
      | (.L1, d + 2) :: rest =>
          some ⟨.mBR, (.L1, d) :: rest, pushN1 2 s.R⟩

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .L01 => [0, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R1 => [1]
    | .R10 => [1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mBR => true
  | .mFL => false

def modePfxL (_ : StackMode) : List (Fin 2) := []
def modePfxR (_ : StackMode) : List (Fin 2) := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mBR => l {{1}}> r
  | .mFL => l <{{5}} r

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Structural Validity Mirrors & `ListBlank` / `^` Algebra
-- ============================================================================

private def headD : StackMode → List (TokL × ℕ) → Bool
  | .mBR, (.L1, _) :: _ => true
  | .mBR, _ => false
  | .mFL, _ => true

private def validD : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.L01, _)] => true
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L0, _) :: (.L1, _) :: _ => false
  | _ :: f :: rest => validD (f :: rest)

private def validN : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R1, _)] => false
  | [(.R10, _)] => true
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R10, _) :: (.R10, _) :: _ => false
  | _ :: f :: rest => validN (f :: rest)

private theorem validD_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validD (f :: rest) = true → validD rest = true
  | _, [], _ => rfl
  | (.L0, _), (.L0, _) :: _, hv => by nomatch hv
  | (.L0, _), (.L1, _) :: _, hv => by nomatch hv
  | (.L0, _), (.L01, _) :: _, hv => hv
  | (.L1, _), (.L1, _) :: _, hv => by nomatch hv
  | (.L1, _), (.L0, _) :: _, hv => hv
  | (.L1, _), (.L01, _) :: _, hv => hv
  | (.L01, _), (.L01, _) :: _, hv => by nomatch hv
  | (.L01, _), (.L0, _) :: _, hv => hv
  | (.L01, _), (.L1, _) :: _, hv => hv

private theorem validN_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validN (f :: rest) = true → validN rest = true
  | _, [], _ => rfl
  | (.R1, _), (.R1, _) :: _, hv => by nomatch hv
  | (.R10, _), (.R10, _) :: _, hv => by nomatch hv
  | (.R1, _), (.R10, _) :: _, hv => hv
  | (.R10, _), (.R1, _) :: _, hv => hv

private theorem checkWinTailD_eq : ∀ xs : List (TokL × ℕ),
    (checkWordStackWindows winOkL xs && checkWordStackTail tailOkL xs) = validD xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, _), (t₂, _)] => by cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailD_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ <;> cases t₂ <;> rfl

private theorem checkWinTailN_eq : ∀ xs : List (TokR × ℕ),
    (checkWordStackWindows winOkR xs && checkWordStackTail tailOkR xs) = validN xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, _), (t₂, _)] => by cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailN_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ <;> cases t₂ <;> rfl

private theorem evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = (headD s.mode s.L && validD s.L && validN s.R) := by
  have hD := checkWinTailD_eq s.L
  have hN := checkWinTailN_eq s.R
  have hdfa : evalOneSidedDfa trivialDfa s.mode s.R s.L = true := rfl
  have hhdL : headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = headD s.mode s.L := by
    cases s.mode with
    | mFL => rfl
    | mBR => cases s.L with | nil => rfl | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl
  change (headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) && true &&
    checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R &&
    checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R &&
    evalOneSidedDfa trivialDfa s.mode s.R s.L) = (headD s.mode s.L && validD s.L && validN s.R)
  rw [hhdL, hdfa, ← hD, ← hN]
  cases headD s.mode s.L <;> cases checkWordStackWindows winOkL s.L <;>
    cases checkWordStackTail tailOkL s.L <;>
    cases checkWordStackWindows winOkR s.R <;> cases checkWordStackTail tailOkR s.R <;> rfl

private theorem evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      headD s.mode s.L = true ∧ validD s.L = true ∧ validN s.R = true := by
  rw [evalOneSidedValid_eq, Bool.and_eq_true, Bool.and_eq_true, and_assoc]

-- Basic `ListBlank` and `^` algebra

private theorem head_default : (default : ListBlank (Fin 2)).head = 0 := rfl
private theorem tail_default : (default : ListBlank (Fin 2)).tail = default := rfl

private theorem default_nth (n : ℕ) : (default : ListBlank (Fin 2)).nth n = 0 := by
  induction n with
  | zero => rw [ListBlank.nth_zero, head_default]
  | succ _ ih => rw [ListBlank.nth_succ, tail_default]; exact ih

private theorem zero_cons_default :
    (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
  ext n; cases n <;> rfl

private theorem list_pow_zero (w : List (Fin 2)) : w ^ 0 = [] := rfl
private theorem list_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl

private theorem list_pow_add (w : List (Fin 2)) (a b : ℕ) : w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ a ih => simp [Nat.succ_add, list_pow_succ_left, ih, List.append_assoc]

private theorem list_pow_length (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero]
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      change x >> ((xs ++ b) +> t) = x >> (xs +> (b +> t))
      rw [ih]

private theorem lb_pow_0_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_1_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_01_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> t) := rfl
private theorem lb_pow_10_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ d) +> t) := rfl

private theorem lb_cons_inj {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ := by
  have h1 := congrArg ListBlank.head h
  have h2 := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private theorem encD_nil : encGuardedHalf specL [] = default := rfl
private theorem encN_nil : encGuardedHalf specR [] = default := rfl

private theorem encD_cons_D0 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: xs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private theorem encD_cons_D1 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private theorem encD_cons_D01 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: xs) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private theorem encN_cons_N1 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private theorem encN_cons_N10 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R10, d) :: xs) = (([1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private theorem blD_D0 (d : ℕ) : guardedFrameBitLen specL (.L0, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem blD_D1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem blD_D01 (d : ℕ) : guardedFrameBitLen specL (.L01, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega
private theorem blN_N1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private theorem blN_N10 (d : ℕ) : guardedFrameBitLen specR (.R10, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega

private theorem bitLen_append {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (a b : List (Tok × ℕ)) :
    guardedStackBitLen spec (a ++ b) = guardedStackBitLen spec a + guardedStackBitLen spec b := by
  induction a with
  | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | cons x xs ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih, Nat.add_assoc]

-- ============================================================================
-- Section 4: Frame Hygiene, Anti-Cofactoring (`NoAdjNonPrimRawNonComm`),
--            and `GuardedCoalescedWord`
-- ============================================================================

private theorem merged_D : ∀ {xs : List (TokL × ℕ)}, validD xs = true → GuardedMergedFrames specL xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_D (validD_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private theorem merged_N : ∀ {xs : List (TokR × ℕ)}, validN xs = true → GuardedMergedFrames specR xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_N (validN_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private theorem noAdjStride0_D : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_D (f :: rest)⟩

private theorem noAdjStride0_N : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_N (f :: rest)⟩

private theorem noTripleCommute_D : ∀ {xs : List (TokL × ℕ)}, validD xs = true → NoTripleCommute specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_D (validD_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | L0 =>
          cases t₂ with
          | L0 => nomatch hv
          | L1 => nomatch hv
          | L01 => exact absurd h12 (by decide)
      | L1 =>
          cases t₂ with
          | L0 => exact absurd h12 (by decide)
          | L1 => nomatch hv
          | L01 => exact absurd h12 (by decide)
      | L01 =>
          cases t₂ with
          | L0 => exact absurd h12 (by decide)
          | L1 => exact absurd h12 (by decide)
          | L01 => nomatch hv

private theorem noTripleCommute_N : ∀ {xs : List (TokR × ℕ)}, validN xs = true → NoTripleCommute specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_N (validN_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | R1 =>
          cases t₂ with
          | R1 => nomatch hv
          | R10 => exact absurd h12 (by decide)
      | R10 =>
          cases t₂ with
          | R1 => exact absurd h12 (by decide)
          | R10 => nomatch hv

private theorem no3Distinct_D : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_D ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private theorem no3Distinct_N : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_N ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private theorem anchored_D : ∀ {xs : List (TokL × ℕ)}, validD xs = true → GuardedAnchoredFrames specL xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | L0 => nomatch hv
      | L1 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
      | L01 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | _ :: f :: rest, hv => by
      change GuardedAnchoredFrames specL (f :: rest)
      exact anchored_D (validD_tail hv)

private theorem anchored_N : ∀ {xs : List (TokR × ℕ)}, validN xs = true → GuardedAnchoredFrames specR xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | R1 => nomatch hv
      | R10 => exact Or.inl ⟨1, by simp +decide [specL, specR], by simp +decide [specL, specR]⟩
  | _ :: f :: rest, hv => by
      change GuardedAnchoredFrames specR (f :: rest)
      exact anchored_N (validN_tail hv)

-- Cyclic-shift contradiction helpers for `NoAdjNonPrimRawNonComm` (7 valid pairs!)

private theorem getElem_pow_bit (b : Fin 2) (n i : ℕ) (hi : i < n) :
    (([b] : List (Fin 2)) ^ n)[i]? = some b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by omega)

private theorem getElem_pow01 (n i : ℕ) (hi : i < 2 * n) :
    (([0, 1] : List (Fin 2)) ^ n)[i]? = some (if i % 2 = 0 then (0 : Fin 2) else 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 =>
          change (([0, 1] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 2) % 2 = i % 2 by omega]

private theorem rot_getElem {u : List (Fin 2)} {p i : ℕ}
    (hp : p < u.length) (hi : i < u.length)
    (hrot : u.drop p ++ u.take p = u) :
    u[i]? = u[(i + p) % u.length]? := by
  have hget := congrArg (fun l : List (Fin 2) => l[i]?) hrot.symm
  by_cases hlt : i < u.length - p
  · rw [List.getElem?_append_left (by simp [List.length_drop]; omega),
      List.getElem?_drop, show p + i = (i + p) % u.length by
        rw [Nat.mod_eq_of_lt (by omega)]; omega] at hget
    exact hget
  · rw [List.getElem?_append_right (by simp [List.length_drop]; omega),
      List.length_drop, List.getElem?_take_of_lt (by omega),
      show i - (u.length - p) = (i + p) % u.length by
        have : i + p = (i - (u.length - p)) + u.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hget
    exact hget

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
    rcases hp with ⟨i, hi, hmod, hrot⟩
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

private theorem not_pp_of_rot {u v : List (Fin 2)} (k : ℕ) (hk : k ≤ u.length)
    (huv : v = u.drop k ++ u.take k) (hv : gsIsProperPower v = true → False) :
    gsIsProperPower u = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => hv ?_
  have hp : p < u.length := by omega
  have hvlen : v.length = u.length := by
    rw [huv, List.length_append, List.length_drop, List.length_take]; omega
  have hvget : ∀ j : ℕ, j < v.length → v[j]? = u[(j + k) % u.length]? := by
    intro j hj
    rw [huv]
    by_cases hlt : j < u.length - k
    · rw [List.getElem?_append_left (by simp [List.length_drop]; omega),
        List.getElem?_drop, show k + j = (j + k) % u.length by
          rw [Nat.mod_eq_of_lt (by omega)]; omega]
    · rw [List.getElem?_append_right (by simp [List.length_drop]; omega),
        List.length_drop, List.getElem?_take_of_lt (by omega),
        show j - (u.length - k) = (j + k) % u.length by
          have : j + k = (j - (u.length - k)) + u.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
  have hvrot : v.drop p ++ v.take p = v := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < v.length
    · have hrot_v : (v.drop p ++ v.take p)[j]? = v[(j + p) % v.length]? := by
        by_cases hlt : j < v.length - p
        · rw [List.getElem?_append_left (by simp [List.length_drop]; omega),
            List.getElem?_drop, show p + j = (j + p) % v.length by
              rw [Nat.mod_eq_of_lt (by omega)]; omega]
        · rw [List.getElem?_append_right (by simp [List.length_drop]; omega),
            List.length_drop, List.getElem?_take_of_lt (by omega),
            show j - (v.length - p) = (j + p) % v.length by
              have : j + p = (j - (v.length - p)) + v.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      rw [hrot_v, hvget _ (Nat.mod_lt _ (by omega)), hvget j hj]
      have hidx : ((j + p) % v.length + k) % u.length = ((j + k) % u.length + p) % u.length := by
        rw [hvlen, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((j + k) % u.length) p, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hidx, ← rot_getElem hp (i := (j + k) % u.length) (Nat.mod_lt _ (by omega)) hrot]
    · rw [List.getElem?_eq_none (by simp [List.length_drop, List.length_take]; omega),
        List.getElem?_eq_none (by omega)]
  unfold gsIsProperPower
  dsimp only
  split
  · omega
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨p - 1, by omega, by rw [show p - 1 + 1 = p by omega]; exact Nat.mod_eq_zero_of_dvd (hvlen ▸ hdvd),
      by rw [show p - 1 + 1 = p by omega]; exact hvrot⟩

private theorem rot_append_swap (a b : List (Fin 2)) :
    b ++ a = (a ++ b).drop a.length ++ (a ++ b).take a.length := by
  rw [List.drop_append_of_le_length (Nat.le_refl _),
    List.take_append_of_le_length (Nat.le_refl _),
    List.drop_length, List.nil_append, List.take_length]

private theorem not_pp_of_bitflip {u : List (Fin 2)}
    (hv : gsIsProperPower (u.map (fun b : Fin 2 => 1 - b)) = true → False) :
    gsIsProperPower u = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => hv ?_
  have hlen : (u.map (fun b : Fin 2 => 1 - b)).length = u.length := List.length_map _
  have hrot' : (u.map (fun b : Fin 2 => 1 - b)).drop p ++ (u.map (fun b : Fin 2 => 1 - b)).take p =
      u.map (fun b : Fin 2 => 1 - b) := by
    rw [← List.map_drop, ← List.map_take, ← List.map_append, hrot]
  unfold gsIsProperPower
  dsimp only
  split
  · omega
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨p - 1, by omega, by rw [show p - 1 + 1 = p by omega]; exact Nat.mod_eq_zero_of_dvd (hlen ▸ hdvd),
      by rw [show p - 1 + 1 = p by omega]; exact hrot'⟩

private theorem map_bitflip_pow (w : List (Fin 2)) (n : ℕ) :
    (w ^ n).map (fun b : Fin 2 => 1 - b) = (w.map (fun b : Fin 2 => 1 - b)) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [list_pow_succ_left, list_pow_succ_left, List.map_append, ih]

-- Base pair A: `[0,1]^(a+1) ++ [1]^(b+1)`
private theorem not_pp_01_1 (a b : ℕ) :
    gsIsProperPower (([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 2 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 2 * (a + 1) then (if i % 2 = 0 then (0 : Fin 2) else 1) else 1) := by
    intro i hi
    by_cases hlt : i < 2 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 2; omega),
        getElem_pow01 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 2 ≤ i; omega),
        list_pow_length, getElem_pow_bit 1 (b + 1) _ (by change i - (a + 1) * 2 < b + 1; omega), if_neg hlt]
  have h0 : u[0]? = some 0 := by rw [hget 0 (by omega)]; rfl
  have hp_zero : u[p]? = some 0 := by
    have hr := rot_getElem hp (i := 0) (by omega) hrot
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp] at hr; rw [← hr, h0]
  rw [hget p hp] at hp_zero
  by_cases h2 : p < 2 * (a + 1)
  · rw [if_pos h2] at hp_zero
    have hp_even : p % 2 = 0 := by
      by_cases he : p % 2 = 0
      · exact he
      · rw [if_neg he] at hp_zero; nomatch hp_zero
    have hlast_zero : u[2 * (a + 1) - 2]? = some 0 := by
      rw [hget (2 * (a + 1) - 2) (by omega), if_pos (by omega)]
      have : (2 * (a + 1) - 2) % 2 = 0 := by omega
      rw [if_pos this]
    have hr2 := rot_getElem hp (i := 2 * (a + 1) - 2) (by omega) hrot
    rw [hlast_zero] at hr2
    by_cases hwrap : 2 * (a + 1) - 2 + p < u.length
    · rw [Nat.mod_eq_of_lt hwrap, hget _ hwrap, if_neg (by omega)] at hr2; nomatch hr2
    · have h2dvd : 2 ∣ u.length := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp_even) hdvd
      have hbe : 1 ≤ b := by omega
      have h_u2 : u[u.length - 2]? = some 1 := by rw [hget (u.length - 2) (by omega), if_neg (by omega)]
      have hr3 := rot_getElem hp (i := u.length - 2) (by omega) hrot
      rw [h_u2, show (u.length - 2 + p) % u.length = p - 2 by
        have : u.length - 2 + p = (p - 2) + u.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
        hget (p - 2) (by omega), if_pos (by omega)] at hr3
      have hp2e : (p - 2) % 2 = 0 := by omega
      rw [if_pos hp2e] at hr3; nomatch hr3
  · rw [if_neg h2] at hp_zero; nomatch hp_zero

-- Base pair B: `[1]^(a+1) ++ [0]^(b+1)`
private theorem not_pp_1_0 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = (a + 1) + (b + 1) := by simp [u, list_pow_length]
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? = some (if i < a + 1 then (1 : Fin 2) else 0) := by
    intro i hi
    by_cases hlt : i < a + 1
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 1; omega),
        getElem_pow_bit 1 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 1 ≤ i; omega),
        list_pow_length, getElem_pow_bit 0 (b + 1) _ (by change i - (a + 1) * 1 < b + 1; omega), if_neg hlt]
  have hp1_val : u[p]? = some 1 := by
    have hr := rot_getElem hp (i := 0) (by omega) hrot
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp, hget 0 (by omega), if_pos (by omega)] at hr
    exact hr.symm
  rw [hget p hp] at hp1_val
  have hpa : p < a + 1 := by
    by_cases hlt : p < a + 1
    · exact hlt
    · rw [if_neg hlt] at hp1_val; nomatch hp1_val
  have ha1 : u[a]? = some 1 := by rw [hget a (by omega), if_pos (by omega)]
  have hra := rot_getElem hp (i := a) (by omega) hrot
  rw [ha1] at hra
  by_cases hwrap : a + p < u.length
  · rw [Nat.mod_eq_of_lt hwrap, hget (a + p) hwrap, if_neg (by omega)] at hra; nomatch hra
  · have hu1 : u[u.length - 1]? = some 0 := by rw [hget (u.length - 1) (by omega), if_neg (by omega)]
    have hr2 := rot_getElem hp (i := u.length - 1) (by omega) hrot
    rw [hu1, show (u.length - 1 + p) % u.length = p - 1 by
      have : u.length - 1 + p = (p - 1) + u.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
      hget (p - 1) (by omega), if_pos (by omega)] at hr2
    nomatch hr2

-- Derived pairs via rotation and bitflip!
private theorem not_pp_1_01 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_01_1 b a)

private theorem not_pp_10_1 (a b : ℕ) :
    gsIsProperPower (([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  -- Rotating `[1,0]^(a+1) ++ [1]^(b+1)` left by `1` gives `[0,1]^(a+1) ++ [1]^(b+1)`!
  refine not_pp_of_rot 1 (by simp [list_pow_length]; omega) ?_ (not_pp_01_1 a b)
  have h10 : ∀ k : ℕ, (([1, 0] : List (Fin 2)) ^ (k + 1)) = (1 : Fin 2) :: (([0, 1] : List (Fin 2)) ^ k ++ [(0 : Fin 2)]) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [list_pow_succ_left, ih]
        change (1 : Fin 2) :: (0 : Fin 2) :: (1 : Fin 2) :: (([0, 1] : List (Fin 2)) ^ k ++ [(0 : Fin 2)]) =
          (1 : Fin 2) :: (((0 : Fin 2) :: (1 : Fin 2) :: (([0, 1] : List (Fin 2)) ^ k)) ++ [(0 : Fin 2)])
        rfl
  rw [h10 a]
  change (([0, 1] : List (Fin 2)) ^ (a + 1)) ++ (([1] : List (Fin 2)) ^ (b + 1)) =
    (([0, 1] : List (Fin 2)) ^ a ++ [(0 : Fin 2)]) ++ (([1] : List (Fin 2)) ^ (b + 1)) ++ [(1 : Fin 2)]
  rw [show ([0, 1] : List (Fin 2)) ^ (a + 1) = ([0, 1] : List (Fin 2)) ^ a ++ [0, 1] by
    rw [list_pow_add]; rfl]
  have h1s : (([1] : List (Fin 2)) ^ (b + 1)) ++ [(1 : Fin 2)] =
      [(1 : Fin 2)] ++ (([1] : List (Fin 2)) ^ (b + 1)) := by
    induction b with
    | zero => rfl
    | succ b ih =>
        rw [list_pow_succ_left, List.append_assoc, ih]
  rw [List.append_assoc _ _ [(1 : Fin 2)], h1s]
  simp [List.append_assoc]

private theorem not_pp_1_10 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_10_1 b a)

private theorem not_pp_01_0 (a b : ℕ) :
    gsIsProperPower (([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_bitflip ?_
  rw [List.map_append, map_bitflip_pow, map_bitflip_pow]
  exact not_pp_10_1 a b

private theorem not_pp_0_01 (a b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_01_0 b a)

private theorem noAdjNonPrim_D : ∀ {xs : List (TokL × ℕ)}, validD xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.L0, _) :: (.L0, _) :: _, hv => by nomatch hv
  | (.L0, _) :: (.L1, _) :: _, hv => by nomatch hv
  | (.L1, _) :: (.L1, _) :: _, hv => by nomatch hv
  | (.L01, _) :: (.L01, _) :: _, hv => by nomatch hv
  | (.L0, a) :: (.L01, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (xs := (.L01, b) :: rest) hv⟩
      have h1 : specL.word .L0 ^ (specL.stride .L0 * a + specL.offset .L0) ++
          specL.word .L01 ^ (specL.stride .L01 * b + specL.offset .L01) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_01 a b hp
  | (.L1, a) :: (.L0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (xs := (.L0, b) :: rest) hv⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .L0 ^ (specL.stride .L0 * b + specL.offset .L0) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_0 a b hp
  | (.L1, a) :: (.L01, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (xs := (.L01, b) :: rest) hv⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .L01 ^ (specL.stride .L01 * b + specL.offset .L01) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_01 a b hp
  | (.L01, a) :: (.L0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (xs := (.L0, b) :: rest) hv⟩
      have h1 : specL.word .L01 ^ (specL.stride .L01 * a + specL.offset .L01) ++
          specL.word .L0 ^ (specL.stride .L0 * b + specL.offset .L0) =
          ([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_01_0 a b hp
  | (.L01, a) :: (.L1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (xs := (.L1, b) :: rest) hv⟩
      have h1 : specL.word .L01 ^ (specL.stride .L01 * a + specL.offset .L01) ++
          specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
          ([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_01_1 a b hp

private theorem noAdjNonPrim_N : ∀ {xs : List (TokR × ℕ)}, validN xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.R1, _) :: (.R1, _) :: _, hv => by nomatch hv
  | (.R10, _) :: (.R10, _) :: _, hv => by nomatch hv
  | (.R1, a) :: (.R10, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_N (xs := (.R10, b) :: rest) hv⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .R10 ^ (specR.stride .R10 * b + specR.offset .R10) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_10 a b hp
  | (.R10, a) :: (.R1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_N (xs := (.R1, b) :: rest) hv⟩
      have h1 : specR.word .R10 ^ (specR.stride .R10 * a + specR.offset .R10) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_10_1 a b hp

-- `takeNonTwPrefix` & `GuardedCoalescedWord` on both sides

private theorem takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by
  cases xs <;> rfl

private theorem takeNonTw_D01 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L01 ((.L01, d) :: rest) (f + 1) = [] := by
  change (if specL.word .L01 ≠ specL.word .L01 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private theorem takeNonTw_D1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L01 ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L01 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L01 ((.L1, d) :: rest) (f + 1) =
      if specL.word .L1 ≠ specL.word .L01 then
        ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
          takeNonTwPrefix specL .L01 rest
            (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L1 ≠ specL.word .L01), he]; rfl

private theorem takeNonTw_D0 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L01 ((.L0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L01 rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L0 * d + specL.offset .L0 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L01 ((.L0, d) :: rest) (f + 1) =
      if specL.word .L0 ≠ specL.word .L01 then
        ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)) ++
          takeNonTwPrefix specL .L01 rest
            (f + 1 - ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L0 ≠ specL.word .L01), he]; rfl

private theorem takeNonTw_N10 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R10 ((.R10, d) :: rest) (f + 1) = [] := by
  change (if specR.word .R10 ≠ specR.word .R10 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private theorem takeNonTw_N1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R10 ((.R1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R10 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R1 * d + specR.offset .R1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R10 ((.R1, d) :: rest) (f + 1) =
      if specR.word .R1 ≠ specR.word .R10 then
        ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)) ++
          takeNonTwPrefix specR .R10 rest
            (f + 1 - ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R1 ≠ specR.word .R10), he]; rfl

-- Dense side coalescing (`No01`: `1^k 0^m` never contains `[0, 1]`)
private def No01 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 1)

private theorem no01_nil : No01 [] :=
  fun i ⟨h, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private theorem no01_take {xs : List (Fin 2)} (h : No01 xs) (n : ℕ) : No01 (xs.take n) := by
  intro i ⟨h0, h1⟩
  by_cases hi : i + 1 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0
    rw [List.getElem?_take_of_lt hi] at h1
    exact h i ⟨h0, h1⟩
  · have hnone : (xs.take n)[i + 1]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h1; nomatch h1

private theorem no01_pow0 (n : ℕ) : No01 (([0] : List (Fin 2)) ^ n) := by
  intro i ⟨_, h1⟩
  by_cases hlt : i + 1 < n
  · rw [getElem_pow_bit 0 n (i + 1) hlt] at h1; nomatch h1
  · rw [List.getElem?_eq_none (by rw [list_pow_length]; change n * 1 ≤ i + 1; omega)] at h1; nomatch h1

private theorem no01_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No01 xs) :
    No01 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1⟩
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 1 n i hlt] at h0; nomatch h0
  · rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i; omega), list_pow_length] at h0
    rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i + 1; omega), list_pow_length] at h1
    change xs[i - n * 1]? = some 0 at h0
    change xs[i + 1 - n * 1]? = some 1 at h1
    have e0 : i - n * 1 = i - n := by omega
    have e1 : i + 1 - n * 1 = (i - n) + 1 := by omega
    rw [e0] at h0; rw [e1] at h1
    exact h (i - n) ⟨h0, h1⟩

private theorem takeNonTw_D_no01 : ∀ (xs : List (TokL × ℕ)) (fuel : ℕ),
    validD xs = true → No01 (takeNonTwPrefix specL .L01 xs fuel)
  | [], f, _ => by cases f <;> exact no01_nil
  | _ :: _, 0, _ => no01_nil
  | (.L01, _) :: _, _ + 1, _ => by rw [takeNonTw_D01]; exact no01_nil
  | (.L0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_D0]
      cases rest with
      | nil => nomatch hv
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | L0 => nomatch hv
          | L1 => nomatch hv
          | L01 =>
              have hnil : ∀ m, takeNonTwPrefix specL .L01 ((.L01, dg) :: rest2) m = [] := by
                intro m; cases m with
                | zero => exact takeNonTw_zero _ _ _
                | succ _ => exact takeNonTw_D01 _ _ _
              rw [hnil, List.append_nil]
              exact no01_take (no01_pow0 (d + 1)) (f + 1)
  | (.L1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_D1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 1) = 0; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        exact no01_take (by simpa using no01_pow1 (d + 1) no01_nil) (f + 1)
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 1 ≤ f + 1; omega)
        rw [htk]
        have hdec : f + 1 - (([1] : List (Fin 2)) ^ (d + 1)).length < f + 1 := by
          rw [list_pow_length]; change f + 1 - (d + 1) * 1 < f + 1; omega
        exact no01_pow1 (d + 1) (takeNonTw_D_no01 rest _ (validD_tail hv))
termination_by _ fuel _ => fuel

private theorem coalesced_D : ∀ {xs : List (TokL × ℕ)},
    validD xs = true → GuardedCoalescedWord specL .L01 xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_D (validD_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_D_no01 (f :: rest) (3 * (specL.word .L01).length) hv
      have hpow : (specL.word .L01 ^ 2) = [(0 : Fin 2), 1, 0, 1] := rfl
      have get_eq : ∀ k, k < 2 →
          (takeNonTwPrefix specL .L01 (f :: rest) (3 * (specL.word .L01).length))[p.length + k]? =
            ([(0 : Fin 2), 1, 0, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 4; omega)] at hq
        exact hq.symm
      exact hno p.length ⟨get_eq 0 (by omega), get_eq 1 (by omega)⟩

-- Nowhere-dense side coalescing (`No0`: non-`N10` prefix is pure `1`s)
private def No0 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, xs[i]? ≠ some (0 : Fin 2)

private theorem no0_nil : No0 [] :=
  fun i h => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private theorem no0_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No0 xs) :
    No0 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i hi
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 1 n i hlt] at hi; nomatch hi
  · rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i; omega), list_pow_length] at hi
    exact h _ hi

private theorem no0_take {xs : List (Fin 2)} (h : No0 xs) (n : ℕ) : No0 (xs.take n) := by
  intro i hi
  by_cases hlt : i < n
  · rw [List.getElem?_take_of_lt hlt] at hi; exact h i hi
  · have hnone : (xs.take n)[i]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at hi; nomatch hi

private theorem takeNonTw_N_no0 : ∀ (xs : List (TokR × ℕ)) (fuel : ℕ),
    No0 (takeNonTwPrefix specR .R10 xs fuel)
  | [], f => by cases f <;> exact no0_nil
  | _ :: _, 0 => no0_nil
  | (.R10, _) :: _, _ + 1 => by rw [takeNonTw_N10]; exact no0_nil
  | (.R1, d) :: rest, f + 1 => by
      rw [takeNonTw_N1]
      intro i hi
      set p := (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)
      by_cases hlt : i < p.length
      · rw [List.getElem?_append_left hlt] at hi
        exact no0_take (by simpa using no0_pow1 (d + 1) no0_nil) (f + 1) i hi
      · rw [List.getElem?_append_right (by omega)] at hi
        exact takeNonTw_N_no0 rest _ (i - p.length) hi

private theorem coalesced_N : ∀ (xs : List (TokR × ℕ)), GuardedCoalescedWord specR .R10 xs
  | [] => trivial
  | f :: rest => by
      refine ⟨?_, coalesced_N rest⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_N_no0 (f :: rest) (3 * (specR.word .R10).length)
      have hpow : (specR.word .R10 ^ 2) = [(1 : Fin 2), 0, 1, 0] := rfl
      have h1 : (takeNonTwPrefix specR .R10 (f :: rest) (3 * (specR.word .R10).length))[p.length + 1]? = some (0 : Fin 2) := by
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + 1]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + 1 - p.length = 1 by omega, hpow] at hq
        exact hq.symm
      exact hno (p.length + 1) h1

-- ============================================================================
-- Section 5: Global Injectivity (`evalStackCfg_inj`) & Nowhere-Density (`NoFactor [0, 0, 1]`)
-- ============================================================================

private def notHeadD (t : TokL) : List (TokL × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private def notHeadN (t : TokR) : List (TokR × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private theorem encD_head_zero_of_D0 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L0, d) :: xs)).head = 0 := by
  rw [encD_cons_D0, lb_pow_0_succ, ListBlank.head_cons]
private theorem encD_head_one_of_D1 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L1, d) :: xs)).head = 1 := by
  rw [encD_cons_D1, lb_pow_1_succ, ListBlank.head_cons]
private theorem encD_head_zero_of_D01 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L01, d) :: xs)).head = 0 := by
  rw [encD_cons_D01, lb_pow_01_succ, ListBlank.head_cons]

private theorem encD_ne_default_of_valid_cons : ∀ {f : TokL × ℕ} {xs : List (TokL × ℕ)},
    validD (f :: xs) = true → encGuardedHalf specL (f :: xs) ≠ default
  | (.L1, d), xs, _ => by
      intro heq
      rw [encD_cons_D1, lb_pow_1_succ] at heq
      have h0 := congrArg ListBlank.head heq
      rw [ListBlank.head_cons, head_default] at h0; nomatch h0
  | (.L01, d), xs, _ => by
      intro heq
      rw [encD_cons_D01, lb_pow_01_succ] at heq
      have h1 := congrArg (fun t : ListBlank (Fin 2) => t.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at h1; nomatch h1
  | (.L0, d), [], hv => by nomatch hv
  | (.L0, d), f₂ :: rest, hv => by
      intro heq
      rw [encD_cons_D0] at heq
      have hstrip : ∀ (k : ℕ) (t : ListBlank (Fin 2)), (([0] : List (Fin 2)) ^ k) +> t = default → t = default := by
        intro k t hk
        induction k with
        | zero => exact hk
        | succ k ih =>
            rw [lb_pow_0_succ] at hk
            have ht := congrArg ListBlank.tail hk
            rw [ListBlank.tail_cons, tail_default] at ht; exact ih ht
      exact encD_ne_default_of_valid_cons (validD_tail hv) (hstrip (d + 1) _ heq)

private theorem encD_D1_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (h1 : notHeadD .L1 xs₁) (h2 : notHeadD .L1 xs₂)
    (heq : encGuardedHalf specL ((.L1, d₁) :: xs₁) = encGuardedHalf specL ((.L1, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> encGuardedHalf specL xs₁ = (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases xs₁ with
          | nil => rw [encD_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | L1 => exact False.elim (h1 rfl)
              | L0 => rw [encD_head_zero_of_D0] at hhd; nomatch hhd
              | L01 => rw [encD_head_zero_of_D01] at hhd; nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases xs₂ with
          | nil => rw [encD_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | L1 => exact False.elim (h2 rfl)
              | L0 => rw [encD_head_zero_of_D0] at hhd; nomatch hhd
              | L01 => rw [encD_head_zero_of_D01] at hhd; nomatch hhd
      | succ d₂' =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encD_cons_D1, ← encD_cons_D1] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encD_D0_vs_D01_absurd {d₁ d₂ : ℕ} {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validD ((.L0, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specL ((.L0, d₁) :: xs₁) = encGuardedHalf specL ((.L01, d₂) :: xs₂)) :
    False := by
  cases xs₁ with
  | nil => nomatch hv1
  | cons g rest1 =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | L0 => nomatch hv1
      | L1 => nomatch hv1
      | L01 =>
          conv_lhs at heq => rw [encD_cons_D0, lb_pow_0_succ]
          conv_rhs at heq => rw [encD_cons_D01, lb_pow_01_succ]
          have ht1 := (lb_cons_inj heq).2
          have h0 : (([0] : List (Fin 2)) ^ d₁ +> encGuardedHalf specL ((.L01, dg) :: rest1)).head = 0 := by
            cases d₁ with
            | zero => exact encD_head_zero_of_D01 _ _
            | succ _ => rw [lb_pow_0_succ, ListBlank.head_cons]
          have hhd := congrArg ListBlank.head ht1
          rw [h0, ListBlank.head_cons] at hhd; nomatch hhd

private theorem encD_D01_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (h1 : notHeadD .L01 xs₁) (h2 : notHeadD .L01 xs₂)
    (hv1 : validD xs₁ = true) (hv2 : validD xs₂ = true)
    (heq : encGuardedHalf specL ((.L01, d₁) :: xs₁) = encGuardedHalf specL ((.L01, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  have hnot01 : ∀ {xs : List (TokL × ℕ)}, validD xs = true → notHeadD .L01 xs →
      ∀ t, encGuardedHalf specL xs = (0 : Fin 2) >> (1 : Fin 2) >> t → False := by
    intro xs hv hnt t h
    cases xs with
    | nil =>
        rw [encD_nil] at h
        have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) h
        rw [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h1; nomatch h1
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | L01 => exact False.elim (hnt rfl)
        | L1 =>
            have h0 := congrArg ListBlank.head h
            rw [encD_head_one_of_D1, ListBlank.head_cons] at h0; nomatch h0
        | L0 =>
            cases rest with
            | nil => nomatch hv
            | cons g2 rest2 =>
                rcases g2 with ⟨tg2, dg2⟩
                cases tg2 with
                | L0 => nomatch hv
                | L1 => nomatch hv
                | L01 =>
                    rw [encD_cons_D0, lb_pow_0_succ] at h
                    have ht1 := (lb_cons_inj h).2
                    have h0 : (([0] : List (Fin 2)) ^ dg +> encGuardedHalf specL ((.L01, dg2) :: rest2)).head = 0 := by
                      cases dg with
                      | zero => exact encD_head_zero_of_D01 _ _
                      | succ _ => rw [lb_pow_0_succ, ListBlank.head_cons]
                    have hhd := congrArg ListBlank.head ht1
                    rw [h0, ListBlank.head_cons] at hhd; nomatch hhd
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D01, encD_cons_D01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj heq).2).2⟩
      | succ d₂' =>
          rw [encD_cons_D01, encD_cons_D01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_01_succ] at htail
          exact False.elim (hnot01 hv1 h1 _ htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D01, encD_cons_D01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_01_succ] at htail
          exact False.elim (hnot01 hv2 h2 _ htail.symm)
      | succ d₂' =>
          rw [encD_cons_D01, encD_cons_D01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encD_cons_D01, ← encD_cons_D01] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encD_D0_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validD ((.L0, d₁) :: xs₁) = true) (hv2 : validD ((.L0, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specL ((.L0, d₁) :: xs₁) = encGuardedHalf specL ((.L0, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  cases xs₁ with
  | nil => nomatch hv1
  | cons g₁ rest₁ =>
      cases xs₂ with
      | nil => nomatch hv2
      | cons g₂ rest₂ =>
          rcases g₁ with ⟨tg₁, dg₁⟩
          rcases g₂ with ⟨tg₂, dg₂⟩
          cases tg₁ with
          | L0 => nomatch hv1
          | L1 => nomatch hv1
          | L01 =>
              cases tg₂ with
              | L0 => nomatch hv2
              | L1 => nomatch hv2
              | L01 =>
                  induction d₁ generalizing d₂ with
                  | zero =>
                      cases d₂ with
                      | zero =>
                          rw [encD_cons_D0, encD_cons_D0] at heq
                          change (0 : Fin 2) >> encGuardedHalf specL ((.L01, dg₁) :: rest₁) =
                            (0 : Fin 2) >> encGuardedHalf specL ((.L01, dg₂) :: rest₂) at heq
                          exact ⟨rfl, (lb_cons_inj heq).2⟩
                      | succ d₂' =>
                          rw [encD_cons_D0, encD_cons_D0] at heq
                          change (0 : Fin 2) >> encGuardedHalf specL ((.L01, dg₁) :: rest₁) =
                            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL ((.L01, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encD_cons_D0] at ht
                          have hv2' : validD ((.L0, d₂') :: (.L01, dg₂) :: rest₂) = true := hv2
                          exact False.elim (encD_D0_vs_D01_absurd hv2' ht.symm)
                  | succ d₁' ih =>
                      cases d₂ with
                      | zero =>
                          rw [encD_cons_D0, encD_cons_D0] at heq
                          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL ((.L01, dg₁) :: rest₁)) =
                            (0 : Fin 2) >> encGuardedHalf specL ((.L01, dg₂) :: rest₂) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encD_cons_D0] at ht
                          have hv1' : validD ((.L0, d₁') :: (.L01, dg₁) :: rest₁) = true := hv1
                          exact False.elim (encD_D0_vs_D01_absurd hv1' ht)
                      | succ d₂' =>
                          rw [encD_cons_D0, encD_cons_D0] at heq
                          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL ((.L01, dg₁) :: rest₁)) =
                            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL ((.L01, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encD_cons_D0, ← encD_cons_D0] at ht
                          have ⟨hd, hr⟩ := ih d₂' hv1 hv2 ht
                          exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encD_inj : ∀ {xs₁ xs₂ : List (TokL × ℕ)},
    validD xs₁ = true → validD xs₂ = true →
    encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, hv2, heq => absurd heq.symm (encD_ne_default_of_valid_cons hv2)
  | f :: _, [], hv1, _, heq => absurd heq (encD_ne_default_of_valid_cons hv1)
  | (.L1, _) :: _, (.L0, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_one_of_D1, encD_head_zero_of_D0] at h; nomatch h
  | (.L1, _) :: _, (.L01, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_one_of_D1, encD_head_zero_of_D01] at h; nomatch h
  | (.L0, _) :: _, (.L1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_zero_of_D0, encD_head_one_of_D1] at h; nomatch h
  | (.L01, _) :: _, (.L1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_zero_of_D01, encD_head_one_of_D1] at h; nomatch h
  | (.L0, _) :: _, (.L01, _) :: _, hv1, _, heq => False.elim (encD_D0_vs_D01_absurd hv1 heq)
  | (.L01, _) :: _, (.L0, _) :: _, _, hv2, heq => False.elim (encD_D0_vs_D01_absurd hv2 heq.symm)
  | (.L1, d₁) :: rest₁, (.L1, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadD .L1 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => exact fun h => nomatch h | L1 => nomatch hv1 | L01 => exact fun h => nomatch h
      have h2 : notHeadD .L1 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => exact fun h => nomatch h | L1 => nomatch hv2 | L01 => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encD_D1_cancel d₁ d₂ h1 h2 heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]
  | (.L01, d₁) :: rest₁, (.L01, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadD .L01 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => exact fun h => nomatch h | L1 => exact fun h => nomatch h | L01 => nomatch hv1
      have h2 : notHeadD .L01 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L0 => exact fun h => nomatch h | L1 => exact fun h => nomatch h | L01 => nomatch hv2
      have ⟨hd, hr⟩ := encD_D01_cancel d₁ d₂ h1 h2 (validD_tail hv1) (validD_tail hv2) heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]
  | (.L0, d₁) :: rest₁, (.L0, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encD_D0_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]

-- Nowhere-dense side injectivity (`N1 = [1]`, `N10 = [1, 0]`, tail cannot be `N1`!)

private theorem encN_head_one (f : TokR × ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR (f :: xs)).head = 1 := by
  rcases f with ⟨t, d⟩
  cases t with
  | R1 => rw [encN_cons_N1, lb_pow_1_succ, ListBlank.head_cons]
  | R10 => rw [encN_cons_N10, lb_pow_10_succ, ListBlank.head_cons]

private theorem encN_ne_default_of_cons (f : TokR × ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (f :: xs) ≠ default := by
  intro heq
  have h0 := congrArg ListBlank.head heq
  rw [encN_head_one, head_default] at h0; nomatch h0

private theorem encN_N1_vs_N10_absurd {d₁ d₂ : ℕ} {xs₁ xs₂ : List (TokR × ℕ)}
    (hv1 : validN ((.R1, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specR ((.R1, d₁) :: xs₁) = encGuardedHalf specR ((.R10, d₂) :: xs₂)) :
    False := by
  cases xs₁ with
  | nil => nomatch hv1
  | cons g rest1 =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R1 => nomatch hv1
      | R10 =>
          conv_lhs at heq => rw [encN_cons_N1, lb_pow_1_succ]
          conv_rhs at heq => rw [encN_cons_N10, lb_pow_10_succ]
          have ht1 := (lb_cons_inj heq).2
          have h1 : (([1] : List (Fin 2)) ^ d₁ +> encGuardedHalf specR ((.R10, dg) :: rest1)).head = 1 := by
            cases d₁ with
            | zero => exact encN_head_one _ _
            | succ _ => rw [lb_pow_1_succ, ListBlank.head_cons]
          have hhd := congrArg ListBlank.head ht1
          rw [h1, ListBlank.head_cons] at hhd; nomatch hhd

private theorem encN_N10_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (h1 : notHeadN .R10 xs₁) (h2 : notHeadN .R10 xs₂)
    (hv1 : validN xs₁ = true) (hv2 : validN xs₂ = true)
    (heq : encGuardedHalf specR ((.R10, d₁) :: xs₁) = encGuardedHalf specR ((.R10, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  have hnot10 : ∀ {xs : List (TokR × ℕ)}, validN xs = true → notHeadN .R10 xs →
      ∀ t, encGuardedHalf specR xs = (1 : Fin 2) >> (0 : Fin 2) >> t → False := by
    intro xs hv hnt t h
    cases xs with
    | nil =>
        rw [encN_nil] at h
        have h0 := congrArg ListBlank.head h
        rw [head_default, ListBlank.head_cons] at h0; nomatch h0
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | R10 => exact False.elim (hnt rfl)
        | R1 =>
            cases rest with
            | nil => nomatch hv
            | cons g2 rest2 =>
                rcases g2 with ⟨tg2, dg2⟩
                cases tg2 with
                | R1 => nomatch hv
                | R10 =>
                    rw [encN_cons_N1, lb_pow_1_succ] at h
                    have ht1 := (lb_cons_inj h).2
                    have h1' : (([1] : List (Fin 2)) ^ dg +> encGuardedHalf specR ((.R10, dg2) :: rest2)).head = 1 := by
                      cases dg with
                      | zero => exact encN_head_one _ _
                      | succ _ => rw [lb_pow_1_succ, ListBlank.head_cons]
                    have hhd := congrArg ListBlank.head ht1
                    rw [h1', ListBlank.head_cons] at hhd; nomatch hhd
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encN_cons_N10, encN_cons_N10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj heq).2).2⟩
      | succ d₂' =>
          rw [encN_cons_N10, encN_cons_N10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_10_succ] at htail
          exact False.elim (hnot10 hv1 h1 _ htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encN_cons_N10, encN_cons_N10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_10_succ] at htail
          exact False.elim (hnot10 hv2 h2 _ htail.symm)
      | succ d₂' =>
          rw [encN_cons_N10, encN_cons_N10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encN_cons_N10, ← encN_cons_N10] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encN_N1_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (hv1 : validN ((.R1, d₁) :: xs₁) = true) (hv2 : validN ((.R1, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specR ((.R1, d₁) :: xs₁) = encGuardedHalf specR ((.R1, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  cases xs₁ with
  | nil => nomatch hv1
  | cons g₁ rest₁ =>
      cases xs₂ with
      | nil => nomatch hv2
      | cons g₂ rest₂ =>
          rcases g₁ with ⟨tg₁, dg₁⟩
          rcases g₂ with ⟨tg₂, dg₂⟩
          cases tg₁ with
          | R1 => nomatch hv1
          | R10 =>
              cases tg₂ with
              | R1 => nomatch hv2
              | R10 =>
                  induction d₁ generalizing d₂ with
                  | zero =>
                      cases d₂ with
                      | zero =>
                          rw [encN_cons_N1, encN_cons_N1] at heq
                          change (1 : Fin 2) >> encGuardedHalf specR ((.R10, dg₁) :: rest₁) =
                            (1 : Fin 2) >> encGuardedHalf specR ((.R10, dg₂) :: rest₂) at heq
                          exact ⟨rfl, (lb_cons_inj heq).2⟩
                      | succ d₂' =>
                          rw [encN_cons_N1, encN_cons_N1] at heq
                          change (1 : Fin 2) >> encGuardedHalf specR ((.R10, dg₁) :: rest₁) =
                            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR ((.R10, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encN_cons_N1] at ht
                          have hv2' : validN ((.R1, d₂') :: (.R10, dg₂) :: rest₂) = true := hv2
                          exact False.elim (encN_N1_vs_N10_absurd hv2' ht.symm)
                  | succ d₁' ih =>
                      cases d₂ with
                      | zero =>
                          rw [encN_cons_N1, encN_cons_N1] at heq
                          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR ((.R10, dg₁) :: rest₁)) =
                            (1 : Fin 2) >> encGuardedHalf specR ((.R10, dg₂) :: rest₂) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encN_cons_N1] at ht
                          have hv1' : validN ((.R1, d₁') :: (.R10, dg₁) :: rest₁) = true := hv1
                          exact False.elim (encN_N1_vs_N10_absurd hv1' ht)
                      | succ d₂' =>
                          rw [encN_cons_N1, encN_cons_N1] at heq
                          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR ((.R10, dg₁) :: rest₁)) =
                            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR ((.R10, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encN_cons_N1, ← encN_cons_N1] at ht
                          have ⟨hd, hr⟩ := ih d₂' hv1 hv2 ht
                          exact ⟨congrArg Nat.succ hd, hr⟩

private theorem encN_inj : ∀ {xs₁ xs₂ : List (TokR × ℕ)},
    validN xs₁ = true → validN xs₂ = true →
    encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, _, heq => absurd heq.symm (encN_ne_default_of_cons f _)
  | f :: _, [], _, _, heq => absurd heq (encN_ne_default_of_cons f _)
  | (.R1, _) :: _, (.R10, _) :: _, hv1, _, heq => False.elim (encN_N1_vs_N10_absurd hv1 heq)
  | (.R10, _) :: _, (.R1, _) :: _, _, hv2, heq => False.elim (encN_N1_vs_N10_absurd hv2 heq.symm)
  | (.R1, d₁) :: rest₁, (.R1, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encN_N1_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encN_inj (validN_tail hv1) (validN_tail hv2) hr]
  | (.R10, d₁) :: rest₁, (.R10, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadN .R10 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => exact fun h => nomatch h | R10 => nomatch hv1
      have h2 : notHeadN .R10 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => exact fun h => nomatch h | R10 => nomatch hv2
      have ⟨hd, hr⟩ := encN_N10_cancel d₁ d₂ h1 h2 (validN_tail hv1) (validN_tail hv2) heq
      rw [hd, encN_inj (validN_tail hv1) (validN_tail hv2) hr]

private theorem listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private theorem evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv1 hv2 heq
  have ⟨_, hvD1, hvN1⟩ := (evalValid_iff _).mp hv1
  have ⟨_, hvD2, hvN2⟩ := (evalValid_iff _).mp hv2
  dsimp only at hvD1 hvN1 hvD2 hvN2
  cases m₁ with
  | mBR =>
      cases m₂ with
      | mBR =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            congrArg (fun c => c.tape.left) heq
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.right) heq)
          rw [encD_inj hvD1 hvD2 hL, encN_inj hvN1 hvN2 hR]
      | mFL => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mFL =>
      cases m₂ with
      | mBR => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFL =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.left) heq)
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            congrArg (fun c => c.tape.right) heq
          rw [encD_inj hvD1 hvD2 hL, encN_inj hvN1 hvN2 hR]

-- Nowhere-dense side constructive `NoFactor [0, 0, 1]`

private def No001LB (t : ListBlank (Fin 2)) : Prop :=
  ∀ pos : ℕ, ¬ (t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)

private def IsNStream (t : ListBlank (Fin 2)) : Prop :=
  t = default ∨ ∃ t', t = (1 : Fin 2) >> t'

private theorem nth_cons_zero (a : Fin 2) (t : ListBlank (Fin 2)) : (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]
private theorem nth_cons_succ (a : Fin 2) (t : ListBlank (Fin 2)) (n : ℕ) :
    (a >> t).nth (n + 1) = t.nth n := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private theorem no001LB_default : No001LB (default : ListBlank (Fin 2)) := by
  intro pos ⟨_, _, h2⟩
  rw [default_nth] at h2; nomatch h2

private theorem no001LB_cons1 {t : ListBlank (Fin 2)} (h : No001LB t) : No001LB ((1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero => rw [nth_cons_zero] at h0; nomatch h0
  | succ pos =>
      rw [nth_cons_succ] at h0
      rw [nth_cons_succ] at h1
      rw [show pos + 1 + 2 = (pos + 2) + 1 by omega, nth_cons_succ] at h2
      exact h pos ⟨h0, h1, h2⟩

private theorem no001LB_cons0_stream {t : ListBlank (Fin 2)} (hs : IsNStream t) (h : No001LB t) :
    No001LB ((0 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero =>
      rcases hs with rfl | ⟨t', rfl⟩
      · rw [show (0 : ℕ) + 2 = 1 + 1 by omega, nth_cons_succ, default_nth] at h2; nomatch h2
      · rw [nth_cons_succ, nth_cons_zero] at h1; nomatch h1
  | succ pos =>
      rw [nth_cons_succ] at h0
      rw [nth_cons_succ] at h1
      rw [show pos + 1 + 2 = (pos + 2) + 1 by omega, nth_cons_succ] at h2
      exact h pos ⟨h0, h1, h2⟩

private theorem no001LB_pow1 (n : ℕ) {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((([1] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [lb_pow_1_succ]; exact no001LB_cons1 ih

private theorem no001LB_pow10 (n : ℕ) {t : ListBlank (Fin 2)} (hs : IsNStream t) (h : No001LB t) :
    No001LB ((([1, 0] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      have hs' : IsNStream ((([1, 0] : List (Fin 2)) ^ n) +> t) := by
        cases n with
        | zero => exact hs
        | succ _ => exact Or.inr ⟨_, rfl⟩
      rw [lb_pow_10_succ]
      exact no001LB_cons1 (no001LB_cons0_stream hs' ih)

private theorem isNStream_encN (xs : List (TokR × ℕ)) : IsNStream (encGuardedHalf specR xs) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact Or.inr ⟨_, by rw [encN_cons_N1, lb_pow_1_succ]⟩
      | R10 => exact Or.inr ⟨_, by rw [encN_cons_N10, lb_pow_10_succ]⟩

private theorem no001LB_encN : ∀ xs : List (TokR × ℕ), No001LB (encGuardedHalf specR xs)
  | [] => no001LB_default
  | (.R1, d) :: rs => by rw [encN_cons_N1]; exact no001LB_pow1 (d + 1) (no001LB_encN rs)
  | (.R10, d) :: rs => by
      rw [encN_cons_N10]
      exact no001LB_pow10 (d + 1) (isNStream_encN rs) (no001LB_encN rs)

private theorem nd_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specR s.R) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 : (encGuardedHalf specR s.R).nth pos = 0 := hmatch 0 (by decide)
  have h1 : (encGuardedHalf specR s.R).nth (pos + 1) = 0 := hmatch 1 (by decide)
  have h2 : (encGuardedHalf specR s.R).nth (pos + 2) = 1 := hmatch 2 (by decide)
  exact no001LB_encN s.R pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 6: Push / Dec Validity, Encoding, Bit-Length, & `HalfUpdate` Lemmas
-- ============================================================================

private theorem hu_id {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private theorem hu_pop_head {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    HalfUpdate spec (f :: rest) rest (guardedFrameBitLen spec f) 0 false := by
  refine Or.inl ⟨[f], [], rest, rfl, rfl, ?_, rfl, rfl⟩
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons]

private theorem hu_prepend {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (w : List (Tok × ℕ)) (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec (w ++ xs) xs' (guardedStackBitLen spec w + rd) wr p := by
  rcases h with ⟨u, v, rest, rfl, rfl, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, hrd, hwr, hp⟩
  · refine Or.inl ⟨w ++ u, v, rest, (List.append_assoc w u rest).symm, rfl, ?_, hwr, hp⟩
    rw [bitLen_append, hrd]
  · refine Or.inr ⟨w ++ u, v, t, d, d', rest, (List.append_assoc w u ((t, d) :: rest)).symm, rfl, hs, ?_, hwr, hp⟩
    rw [bitLen_append, hrd, Nat.add_assoc]

private theorem hu_prepend_out {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (w : List (Tok × ℕ)) (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec xs (w ++ xs') rd (guardedStackBitLen spec w + wr) p := by
  rcases h with ⟨u, v, rest, rfl, rfl, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, hrd, hwr, hp⟩
  · refine Or.inl ⟨u, w ++ v, rest, rfl, (List.append_assoc w v rest).symm, hrd, ?_, hp⟩
    rw [bitLen_append, hwr]
  · refine Or.inr ⟨u, w ++ v, t, d, d', rest, rfl, (List.append_assoc w v ((t, d') :: rest)).symm, hs, hrd, ?_, hp⟩
    rw [bitLen_append, hwr, Nat.add_assoc]

-- `pushD1`
private theorem validD_pushD1 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (pushD1 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              change validD ((.L1, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L0 => exact hv
          | L01 => exact hv

private theorem headD1_pushD1 (n : ℕ) (xs : List (TokL × ℕ)) (hn : 1 ≤ n) :
    ∃ a rest, pushD1 n xs = (.L1, a) :: rest := by
  cases n with
  | zero => omega
  | succ n' =>
      cases xs with
      | nil => exact ⟨n', [], rfl⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 => exact ⟨d + n' + 1, rest, rfl⟩
          | L0 => exact ⟨n', (.L0, d) :: rest, rfl⟩
          | L01 => exact ⟨n', (.L01, d) :: rest, rfl⟩

private theorem encD_pushD1 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushD1 n xs) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushD1]; rw [encD_cons_D1, encD_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushD1]; rw [encD_cons_D1, encD_cons_D1,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | L0 => simp only [pushD1]; rw [encD_cons_D1]
          | L01 => simp only [pushD1]; rw [encD_cons_D1]

private theorem blD_pushD1 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushD1 n xs) = n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp [pushD1]
  | succ n' =>
      cases xs with
      | nil => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]; omega
          | L0 => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]
          | L01 => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]

private theorem huD_pushD1 (n : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushD1 n xs) 0 n false := by
  cases n with
  | zero => exact hu_id specL xs
  | succ n' =>
      cases xs with
      | nil =>
          refine Or.inl ⟨[], [(.L1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              refine Or.inr ⟨[], [], .L1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · exact (decide_eq_false (by omega)).symm
          | L0 =>
              refine Or.inl ⟨[], [(.L1, n')], (.L0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          | L01 =>
              refine Or.inl ⟨[], [(.L1, n')], (.L01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

-- `pushD01`
private theorem validD_pushD01 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (pushD01 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              change validD ((.L01, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L0 => exact hv
          | L1 => exact hv

private theorem encD_pushD01 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushD01 n xs) = (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushD01]; rw [encD_cons_D01, encD_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              simp only [pushD01]; rw [encD_cons_D01, encD_cons_D01,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | L0 => simp only [pushD01]; rw [encD_cons_D01]
          | L1 => simp only [pushD01]; rw [encD_cons_D01]

private theorem blD_pushD01 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushD01 n xs) = 2 * n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp [pushD01]
  | succ n' =>
      cases xs with
      | nil => simp [pushD01, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D01]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 => simp [pushD01, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D01]; omega
          | L0 => simp [pushD01, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D01]
          | L1 => simp [pushD01, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D01]

private theorem huD_pushD01 (n : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushD01 n xs) 0 (2 * n) false := by
  cases n with
  | zero => exact hu_id specL xs
  | succ n' =>
      cases xs with
      | nil =>
          refine Or.inl ⟨[], [(.L01, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L01 =>
              refine Or.inr ⟨[], [], .L01, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · exact (decide_eq_false (by omega)).symm
          | L0 =>
              refine Or.inl ⟨[], [(.L01, n')], (.L0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          | L1 =>
              refine Or.inl ⟨[], [(.L01, n')], (.L1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

-- `pushD0One`
private theorem validD_pushD0One {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (pushD0One xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          change validD ((.L0, d + 1) :: rest) = true
          cases rest with
          | nil => nomatch hv
          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
      | L01 => exact hv
      | L1 =>
          cases d with
          | zero => exact validD_pushD01 1 (validD_tail hv)
          | succ d' =>
              change validD ((.L01, 0) :: (.L1, d') :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem encD_pushD0One (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushD0One xs) = (0 : Fin 2) >> encGuardedHalf specL xs := by
  cases xs with
  | nil => exact zero_cons_default.symm
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          simp only [pushD0One]; rw [encD_cons_D0, encD_cons_D0, lb_pow_0_succ]
      | L01 =>
          simp only [pushD0One]; rw [encD_cons_D0]; rfl
      | L1 =>
          cases d with
          | zero =>
              simp only [pushD0One]; rw [encD_pushD01, encD_cons_D1]; rfl
          | succ d' =>
              simp only [pushD0One]; rw [encD_cons_D01, encD_cons_D1, encD_cons_D1, lb_pow_1_succ]; rfl

private theorem blD_pushD0One_cons (f : TokL × ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushD0One (f :: rest)) = 1 + guardedStackBitLen specL (f :: rest) := by
  rcases f with ⟨t, d⟩
  cases t with
  | L0 => simp [pushD0One, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
  | L01 => simp [pushD0One, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]
  | L1 =>
      cases d with
      | zero => rw [pushD0One, blD_pushD01]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]; omega
      | succ d' => simp [pushD0One, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D01, blD_D1]; omega

private theorem huD_pushD0One_cons (f : TokL × ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (f :: rest) (pushD0One (f :: rest)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 2 ∧ (p = true → rd = 1 ∧ wr = 2) := by
  rcases f with ⟨t, d⟩
  cases t with
  | L0 =>
      refine ⟨0, 1, false, Or.inr ⟨[], [], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun h => by nomatch h⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · exact (decide_eq_false (by omega)).symm
  | L01 =>
      refine ⟨0, 1, false, Or.inl ⟨[], [(.L0, 0)], (.L01, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
        by omega, by omega, fun h => by nomatch h⟩
  | L1 =>
      cases d with
      | zero =>
          have h := hu_prepend specL [(.L1, 0)] (huD_pushD01 1 rest)
          refine ⟨1, 2, false, ?_, by omega, by omega, fun h => by nomatch h⟩
          simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1, pushD0One] using h
      | succ d' =>
          refine ⟨1, 2, decide (2 ≤ d' + 1),
            Or.inr ⟨[], [(.L01, 0)], .L1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem huD_pushD0One (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (pushD0One xs) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 2 ∧ (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (pushD0One xs)) := by
  cases xs with
  | nil => exact ⟨0, 0, false, hu_id specL [], by omega, by omega, fun h => by nomatch h⟩
  | cons f rest =>
      have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huD_pushD0One_cons f rest
      exact ⟨rd, wr, p, hhu, hrd, hwr, fun _ => by rw [blD_pushD0One_cons]; omega⟩

-- `pushD10One` & `pushD10s`
private theorem validD_pushD10One {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (pushD10One xs) = true :=
  validD_pushD1 1 (validD_pushD0One hv)

private theorem encD_pushD10One (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushD10One xs) = (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL xs := by
  rw [pushD10One, encD_pushD1, encD_pushD0One]; rfl

private theorem blD_pushD10One_cons (f : TokL × ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushD10One (f :: rest)) = 2 + guardedStackBitLen specL (f :: rest) := by
  rw [pushD10One, blD_pushD1, blD_pushD0One_cons]; omega

private theorem huD_pushD10s (k : ℕ) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (pushD10s (k + 1) xs) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 2 * (k + 1) + 1 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (pushD10s (k + 1) xs)) := by
  cases xs with
  | nil =>
      refine ⟨0, guardedStackBitLen specL (pushD10s (k + 1) []), false,
        Or.inl ⟨[], pushD10s (k + 1) [], [], rfl, by simp, rfl, rfl, rfl⟩,
        by omega, ?_, fun h => by nomatch h⟩
      rw [pushD10s, blD_pushD1, blD_pushD01]; simp [pushD0One, guardedStackBitLen_nil, guardedStackBitLen_cons]; omega
  | cons f rest =>
      have hbl_lt : guardedStackBitLen specL (f :: rest) < guardedStackBitLen specL (pushD10s (k + 1) (f :: rest)) := by
        rw [pushD10s, blD_pushD1, blD_pushD01, blD_pushD0One_cons]; omega
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          cases k with
          | zero =>
              refine ⟨0, 2, false, Or.inr ⟨[], [(.L1, 0)], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              · exact (decide_eq_false (by omega)).symm
          | succ k' =>
              refine ⟨0, 2 * (k' + 2), false,
                Or.inr ⟨[], [(.L1, 0), (.L01, k')], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              · exact (decide_eq_false (by omega)).symm
      | L01 =>
          cases k with
          | zero =>
              refine ⟨0, 2, false, Or.inl ⟨[], [(.L1, 0), (.L0, 0)], (.L01, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | succ k' =>
              refine ⟨0, 2 * (k' + 2), false,
                Or.inl ⟨[], [(.L1, 0), (.L01, k'), (.L0, 0)], (.L01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | L1 =>
          cases d with
          | zero =>
              -- `pushD0One ((.D1, 0) :: rest) = pushD01 1 rest`
              -- `pushD01 k (pushD01 1 rest) = pushD01 (k + 1) rest` (starts with `D01`!)
              -- `pushD1 1 (...) = (.D1, 0) :: pushD01 (k + 1) rest`
              have hpush : pushD10s (k + 1) ((.L1, 0) :: rest) = (.L1, 0) :: pushD01 (k + 1) rest := by
                simp only [pushD10s, pushD0One]
                cases rest with
                | nil => cases k <;> simp [pushD01, pushD1]
                | cons g r2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg <;> (cases k <;> simp [pushD01, pushD1]; try omega)
              rw [hpush]
              have h := hu_prepend_out specL [(.L1, 0)] (hu_prepend specL [(.L1, 0)] (huD_pushD01 (k + 1) rest))
              refine ⟨1, 1 + 2 * (k + 1), false, ?_, by omega, by omega, fun h => by nomatch h⟩
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1] using h
          | succ d' =>
              refine ⟨1, 2 * (k + 1) + 1, decide (2 ≤ d' + 1),
                Or.inr ⟨[], [(.L1, 0), (.L01, k)], .L1, d' + 1, d', rest, rfl, ?_, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun _ => hbl_lt⟩
              · cases k <;> simp [pushD10s, pushD0One, pushD01, pushD1]
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem validD_pushD10s (k : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (pushD10s k xs) = true := by
  cases k with
  | zero => exact hv
  | succ k' => exact validD_pushD1 1 (validD_pushD01 k' (validD_pushD0One hv))

private theorem encD_pushD10s (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushD10s k xs) = (([1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specL xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      rw [pushD10s, encD_pushD1, encD_pushD01, encD_pushD0One]
      have h10 : ∀ m (t : ListBlank (Fin 2)),
          (([1, 0] : List (Fin 2)) ^ (m + 1)) +> t =
            (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> t)) := by
        intro m t
        induction m with
        | zero => rfl
        | succ m ih =>
            rw [lb_pow_10_succ, ih, lb_pow_01_succ]
      exact (h10 k' _).symm

private theorem blD_pushD10s_cons (k : ℕ) (f : TokL × ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushD10s k (f :: rest)) = 2 * k + guardedStackBitLen specL (f :: rest) := by
  cases k with
  | zero => simp [pushD10s]
  | succ k' => rw [pushD10s, blD_pushD1, blD_pushD01, blD_pushD0One_cons]; omega

-- `repD0_01` & `pushD100s` (closed-form for `mBR` / `mCL` on `N1`!)
private theorem validD_repD0_01_append (k : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true)
    (hhd : ∃ d rest, xs = (.L0, d) :: rest) :
    validD (repD0_01 k ++ xs) = true := by
  induction k with
  | zero => exact hv
  | succ k ih =>
      change validD ((.L0, 0) :: (.L01, 0) :: (repD0_01 k ++ xs)) = true
      cases k with
      | zero =>
          rcases hhd with ⟨d, rest, rfl⟩
          exact hv
      | succ _ => exact ih

private theorem headD0_pushD0One_pushD0One_D1 (a : ℕ) (rest : List (TokL × ℕ)) :
    ∃ r, pushD0One (pushD0One ((.L1, a) :: rest)) = (.L0, 0) :: r := by
  cases a with
  | zero =>
      simp only [pushD0One]
      cases rest with
      | nil => exact ⟨[(.L01, 0)], rfl⟩
      | cons g r2 => rcases g with ⟨tg, dg⟩; cases tg <;> exact ⟨_, rfl⟩
  | succ a' => exact ⟨(.L01, 0) :: (.L1, a') :: rest, rfl⟩

private theorem validD_pushD100s_D1 (q a : ℕ) {rest : List (TokL × ℕ)}
    (hv : validD ((.L1, a) :: rest) = true) :
    validD (pushD100s q ((.L1, a) :: rest)) = true := by
  cases q with
  | zero => exact hv
  | succ q' =>
      have hv2 := validD_pushD0One (validD_pushD0One hv)
      have ⟨r, hr⟩ := headD0_pushD0One_pushD0One_D1 a rest
      have hv3 := validD_repD0_01_append q' hv2 ⟨0, r, hr⟩
      change validD ((.L1, 0) :: (repD0_01 q' ++ pushD0One (pushD0One ((.L1, a) :: rest)))) = true
      cases q' with
      | zero => rw [repD0_01, List.nil_append, hr]; rw [hr] at hv2; exact hv2
      | succ _ => exact hv3

private theorem encD_repD0_01_append (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (repD0_01 k ++ xs) =
      (([0, 0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change encGuardedHalf specL ((.L0, 0) :: (.L01, 0) :: (repD0_01 k ++ xs)) = _
      rw [encD_cons_D0, encD_cons_D01, ih, list_pow_succ_left, append_assoc_lb]; rfl

private theorem encD_pushD100s (q : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushD100s q xs) =
      (([1, 0, 0] : List (Fin 2)) ^ q) +> encGuardedHalf specL xs := by
  cases q with
  | zero => rfl
  | succ q' =>
      change encGuardedHalf specL ((.L1, 0) :: (repD0_01 q' ++ pushD0One (pushD0One xs))) = _
      rw [encD_cons_D1, encD_repD0_01_append, encD_pushD0One, encD_pushD0One]
      have h100 : ∀ m (t : ListBlank (Fin 2)),
          (([1, 0, 0] : List (Fin 2)) ^ (m + 1)) +> t =
            (1 : Fin 2) >> ((([0, 0, 1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> (0 : Fin 2) >> t)) := by
        intro m t
        induction m with
        | zero => rfl
        | succ m ih =>
            change (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0, 0] : List (Fin 2)) ^ (m + 1)) +> t) = _
            rw [ih]; rfl
      exact (h100 q' _).symm

private theorem blD_repD0_01 (k : ℕ) :
    guardedStackBitLen specL (repD0_01 k) = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change guardedFrameBitLen specL (.L0, 0) +
        (guardedFrameBitLen specL (.L01, 0) + guardedStackBitLen specL (repD0_01 k)) = 3 * (k + 1)
      rw [blD_D0, blD_D01, ih]; omega

private theorem blD_pushD100s_D1 (q a : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushD100s q ((.L1, a) :: rest)) =
      3 * q + guardedStackBitLen specL ((.L1, a) :: rest) := by
  cases q with
  | zero => simp [pushD100s]
  | succ q' =>
      change guardedFrameBitLen specL (.L1, 0) +
        guardedStackBitLen specL (repD0_01 q' ++ pushD0One (pushD0One ((.L1, a) :: rest))) = _
      have ⟨r, hr⟩ := headD0_pushD0One_pushD0One_D1 a rest
      rw [blD_D1, bitLen_append, blD_repD0_01]
      have hbl2 : guardedStackBitLen specL (pushD0One (pushD0One ((.L1, a) :: rest))) =
          2 + guardedStackBitLen specL ((.L1, a) :: rest) := by
        cases a with
        | zero =>
            simp only [pushD0One]
            cases rest with
            | nil => simp [pushD01, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0, blD_D01, blD_D1]
            | cons g r2 =>
                rcases g with ⟨tg, dg⟩
                cases tg <;> (simp [pushD01, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0, blD_D01, blD_D1]; omega)
        | succ a' => simp [pushD0One, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0, blD_D01, blD_D1]; omega
      rw [hbl2]; omega

private theorem huD_pushD00_D1 (a : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L1, a) :: rest) (pushD0One (pushD0One ((.L1, a) :: rest))) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 3 := by
  cases a with
  | zero =>
      have h1 : pushD0One (pushD0One ((.L1, 0) :: rest)) = (.L0, 0) :: pushD01 1 rest := by
        simp only [pushD0One]
        cases rest with
        | nil => rfl
        | cons g r2 => rcases g with ⟨tg, dg⟩; cases tg <;> rfl
      rw [h1]
      have h := hu_prepend_out specL [(.L0, 0)] (hu_prepend specL [(.L1, 0)] (huD_pushD01 1 rest))
      refine ⟨1, 3, false, ?_, by omega, by omega⟩
      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0, blD_D1] using h
  | succ a' =>
      refine ⟨1, 3, decide (2 ≤ a' + 1),
        Or.inr ⟨[], [(.L0, 0), (.L01, 0)], .L1, a' + 1, a', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem huD_pushD10s_pushD100s_D1 (e q a : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L1, a) :: rest)
      (pushD10s (e + 1) (pushD100s q ((.L1, a) :: rest))) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 3 * q + 2 * (e + 1) + 1 ∧
      (p = true → guardedStackBitLen specL ((.L1, a) :: rest) <
        guardedStackBitLen specL (pushD10s (e + 1) (pushD100s q ((.L1, a) :: rest)))) := by
  cases q with
  | zero =>
      simpa [pushD100s] using huD_pushD10s e ((.L1, a) :: rest)
  | succ q' =>
      have ⟨r, hr⟩ := headD0_pushD0One_pushD0One_D1 a rest
      have hclosed : pushD10s (e + 1) (pushD100s (q' + 1) ((.L1, a) :: rest)) =
          ((.L1, 0) :: (.L01, e) :: repD0_01 q') ++ pushD0One (pushD0One ((.L1, a) :: rest)) := by
        change pushD1 1 (pushD01 e (pushD0One ((.L1, 0) :: (repD0_01 q' ++ pushD0One (pushD0One ((.L1, a) :: rest)))))) = _
        rw [pushD0One]
        cases q' with
        | zero => rw [repD0_01, List.nil_append, hr]; cases e <;> simp [pushD01, pushD1]
        | succ _ => change pushD1 1 (pushD01 e (pushD01 1 ((.L0, 0) :: _))) = _; cases e <;> (simp [pushD01, pushD1]; rfl)
      rw [hclosed]
      have ⟨rd, wr, p, hhu, hrd, hwr⟩ := huD_pushD00_D1 a rest
      have hfull := hu_prepend_out specL ((.L1, 0) :: (.L01, e) :: repD0_01 q') hhu
      have hbl_pfx : guardedStackBitLen specL ((.L1, 0) :: (.L01, e) :: repD0_01 q') =
          1 + 2 * (e + 1) + 3 * q' := by
        change guardedFrameBitLen specL (.L1, 0) +
          (guardedFrameBitLen specL (.L01, e) + guardedStackBitLen specL (repD0_01 q')) = _
        rw [blD_D1, blD_D01, blD_repD0_01]; omega
      rw [hbl_pfx] at hfull
      refine ⟨rd, 1 + 2 * (e + 1) + 3 * q' + wr, p, hfull, hrd, by omega, fun _ => ?_⟩
      have hbl_mid := blD_pushD100s_D1 (q' + 1) a rest
      rw [← hclosed, pushD100s, blD_pushD10s_cons]
      rw [pushD100s] at hbl_mid; omega

private theorem huD_pushD0One_pushD100s_D1 (q a : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L1, a) :: rest)
      (pushD0One (pushD100s q ((.L1, a) :: rest))) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 3 * q + 2 ∧
      (p = true → guardedStackBitLen specL ((.L1, a) :: rest) <
        guardedStackBitLen specL (pushD0One (pushD100s q ((.L1, a) :: rest)))) := by
  cases q with
  | zero =>
      simpa [pushD100s] using huD_pushD0One ((.L1, a) :: rest)
  | succ q' =>
      have ⟨r, hr⟩ := headD0_pushD0One_pushD0One_D1 a rest
      have hclosed : pushD0One (pushD100s (q' + 1) ((.L1, a) :: rest)) =
          ((.L01, 0) :: repD0_01 q') ++ pushD0One (pushD0One ((.L1, a) :: rest)) := by
        change pushD0One ((.L1, 0) :: (repD0_01 q' ++ pushD0One (pushD0One ((.L1, a) :: rest)))) = _
        rw [pushD0One]
        cases q' with
        | zero => rw [repD0_01, List.nil_append, hr]; rfl
        | succ _ => rfl
      rw [hclosed]
      have ⟨rd, wr, p, hhu, hrd, hwr⟩ := huD_pushD00_D1 a rest
      have hfull := hu_prepend_out specL ((.L01, 0) :: repD0_01 q') hhu
      have hbl_pfx : guardedStackBitLen specL ((.L01, 0) :: repD0_01 q') = 2 + 3 * q' := by
        change guardedFrameBitLen specL (.L01, 0) + guardedStackBitLen specL (repD0_01 q') = _
        rw [blD_D01, blD_repD0_01]
      rw [hbl_pfx] at hfull
      refine ⟨rd, 2 + 3 * q' + wr, p, hfull, hrd, by omega, fun _ => ?_⟩
      have hbl_mid := blD_pushD100s_D1 (q' + 1) a rest
      rw [← hclosed, pushD100s, blD_pushD0One_cons]
      rw [pushD100s] at hbl_mid; omega

-- `decD01` & `decN10`
private theorem validD_decD01 (d : ℕ) {rest : List (TokL × ℕ)} (hv : validD ((.L01, d) :: rest) = true) :
    validD (decD01 d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ d' =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem encD_cons_D01_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: rest) =
      (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decD01 d rest) := by
  cases d with
  | zero => rw [encD_cons_D01]; rfl
  | succ d' => rw [encD_cons_D01, decD01, encD_cons_D01, lb_pow_01_succ]

private theorem validN_decN10 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validN ((.R10, d) :: rest) = true) :
    validN (decN10 d rest) = true := by
  cases d with
  | zero => exact validN_tail hv
  | succ d' =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private theorem encN_cons_N10_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R10, d) :: rest) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decN10 d rest) := by
  cases d with
  | zero => rw [encN_cons_N10]; rfl
  | succ d' => rw [encN_cons_N10, decN10, encN_cons_N10, lb_pow_10_succ]

-- `pushN10`, `pushN1`, `pushN110`
private theorem validN_pushN10 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validN xs = true) :
    validN (pushN10 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 =>
              change validN ((.R10, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R1 => exact hv

private theorem encN_pushN10 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushN10 n xs) = (([1, 0] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushN10]; rw [encN_cons_N10, encN_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 =>
              simp only [pushN10]; rw [encN_cons_N10, encN_cons_N10,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | R1 => simp only [pushN10]; rw [encN_cons_N10]

private theorem blN_pushN10 (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushN10 n xs) = 2 * n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp [pushN10]
  | succ n' =>
      cases xs with
      | nil => simp [pushN10, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N10]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 => simp [pushN10, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N10]; omega
          | R1 => simp [pushN10, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N10]

private theorem huN_pushN10 (n : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushN10 n xs) 0 (2 * n) false := by
  cases n with
  | zero => exact hu_id specR xs
  | succ n' =>
      cases xs with
      | nil =>
          refine Or.inl ⟨[], [(.R10, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 =>
              refine Or.inr ⟨[], [], .R10, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | R1 =>
              refine Or.inl ⟨[], [(.R10, n')], (.R1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private theorem validN_pushN1 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validN xs = true) :
    validN (pushN1 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => cases n' <;> rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              change validN ((.R1, d + n' + 1) :: rest) = true
              cases rest with
              | nil => nomatch hv
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R10 => exact hv

private theorem encN_pushN1 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushN1 n xs) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil =>
          cases n' with
          | zero =>
              simp only [pushN1]; rw [encN_cons_N10, encN_nil]
              change (1 : Fin 2) >> (0 : Fin 2) >> default = (1 : Fin 2) >> default
              rw [zero_cons_default]
          | succ n'' =>
              simp only [pushN1]; rw [encN_cons_N1, encN_cons_N10, encN_nil]
              change (([1] : List (Fin 2)) ^ (n'' + 1)) +> ((1 : Fin 2) >> (0 : Fin 2) >> default) = _
              rw [zero_cons_default,
                show (1 : Fin 2) >> (default : ListBlank (Fin 2)) = (([1] : List (Fin 2)) ^ 1) +> default from rfl,
                ← append_assoc_lb, ← list_pow_add]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              simp only [pushN1]; rw [encN_cons_N1, encN_cons_N1,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | R10 => simp only [pushN1]; rw [encN_cons_N1]

private theorem blN_pushN1 (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushN1 n xs) = n + (if xs = [] ∧ 1 ≤ n then 1 else 0) + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp [pushN1]
  | succ n' =>
      cases xs with
      | nil =>
          cases n' with
          | zero => simp [pushN1, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N10]
          | succ n'' => simp [pushN1, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N1, blN_N10]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 => simp [pushN1, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N1]; omega
          | R10 => simp [pushN1, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N1]

private theorem huN_pushN1 (n : ℕ) (xs : List (TokR × ℕ)) :
    ∃ wr, HalfUpdate specR xs (pushN1 n xs) 0 wr false ∧ wr ≤ n + 1 := by
  cases n with
  | zero => exact ⟨0, hu_id specR xs, by omega⟩
  | succ n' =>
      cases xs with
      | nil =>
          cases n' with
          | zero =>
              refine ⟨2, Or.inl ⟨[], [(.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by omega⟩
          | succ n'' =>
              refine ⟨n'' + 3, Or.inl ⟨[], [(.R1, n''), (.R10, 0)], [], rfl, rfl, rfl, ?_, rfl⟩, by omega⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              refine ⟨n' + 1, Or.inr ⟨[], [], .R1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | R10 =>
              refine ⟨n' + 1, Or.inl ⟨[], [(.R1, n')], (.R10, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩, by omega⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private theorem validN_pushN110 {xs : List (TokR × ℕ)} (hv : validN xs = true) :
    validN (pushN110 xs) = true := by
  have hv1 := validN_pushN10 1 hv
  change validN ((.R1, 0) :: pushN10 1 xs) = true
  cases xs with
  | nil => exact hv1
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> exact hv1

private theorem encN_pushN110 (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushN110 xs) = (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs := by
  rw [pushN110, encN_cons_N1, encN_pushN10]; rfl

private theorem blN_pushN110 (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushN110 xs) = 3 + guardedStackBitLen specR xs := by
  rw [pushN110]; change guardedFrameBitLen specR (.R1, 0) + guardedStackBitLen specR (pushN10 1 xs) = _
  rw [blN_N1, blN_pushN10]; omega

private theorem huN_pushN110 (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushN110 xs) 0 3 false := by
  have h := hu_prepend_out specR [(.R1, 0)] (huN_pushN10 1 xs)
  simpa [pushN110, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N1] using h

private theorem huN_pushN10_pushN110 (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushN10 k (pushN110 xs)) 0 (2 * k + 3) false := by
  cases k with
  | zero => simpa [pushN10] using huN_pushN110 xs
  | succ k' =>
      have h := hu_prepend_out specR [(.R10, k')] (huN_pushN110 xs)
      have hEq : pushN10 (k' + 1) (pushN110 xs) = (.R10, k') :: pushN110 xs := rfl
      rw [hEq]
      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N10] using h

private theorem huN_pushN10_N110_N10_N110 (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushN10 k (pushN110 (pushN10 1 (pushN110 xs)))) 0 (2 * k + 8) false := by
  have h1 := huN_pushN10_pushN110 1 xs
  have h2 : pushN110 (pushN10 1 (pushN110 xs)) = [(.R1, 0), (.R10, 1), (.R1, 0)] ++ pushN10 1 xs := rfl
  cases k with
  | zero =>
      have h := hu_prepend_out specR [(.R1, 0), (.R10, 1), (.R1, 0)] (huN_pushN10 1 xs)
      rw [pushN10, h2]
      have hbl : guardedStackBitLen specR [(.R1, 0), (.R10, 1), (.R1, 0)] + 2 * 1 = 8 := rfl
      simpa [hbl] using h
  | succ k' =>
      have h3 : pushN10 (k' + 1) (pushN110 (pushN10 1 (pushN110 xs))) =
          [(.R10, k'), (.R1, 0), (.R10, 1), (.R1, 0)] ++ pushN10 1 xs := rfl
      rw [h3]
      have h := hu_prepend_out specR [(.R10, k'), (.R1, 0), (.R10, 1), (.R1, 0)] (huN_pushN10 1 xs)
      have hbl : guardedStackBitLen specR [(.R10, k'), (.R1, 0), (.R10, 1), (.R1, 0)] + 2 * 1 = 2 * (k' + 1) + 8 := by
        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      simpa [hbl] using h

-- ============================================================================
-- Section 7: Raw-TM Micro-Steps & Live Inductive Sweeps (`target_tm`)
-- ============================================================================

private theorem mstep_0 (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c := rfl

private theorem mstep_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {a b : ℕ}
    (h1 : multiStep target_tm c₁ a = some c₂)
    (h2 : multiStep target_tm c₂ b = some c₃) :
    multiStep target_tm c₁ (a + b) = some c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm a b, Function.iterate_add_apply]
  rcases h : (Option.bind · (step target_tm))^[a] (some c₁) with _ | c'
  · rw [h] at h1; nomatch h1
  · rw [h] at h1; cases h1; exact h2

private theorem mstep_cons {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h1 : step target_tm c₁ = some c₂)
    (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (n + 1) = some c₃ := by
  rw [show n + 1 = 1 + n by omega]
  exact mstep_add (c₂ := c₂) h1 h2

private theorem gsDir_add {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {a b : ℕ} {dir : Dir}
    (hb : 1 ≤ b)
    (h1 : (c₁ [target_tm]⊢^{a} c₂))
    (h2 : GSFinalStepDir target_tm c₂ b dir) :
    GSFinalStepDir target_tm c₁ (a + b) dir := by
  rcases h2 with ⟨c_pre, hpre, hdir⟩
  refine ⟨c_pre, ?_, hdir⟩
  rw [show a + b - 1 = a + (b - 1) by omega]
  exact mstep_add h1 hpre

private theorem headRight_cons (q : Fin 6) (a : Fin 2) (L R : ListBlank (Fin 2)) :
    (L {{q}}> (a >> R)) = ⟨some q, ⟨a, L, R⟩⟩ := by
  rw [ListBlank.head_cons, ListBlank.tail_cons]

private theorem headLeft_cons (q : Fin 6) (a : Fin 2) (L R : ListBlank (Fin 2)) :
    ((a >> L) <{{q}} R) = ⟨some q, ⟨a, L, R⟩⟩ := by
  rw [ListBlank.head_cons, ListBlank.tail_cons]

private theorem step_headR {q : Fin 6} {a : Fin 2} {L R : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, L, R⟩⟩ = some c') :
    step target_tm (L {{q}}> (a >> R)) = some c' := by
  rw [headRight_cons]; exact h

private theorem step_headL {q : Fin 6} {a : Fin 2} {L R : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, L, R⟩⟩ = some c') :
    step target_tm ((a >> L) <{{q}} R) = some c' := by
  rw [headLeft_cons]; exact h

private theorem raw_A0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{1}}> R) := rfl
private theorem raw_A1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ = some (L <{{5}} ((1 : Fin 2) >> R)) := rfl
private theorem raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ = some (L <{{2}} ((1 : Fin 2) >> R)) := rfl
private theorem raw_B1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{3}}> R) := rfl
private theorem raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ = none := rfl
private theorem raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ = some (L <{{3}} ((1 : Fin 2) >> R)) := rfl
private theorem raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{1}}> R) := rfl
private theorem raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{4}}> R) := rfl
private theorem raw_E0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, L, R⟩⟩ = some (L <{{0}} ((1 : Fin 2) >> R)) := rfl
private theorem raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ = some (L <{{1}} ((0 : Fin 2) >> R)) := rfl
private theorem raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ = some (L <{{0}} ((0 : Fin 2) >> R)) := rfl
private theorem raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ = some (L <{{4}} ((0 : Fin 2) >> R)) := rfl

-- Live inductive sweep 1: `mBR` across `[1, 0]^k` (`2 * k` raw steps)
private theorem sweep_main_10 (k : ℕ) (D N : ListBlank (Fin 2)) :
    (D {{1}}> ((([1, 0] : List (Fin 2)) ^ k) +> N)) [target_tm]⊢^{2 * k}
      ((((([1, 0] : List (Fin 2)) ^ k) +> D) {{1}}> N)) := by
  induction k generalizing D with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (D {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_B1 D _)
      have h2 : step target_tm (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((([1, 0] : List (Fin 2)) ^ k) +> N)) :=
        step_headR (raw_D0 _ _)
      have htail := ih ((1 : Fin 2) >> (0 : Fin 2) >> D)
      have hcomp := mstep_cons h1 (mstep_cons h2 htail)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> D)) =
          ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> D) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 2: `mBR` across `[1, 1, 1]^k` (`5 * k` raw steps)
private theorem sweep_main_111 (k : ℕ) (D N : ListBlank (Fin 2)) :
    (D {{1}}> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N)) [target_tm]⊢^{5 * k}
      ((((([1, 0, 0] : List (Fin 2)) ^ k) +> D) {{1}}> N)) := by
  induction k generalizing D with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (D {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) =
          some (((0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_B1 D _)
      have h2 : step target_tm (((0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_D1 _ _)
      have h3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_E1 _ _)
      have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) =
          some (((0 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) :=
        step_headL (raw_B1 _ _)
      have h5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((([1, 1, 1] : List (Fin 2)) ^ k) +> N)) :=
        step_headR (raw_D0 _ _)
      have htail := ih ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)
      have hcomp := mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 htail))))
      rw [show 5 * k + 1 + 1 + 1 + 1 + 1 = 5 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 0, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) =
          ((([1, 0, 0] : List (Fin 2)) ^ (k + 1)) +> D) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 3: `mBR` across `11 ++ [1, 0]^k` (`8 * k` raw steps)
private theorem sweep_main_11_10s (k : ℕ) (D N : ListBlank (Fin 2)) :
    (D {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) [target_tm]⊢^{8 * k}
      ((((([1, 0] : List (Fin 2)) ^ k) +> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  induction k generalizing D with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (D {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_B1 D _)
      have h2 : step target_tm (((0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_D1 _ _)
      have h3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_E1 _ _)
      have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((0 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headL (raw_B1 _ _)
      have h5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_D0 _ _)
      have h6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headR (raw_B0 _ _)
      have h7 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headL (raw_C1 _ _)
      have h8 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) =
          some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
        step_headL (raw_D0 _ _)
      have htail := ih ((1 : Fin 2) >> (0 : Fin 2) >> D)
      have hcomp := mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4
        (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 htail)))))))
      rw [show 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> D)) =
          ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> D) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 4: `mFL` across `[0, 1]^k` (`2 * k` raw steps)
private theorem sweep_alt_01 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((((([0, 1] : List (Fin 2)) ^ k) +> D) <{{5}} N)) [target_tm]⊢^{2 * k}
      (D <{{5}} ((([1, 0] : List (Fin 2)) ^ k) +> N)) := by
  induction k generalizing N with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> D)) <{{5}} N) =
          some (((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> D)) <{{0}} ((0 : Fin 2) >> N)) :=
        step_headL (raw_F0 _ N)
      have h2 : step target_tm (((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> D)) <{{0}} ((0 : Fin 2) >> N)) =
          some (((([0, 1] : List (Fin 2)) ^ k) +> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) :=
        step_headL (raw_A1 _ _)
      have htail := ih ((1 : Fin 2) >> (0 : Fin 2) >> N)
      have hcomp := mstep_cons h1 (mstep_cons h2 htail)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
          ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> N) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

private theorem sweep_alt_01_dir (k : ℕ) (D N : ListBlank (Fin 2)) :
    GSFinalStepDir target_tm ((((([0, 1] : List (Fin 2)) ^ (k + 1)) +> D) <{{5}} N)) (2 * (k + 1)) Dir.left := by
  have h1 : (([0, 1] : List (Fin 2)) ^ (k + 1)) +> D =
      (([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> D) := by
    rw [list_pow_add, append_assoc_lb]; rfl
  have hsw := sweep_alt_01 k ((0 : Fin 2) >> (1 : Fin 2) >> D) N
  have hstep1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((([1, 0] : List (Fin 2)) ^ k) +> N)) =
      some (((1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N))) :=
    step_headL (raw_F0 _ _)
  have hlast : GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((([1, 0] : List (Fin 2)) ^ k) +> N)) 2 Dir.left := by
    refine ⟨((1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> N)),
      mstep_cons hstep1 (mstep_0 _), ?_⟩
    rw [headLeft_cons]; rfl
  rw [h1, show 2 * (k + 1) = 2 * k + 2 by omega]
  exact gsDir_add (by omega) hsw hlast


-- Constant-step micro-blocks (auto-traced from `target_tm`)

private theorem tm_main_nil_1  :
    ((((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{3} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h3 : step target_tm ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_D0 _ _
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))

private theorem tm_main_nil_1_01_0 (D : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{7} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) 7 Dir.left := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> (default : ListBlank (Fin 2))) := step_headR (raw_D1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_E0 _ _
  have h7 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A1 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) 6 = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_0 _))))))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_main_nil_1_01_k (D : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{12} (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) 12 Dir.left := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> (default : ListBlank (Fin 2))) := step_headR (raw_D1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_E0 _ _
  have h7 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A1 _ _)
  have h8 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_F0 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A1 _ _)
  have h10 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_F1 _ _)
  have h11 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_E0 _ _)
  have h12 : step target_tm (((1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A1 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) 11 = some (((1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_0 _)))))))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_0 _)))))))))))), ⟨(((1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_main_nil_1_0 (D : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{7} (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) 7 Dir.left := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> (default : ListBlank (Fin 2))) := step_headR (raw_D1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_E0 _ _
  have h7 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A1 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) 6 = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_0 _))))))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_main_nil_1_0_ge4 (D : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{27} (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> (default : ListBlank (Fin 2))) := step_headR (raw_D1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_E0 _ _
  have h7 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A1 _ _)
  have h8 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_F0 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A1 _ _)
  have h10 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_F0 _ _)
  have h11 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_A0 _ _)
  have h12 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B0 _ _)
  have h13 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h14 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D0 _ _)
  have h15 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h16 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_D1 _ _)
  have h17 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_E1 _ _)
  have h18 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_B1 _ _)
  have h19 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_D0 _ _)
  have h20 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B0 _ _)
  have h21 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h22 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D0 _ _)
  have h23 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_B1 _ _)
  have h24 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_D1 _ _)
  have h25 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_E1 _ _)
  have h26 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_B1 _ _)
  have h27 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_D0 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_cons h13 (mstep_cons h14 (mstep_cons h15 (mstep_cons h16 (mstep_cons h17 (mstep_cons h18 (mstep_cons h19 (mstep_cons h20 (mstep_cons h21 (mstep_cons h22 (mstep_cons h23 (mstep_cons h24 (mstep_cons h25 (mstep_cons h26 (mstep_cons h27 (mstep_0 _)))))))))))))))))))))))))))

private theorem tm_main_nil_11_empty  :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{8} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2)))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_E1 _ _)
  have h5_raw : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_B1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := by rw [zero_cons_default] at h5_raw; exact h5_raw
  have h6 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_D0 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> (default : ListBlank (Fin 2))) := step_headR (raw_B1 _ _)
  have h8 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) := raw_D0 _ _
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_0 _))))))))

private theorem tm_main_nil_11_rest (D : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{6} (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_E1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_B1 _ _)
  have h6 : step target_tm (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_D0 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))

private theorem tm_main_nil_1_2 (D : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{8} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2)))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_E1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_B1 _ _)
  have h6 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_D0 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> (default : ListBlank (Fin 2))) := step_headR (raw_B1 _ _)
  have h8 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> (default : ListBlank (Fin 2))) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) := raw_D0 _ _
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_0 _))))))))

private theorem tm_main_R1_rem1 (D N : ListBlank (Fin 2)) :
    ((D {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) [target_tm]⊢^{4} (((0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (D {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) 4 Dir.left := by
  have h1 : step target_tm (D {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  have hm_pre : multiStep target_tm (D {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) 3 = some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_alt_nil (N : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{5}} N) [target_tm]⊢^{5} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{5}} N) 5 Dir.right := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} N) =
      some ((default : ListBlank (Fin 2)) <{{0}} ((0 : Fin 2) >> N)) := raw_F0 _ _
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((0 : Fin 2) >> N)) := raw_A0 _ _
  have h3 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> N)) := step_headR (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> N)) =
      some ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := raw_D0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) <{{5}} N) 4 = some ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))), ⟨((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rfl

private theorem tm_alt_D0_0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{8} (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 8 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) := step_headL (raw_A0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) := step_headR (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have h8 : step target_tm (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) := step_headR (raw_D0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 7 = some (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_0 _)))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_0 _)))))))), ⟨(((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private theorem tm_alt_D0_1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{5} (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 5 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) := step_headL (raw_A0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) := step_headR (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 4 = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))), ⟨(((0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_alt_D0_2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{5} (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 5 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) := step_headL (raw_A0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) := step_headR (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 4 = some (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))), ⟨(((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_alt_D1_0_nil (N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} N) 3 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} N) =
      some ((default : ListBlank (Fin 2)) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((0 : Fin 2) >> N)) =
      some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := raw_E0 _ _
  have h3 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := raw_A0 _ _
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} N) 2 = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_0 _))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))), ⟨((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rfl

private theorem tm_alt_D1_0_D0_0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 3 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 2 = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_0 _))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))), ⟨(((0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_alt_D1_0_D0_1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 3 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 2 = some (((0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_0 _))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))), ⟨(((0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_alt_D1_0_D01 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))

private theorem tm_alt_D1_1_01_nil (N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} N) [target_tm]⊢^{9} (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} N) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := raw_D0 _ _
  have h6 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have h7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_D1 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_0 _)))))))))

private theorem tm_alt_D1_1_01_D1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{13} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 13 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have h8 : step target_tm (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_D0 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have h10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) := step_headR (raw_D0 _ _)
  have h11 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) := step_headR (raw_B0 _ _)
  have h12 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h13 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 12 = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_0 _))))))))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_cons h13 (mstep_0 _))))))))))))), ⟨(((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_alt_D1_1_01_D0_0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{9} (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have h7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_D1 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_0 _)))))))))

private theorem tm_alt_D1_1_01_D0_3 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{16} (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 16 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have h7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_D1 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  have h10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have h11 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  have h12 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have h13 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A0 _ _)
  have h14 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B0 _ _)
  have h15 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h16 : step target_tm (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 15 = some (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_cons h13 (mstep_cons h14 (mstep_cons h15 (mstep_0 _)))))))))))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_cons h13 (mstep_cons h14 (mstep_cons h15 (mstep_cons h16 (mstep_0 _)))))))))))))))), ⟨(((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_alt_D1_1_01_1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{11} (((1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have h7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_D1 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  have h10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have h11 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_0 _)))))))))))

private theorem tm_alt_D1_1_01_ge2 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{14} (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have h7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_D1 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  have h10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have h11 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  have h12 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h13 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have h14 : step target_tm (((1 : Fin 2) >> D) <{{0}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_cons h13 (mstep_cons h14 (mstep_0 _))))))))))))))

private theorem tm_alt_D1_ge2 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{7} (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 7 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> D) {{3}}> ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) := step_headR (raw_D0 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((0 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) := step_headR (raw_B0 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have h7 : step target_tm (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) =
      some (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 6 = some (((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_0 _))))))), ⟨(((0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private theorem tm_halt_1100 (D N : ListBlank (Fin 2)) :
    ∃ c_h, ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} c_h) ∧ step target_tm c_h = none := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (0 : Fin 2) >> N)) =
      some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hm : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 3 = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))
  refine ⟨(((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> N)), hm, ?_⟩
  rw [headLeft_cons]; exact raw_C0 _ _

-- ============================================================================
-- Section 8: `one_sided_word_stack_step_sound` & `one_sided_word_stack_halt_sound`
-- ============================================================================

private theorem jblu_DN (m₁ m₂ : StackMode)
    (D₁ D₂ : List (TokL × ℕ)) (N₁ N₂ : List (TokR × ℕ)) (n : ℕ)
    (hn : 1 ≤ n)
    (rdD wrD rdN wrN : ℕ) (pD pN : Bool)
    (huD : HalfUpdate specL D₁ D₂ rdD wrD pD)
    (huN : HalfUpdate specR N₁ N₂ rdN wrN pN)
    (hrd : rdD + rdN ≤ n + 16)
    (hwr : wrD + wrN ≤ n + 16)
    (hboth : ¬ ((pD = true ∧ ¬ guardedStackBitLen specL D₁ < guardedStackBitLen specL D₂) ∧
                (pN = true ∧ ¬ guardedStackBitLen specR N₁ < guardedStackBitLen specR N₂)))
    (hsame : m₁ = m₂ →
      if m₁ = .mBR then (D₂ = [] ∨ guardedStackBitLen specL D₁ ≤ guardedStackBitLen specL D₂) ∧ pN = false
      else (N₂ = [] ∨ guardedStackBitLen specR N₁ ≤ guardedStackBitLen specR N₂) ∧ pD = false)
    (hpD : pD = true → guardedStackBitLen specL D₁ < guardedStackBitLen specL D₂ ∨
      (m₁ = .mFL ∧ m₂ = .mBR ∧
        guardedStackBitLen specL D₁ + guardedStackBitLen specR N₁ ≤
          guardedStackBitLen specL D₂ + guardedStackBitLen specR N₂))
    (hpN : pN = true → guardedStackBitLen specR N₁ < guardedStackBitLen specR N₂ ∨
      (m₁ = .mBR ∧ m₂ = .mFL ∧
        guardedStackBitLen specL D₁ + guardedStackBitLen specR N₁ ≤
          guardedStackBitLen specL D₂ + guardedStackBitLen specR N₂)) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) D₁) (gsEffCushionLen specR (modePfxR m₁) N₁)
      (gsEffCushionLen specL (modePfxL m₂) D₂) (gsEffCushionLen specR (modePfxR m₂) N₂)
      D₁ D₂ N₁ N₂ n := by
  have hc1 : gsEffCushionLen specL (modePfxL m₁) D₁ = 0 := rfl
  have hc2 : gsEffCushionLen specR (modePfxR m₁) N₁ = 0 := rfl
  have hc3 : gsEffCushionLen specL (modePfxL m₂) D₂ = 0 := rfl
  have hc4 : gsEffCushionLen specR (modePfxR m₂) N₂ = 0 := rfl
  rw [hc1, hc2, hc3, hc4]
  refine ⟨hn, rdD, wrD, rdN, wrN, pD, pN, huD, huN, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.zero_add]; exact hboth
  · intro hm
    have hmeq : m₁ = m₂ := by
      cases m₁ with
      | mBR => cases m₂ with | mBR => rfl | mFL => nomatch hm
      | mFL => cases m₂ with | mBR => nomatch hm | mFL => rfl
    have hs := hsame hmeq
    cases m₁ with
    | mBR =>
        simp only [modeIsRight, ↓reduceIte, Nat.zero_add] at hs ⊢
        exact hs
    | mFL =>
        simp only [modeIsRight, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hs ⊢
        exact hs
  · intro hp
    rcases hpD hp with hlt | ⟨rfl, rfl, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨rfl, rfl, by omega⟩
  · intro hp
    rcases hpN hp with hlt | ⟨rfl, rfl, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨rfl, rfl, by omega⟩

private theorem finish_step_DN (m₁ m₂ : StackMode)
    (D₁ D₂ : List (TokL × ℕ)) (N₁ N₂ : List (TokR × ℕ)) (n : ℕ)
    (hv2 : evalOneSidedValid guardSpec ⟨m₂, D₂, N₂⟩ = true)
    (hjblu : UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) D₁) (gsEffCushionLen specR (modePfxR m₁) N₁)
      (gsEffCushionLen specL (modePfxL m₂) D₂) (gsEffCushionLen specR (modePfxR m₂) N₂)
      D₁ D₂ N₁ N₂ n)
    (hdir1 : m₁ = .mBR → m₂ = .mFL → GSFinalStepDir target_tm (evalStackCfg ⟨m₁, D₁, N₁⟩) n Dir.left)
    (hdir2 : m₁ = .mFL → m₂ = .mBR → GSFinalStepDir target_tm (evalStackCfg ⟨m₁, D₁, N₁⟩) n Dir.right)
    (hreach : (evalStackCfg ⟨m₁, D₁, N₁⟩) [target_tm]⊢^{n} evalStackCfg ⟨m₂, D₂, N₂⟩) :
    evalOneSidedValid guardSpec ⟨m₂, D₂, N₂⟩ = true ∧
      ∃ k,
        UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
          (gsEffCushionLen specL (modePfxL m₁) D₁) (gsEffCushionLen specR (modePfxR m₁) N₁)
          (gsEffCushionLen specL (modePfxL m₂) D₂) (gsEffCushionLen specR (modePfxR m₂) N₂)
          D₁ D₂ N₁ N₂ k ∧
        (modeIsRight m₁ = true → modeIsRight m₂ = false →
          GSFinalStepDir target_tm (evalStackCfg ⟨m₁, D₁, N₁⟩) k Dir.left) ∧
        (modeIsRight m₁ = false → modeIsRight m₂ = true →
          GSFinalStepDir target_tm (evalStackCfg ⟨m₁, D₁, N₁⟩) k Dir.right) ∧
        ((evalStackCfg ⟨m₁, D₁, N₁⟩) [target_tm]⊢^{k} evalStackCfg ⟨m₂, D₂, N₂⟩) := by
  refine ⟨hv2, n, hjblu, ?_, ?_, hreach⟩
  · intro h1 h2
    cases m₁ with
    | mFL => nomatch h1
    | mBR => cases m₂ with | mBR => nomatch h2 | mFL => exact hdir1 rfl rfl
  · intro h1 h2
    cases m₁ with
    | mBR => nomatch h1
    | mFL => cases m₂ with | mFL => nomatch h2 | mBR => exact hdir2 rfl rfl

private theorem validD_cons_D0_head {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.L0, d) :: rest) = true) :
    ∃ k rest2, rest = (.L01, k) :: rest2 := by
  cases rest with
  | nil => nomatch hv
  | cons f rest2 =>
      rcases f with ⟨t, k⟩
      cases t with
      | L0 => nomatch hv
      | L1 => nomatch hv
      | L01 => exact ⟨k, rest2, rfl⟩

private theorem validN_cons_N1_head {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validN ((.R1, d) :: rest) = true) :
    ∃ e rest2, rest = (.R10, e) :: rest2 := by
  cases rest with
  | nil => nomatch hv
  | cons f rest2 =>
      rcases f with ⟨t, e⟩
      cases t with
      | R1 => nomatch hv
      | R10 => exact ⟨e, rest2, rfl⟩

private theorem validD_D1_0_pushD01 (k : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD ((.L1, 0) :: pushD01 (k + 1) xs) = true := by
  have hv1 := validD_pushD01 (k + 1) hv
  cases xs with
  | nil => exact hv1
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> exact hv1

private theorem validD_D01_0_pushD1 (k : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD ((.L01, 0) :: pushD1 (k + 1) xs) = true := by
  have hv1 := validD_pushD1 (k + 1) hv
  cases xs with
  | nil => exact hv1
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> exact hv1

private theorem validD_D0_dec {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.L0, d + 1) :: rest) = true) :
    validD ((.L0, d) :: rest) = true := by
  obtain ⟨k, rest2, rfl⟩ := validD_cons_D0_head hv; exact hv

private theorem validD_D1_dec {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.L1, d + 1) :: rest) = true) :
    validD ((.L1, d) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> exact hv

private theorem validD_D01_0_D0_cons {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.L0, d) :: rest) = true) :
    validD ((.L01, 0) :: (.L0, d) :: rest) = true := hv

private theorem validD_D1_0_D0_cons {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.L0, d) :: rest) = true) :
    validD ((.L1, 0) :: (.L0, d) :: rest) = true := hv

private theorem validN_N1_1_N10_0_pushN110 {xs : List (TokR × ℕ)} (hv : validN xs = true) :
    validN ((.R1, 1) :: (.R10, 0) :: pushN110 xs) = true :=
  validN_pushN110 hv

private theorem blN_pushN1_ge (n : ℕ) (xs : List (TokR × ℕ)) :
    n + guardedStackBitLen specR xs ≤ guardedStackBitLen specR (pushN1 n xs) := by
  rw [blN_pushN1]; omega

private def notHeadD1 : List (TokL × ℕ) → Prop
  | (.L1, _) :: _ => False
  | _ => True

private theorem huD_pushD1_2_pushD0One_noD1 {xs : List (TokL × ℕ)}
    (hno : notHeadD1 xs) :
    ∃ rd wr, HalfUpdate specL xs (pushD1 2 (pushD0One xs)) rd wr false ∧ rd = 0 ∧ wr ≤ 3 := by
  cases xs with
  | nil =>
      refine ⟨0, 2, Or.inl ⟨[], [(.L1, 1)], [], rfl, rfl, rfl, rfl, rfl⟩, rfl, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact False.elim hno
      | L0 =>
          refine ⟨0, 3, Or.inr ⟨[], [(.L1, 1)], .L0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩, rfl, by omega⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          · exact (decide_eq_false (by omega)).symm
      | L01 =>
          refine ⟨0, 3, Or.inl ⟨[], [(.L1, 1), (.L0, 0)], (.L01, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, rfl, by omega⟩

private theorem huD_D0_peel (a s : ℕ) (rest : List (TokL × ℕ)) (hs : 1 ≤ s) :
    HalfUpdate specL ((.L0, a + s) :: rest) ((.L1, 0) :: (.L0, a) :: rest) s 1 (decide (2 ≤ a + s)) := by
  refine Or.inr ⟨[], [(.L1, 0)], .L0, a + s, a, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem huD_D1_peel (a : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpdate specL ((.L1, a + 2) :: rest) ((.L1, a) :: rest) 2 0 (decide (2 ≤ a + 2)) := by
  refine Or.inr ⟨[], [], .L1, a + 2, a, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem huD_D1_a_ge3 (a : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpdate specL ((.L1, a + 3) :: rest)
      ((.L1, 0) :: (.L01, 1) :: (.L1, a) :: rest) 3 5 (decide (2 ≤ a + 3)) := by
  refine Or.inr ⟨[], [(.L1, 0), (.L01, 1)], .L1, a + 3, a, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem huD_D1_0_D0_ge4 (d2 : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpdate specL ((.L1, 0) :: (.L0, d2 + 4) :: rest)
      ((.L1, 0) :: (.L0, 0) :: (.L01, 1) :: (.L0, d2) :: rest) 5 6 (decide (2 ≤ d2 + 4)) := by
  refine Or.inr ⟨[(.L1, 0)], [(.L1, 0), (.L0, 0), (.L01, 1)], .L0, d2 + 4, d2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem huD_D1_0_D0_peel2 (d2 : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpdate specL ((.L1, 0) :: (.L0, d2 + 2) :: rest)
      ((.L1, 0) :: (.L0, d2) :: rest) 3 1 (decide (2 ≤ d2 + 2)) := by
  refine Or.inr ⟨[(.L1, 0)], [(.L1, 0)], .L0, d2 + 2, d2, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem huD_D1_1_01_0_D0_peel4 (d3 : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpdate specL ((.L1, 1) :: (.L01, 0) :: (.L0, d3 + 4) :: rest)
      ((.L1, 0) :: (.L0, d3) :: rest) 8 1 (decide (2 ≤ d3 + 4)) := by
  refine Or.inr ⟨[(.L1, 1), (.L01, 0)], [(.L1, 0)], .L0, d3 + 4, d3, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
  · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private theorem huD_D0_0_D01_dec (k : ℕ) (rest2 : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L0, 0) :: (.L01, k) :: rest2)
      (pushD10One (decD01 k rest2)) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specL ((.L0, 0) :: (.L01, k) :: rest2) ≤
        guardedStackBitLen specL (pushD10One (decD01 k rest2)) + 1) := by
  cases k with
  | zero =>
      have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huD_pushD10s 0 rest2
      have hfull := hu_prepend specL [(.L0, 0), (.L01, 0)] hhu
      have hbl : guardedStackBitLen specL [(.L0, 0), (.L01, 0)] = 3 := rfl
      rw [hbl] at hfull
      refine ⟨3 + rd, wr, p, ?_, by omega, by omega, fun hp => ?_⟩
      · simpa [pushD10One, pushD10s, pushD01, decD01] using hfull
      · cases rest2 with
        | nil =>
            simp only [pushD10One, pushD0One, pushD1, decD01, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0, blD_D01, blD_D1] at hhu ⊢
            have hne : p = false := by
              rcases hhu with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, hnil, _⟩
              · rfl
              · simp at hnil
            rw [hne] at hp; nomatch hp
        | cons g r3 =>
            rw [decD01, blD_pushD10One_cons]
            change guardedFrameBitLen specL (.L0, 0) +
              (guardedFrameBitLen specL (.L01, 0) + guardedStackBitLen specL (g :: r3)) ≤ _
            rw [blD_D0, blD_D01]; omega
  | succ k' =>
      refine ⟨3, 2, decide (2 ≤ k' + 1),
        Or.inr ⟨[(.L0, 0)], [(.L1, 0), (.L0, 0)], .L01, k' + 1, k', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · change guardedFrameBitLen specL (.L0, 0) +
          (guardedFrameBitLen specL (.L01, k' + 1) + guardedStackBitLen specL rest2) ≤
          guardedFrameBitLen specL (.L1, 0) +
            (guardedFrameBitLen specL (.L0, 0) +
              (guardedFrameBitLen specL (.L01, k') + guardedStackBitLen specL rest2)) + 1
        simp only [blD_D0, blD_D01, blD_D1]; omega

private theorem huD_D0_1_D01_dec (k : ℕ) (rest2 : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L0, 1) :: (.L01, k) :: rest2)
      (pushD1 2 (decD01 k rest2)) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specL ((.L0, 1) :: (.L01, k) :: rest2) ≤
        guardedStackBitLen specL (pushD1 2 (decD01 k rest2)) + 2) := by
  cases k with
  | zero =>
      have hfull := hu_prepend specL [(.L0, 1), (.L01, 0)] (huD_pushD1 2 rest2)
      have hbl : guardedStackBitLen specL [(.L0, 1), (.L01, 0)] = 4 := rfl
      rw [hbl] at hfull
      exact ⟨4, 2, false, by simpa [decD01] using hfull, by omega, by omega, fun h => by nomatch h⟩
  | succ k' =>
      refine ⟨4, 2, decide (2 ≤ k' + 1),
        Or.inr ⟨[(.L0, 1)], [(.L1, 1)], .L01, k' + 1, k', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · change guardedFrameBitLen specL (.L0, 1) +
          (guardedFrameBitLen specL (.L01, k' + 1) + guardedStackBitLen specL rest2) ≤
          guardedFrameBitLen specL (.L1, 1) +
            (guardedFrameBitLen specL (.L01, k') + guardedStackBitLen specL rest2) + 2
        simp only [blD_D0, blD_D01, blD_D1]; omega

private theorem huD_D1_0_D0_0_D01_dec (k : ℕ) (rest3 : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L1, 0) :: (.L0, 0) :: (.L01, k) :: rest3)
      (pushD1 2 (decD01 k rest3)) rd wr p ∧ rd ≤ 4 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specL ((.L1, 0) :: (.L0, 0) :: (.L01, k) :: rest3) ≤
        guardedStackBitLen specL (pushD1 2 (decD01 k rest3)) + 2) := by
  cases k with
  | zero =>
      have hfull := hu_prepend specL [(.L1, 0), (.L0, 0), (.L01, 0)] (huD_pushD1 2 rest3)
      have hbl : guardedStackBitLen specL [(.L1, 0), (.L0, 0), (.L01, 0)] = 4 := rfl
      rw [hbl] at hfull
      exact ⟨4, 2, false, by simpa [decD01] using hfull, by omega, by omega, fun h => by nomatch h⟩
  | succ k' =>
      refine ⟨4, 2, decide (2 ≤ k' + 1),
        Or.inr ⟨[(.L1, 0), (.L0, 0)], [(.L1, 1)], .L01, k' + 1, k', rest3, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · change guardedFrameBitLen specL (.L1, 0) +
          (guardedFrameBitLen specL (.L0, 0) +
            (guardedFrameBitLen specL (.L01, k' + 1) + guardedStackBitLen specL rest3)) ≤
          guardedFrameBitLen specL (.L1, 1) +
            (guardedFrameBitLen specL (.L01, k') + guardedStackBitLen specL rest3) + 2
        simp only [blD_D1, blD_D0, blD_D01]; omega

private theorem huN_N1_rem1 (q e : ℕ) (rest2 : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR ((.R1, 3 * q) :: (.R10, e) :: rest2)
      (pushN1 2 (decN10 e rest2)) rd wr p ∧ rd ≤ 3 * q + 3 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specR ((.R1, 3 * q) :: (.R10, e) :: rest2) =
        guardedStackBitLen specR (pushN1 2 (decN10 e rest2)) + (3 * q + 1)) := by
  cases e with
  | zero =>
      have ⟨wr, hhu, hwr⟩ := huN_pushN1 2 rest2
      have hfull := hu_prepend specR [(.R1, 3 * q), (.R10, 0)] hhu
      have hbl : guardedStackBitLen specR [(.R1, 3 * q), (.R10, 0)] = 3 * q + 3 := by
        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      rw [hbl] at hfull
      exact ⟨3 * q + 3, wr, false, by simpa [decN10] using hfull, by omega, hwr, fun h => by nomatch h⟩
  | succ e' =>
      refine ⟨3 * q + 3, 2, decide (2 ≤ e' + 1),
        Or.inr ⟨[(.R1, 3 * q)], [(.R1, 1)], .R10, e' + 1, e', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · change guardedFrameBitLen specR (.R1, 3 * q) +
          (guardedFrameBitLen specR (.R10, e' + 1) + guardedStackBitLen specR rest2) =
          guardedFrameBitLen specR (.R1, 1) +
            (guardedFrameBitLen specR (.R10, e') + guardedStackBitLen specR rest2) + (3 * q + 1)
        simp only [blN_N1, blN_N10]; omega

private theorem pow_1_split3 (d : ℕ) :
    (([1] : List (Fin 2)) ^ (d + 1)) =
      (([1, 1, 1] : List (Fin 2)) ^ ((d + 1) / 3)) ++ (([1] : List (Fin 2)) ^ ((d + 1) % 3)) := by
  have h3 : ∀ q : ℕ, (([1] : List (Fin 2)) ^ (3 * q)) = ([1, 1, 1] : List (Fin 2)) ^ q := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
        rw [show 3 * (q + 1) = 3 + 3 * q by omega, list_pow_add, ih, list_pow_succ_left]; rfl
  have hdiv : d + 1 = 3 * ((d + 1) / 3) + (d + 1) % 3 := (Nat.div_add_mod (d + 1) 3).symm
  conv_lhs => rw [hdiv]
  rw [list_pow_add, h3]

private abbrev StepSoundProp (s s' : GuardedStackState StackMode TokL TokR) : Prop :=
  evalOneSidedValid guardSpec s' = true ∧
  ∃ n,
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
    ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')

private theorem step_sound_main (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hhd : headD .mBR D = true) (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mBR, D, N⟩ = some s') :
    StepSoundProp ⟨.mBR, D, N⟩ s' := by
  dsimp only [StepSoundProp]
  cases D with
  | nil => nomatch hhd
  | cons fD restD =>
      rcases fD with ⟨tD, a⟩
      cases tD with
      | L0 => nomatch hhd
      | L01 => nomatch hhd
      | L1 =>
          cases N with
          | nil =>
              match a with
              | 0 =>
                  cases restD with
                  | nil =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      refine finish_step_DN .mBR .mBR _ _ _ _ 3
                        ((evalValid_iff _).mpr ⟨rfl, rfl, rfl⟩) ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                      · refine jblu_DN .mBR .mBR _ _ _ _ 3 (by omega) 0 0 0 3 false false
                          (hu_id specL _) (Or.inl ⟨[], [(.R1, 0), (.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
                          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                          (fun _ => ⟨Or.inr (Nat.le_refl _), rfl⟩) (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · simp only [evalStackCfg]; rw [encD_cons_D1, encD_nil, encN_nil, encN_cons_N1, encN_cons_N10, encN_nil]
                        have htm := tm_main_nil_1
                        change (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{3}
                          (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))))
                        rw [zero_cons_default]; exact htm
                  | cons f2 rest2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L1 => nomatch hvD
                      | L01 =>
                          have hvR2 : validD rest2 = true := validD_tail (validD_tail hvD)
                          cases d2 with
                          | zero =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_main_nil_1_01_0 (encGuardedHalf specL rest2)
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, (.L01, 0) :: pushD1 1 rest2, [(.R1, 0), (.R10, 0)]⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_D01_0_pushD1 0 hvR2, rfl⟩
                              refine finish_step_DN .mBR .mFL _ _ _ _ 7 hv2 ?_ (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                              · have huD := hu_prepend_out specL [(.L01, 0)] (hu_prepend specL [(.L1, 0), (.L01, 0)] (huD_pushD1 1 rest2))
                                have hbl1 : guardedStackBitLen specL [(.L1, 0), (.L01, 0)] + 0 = 3 := rfl
                                have hbl2 : guardedStackBitLen specL [(.L01, 0)] + 1 = 3 := rfl
                                rw [hbl1, hbl2] at huD
                                refine jblu_DN .mBR .mFL _ _ _ _ 7 (by omega) 3 3 0 3 false false huD
                                  (Or.inl ⟨[], [(.R1, 0), (.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
                                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encN_nil]; exact htm.2
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encD_pushD1, encN_nil, encN_cons_N1, encN_cons_N10]
                                change (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest2) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{7}
                                  (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest2) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))))
                                rw [zero_cons_default]; exact htm.1
                          | succ d2' =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_main_nil_1_01_k ((([0, 1] : List (Fin 2)) ^ d2') +> encGuardedHalf specL rest2)
                              have hsw := sweep_alt_01 d2' (encGuardedHalf specL rest2)
                                ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))
                              have hvN' : validN (pushN10 d2' [(.R1, 0), (.R10, 1), (.R1, 0), (.R10, 0)]) = true :=
                                validN_pushN10 d2' rfl
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, rest2, pushN10 d2' [(.R1, 0), (.R10, 1), (.R1, 0), (.R10, 0)]⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, hvR2, hvN'⟩
                              refine finish_step_DN .mBR .mFL _ _ _ _ (12 + 2 * d2') hv2 ?_ (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                              · have huD : HalfUpdate specL ((.L1, 0) :: (.L01, d2' + 1) :: rest2) rest2 (2 * d2' + 5) 0 false := by
                                  refine Or.inl ⟨[(.L1, 0), (.L01, d2' + 1)], [], rest2, rfl, rfl, ?_, rfl, rfl⟩
                                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                have huN : HalfUpdate specR [] (pushN10 d2' [(.R1, 0), (.R10, 1), (.R1, 0), (.R10, 0)]) 0 (2 * d2' + 8) false := by
                                  refine Or.inl ⟨[], pushN10 d2' [(.R1, 0), (.R10, 1), (.R1, 0), (.R10, 0)], [], rfl, by simp, rfl, ?_, rfl⟩
                                  rw [blN_pushN10]; rfl
                                refine jblu_DN .mBR .mFL _ _ _ _ (12 + 2 * d2') (by omega) (2 * d2' + 5) 0 0 (2 * d2' + 8) false false
                                  huD huN (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encN_nil]
                                change GSFinalStepDir target_tm
                                  (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d2') +> encGuardedHalf specL rest2)) {{1}}> (default : ListBlank (Fin 2)))
                                  (12 + 2 * d2') Dir.left
                                cases d2' with
                                | zero => simpa using htm.2
                                | succ d2'' =>
                                    exact gsDir_add (by omega) htm.1
                                      (sweep_alt_01_dir d2'' (encGuardedHalf specL rest2) _)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encN_nil, encN_pushN10,
                                  encN_cons_N1, encN_cons_N10, encN_cons_N1, encN_cons_N10, encN_nil]
                                have hcomp := mstep_add htm.1 hsw
                                change (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d2') +> encGuardedHalf specL rest2)) {{1}}> (default : ListBlank (Fin 2)))
                                  [target_tm]⊢^{12 + 2 * d2'}
                                  (encGuardedHalf specL rest2 <{{5}} ((([1, 0] : List (Fin 2)) ^ d2') +> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))))
                                rw [zero_cons_default]; exact hcomp
                      | L0 =>
                          have hvD0 : validD ((.L0, d2) :: rest2) = true := validD_tail hvD
                          have hvR2 : validD rest2 = true := validD_tail hvD0
                          match d2 with
                          | 0 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_main_nil_1_0 (encGuardedHalf specL rest2)
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD01 1 rest2, [(.R1, 0), (.R10, 0)]⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_pushD01 1 hvR2, rfl⟩
                              refine finish_step_DN .mBR .mFL _ _ _ _ 7 hv2 ?_ (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                              · have huD := hu_prepend specL [(.L1, 0), (.L0, 0)] (huD_pushD01 1 rest2)
                                have hbl : guardedStackBitLen specL [(.L1, 0), (.L0, 0)] + 0 = 2 := rfl
                                rw [hbl] at huD
                                refine jblu_DN .mBR .mFL _ _ _ _ 7 (by omega) 2 2 0 3 false false huD
                                  (Or.inl ⟨[], [(.R1, 0), (.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
                                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encN_nil]; exact htm.2
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encD_pushD01, encN_nil, encN_cons_N1, encN_cons_N10, encN_nil]
                                change (((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{7}
                                  (((0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest2) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))))
                                rw [zero_cons_default]; exact htm.1
                          | 1 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_main_nil_1_0 ((0 : Fin 2) >> encGuardedHalf specL rest2)
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, (.L01, 0) :: (.L0, 0) :: rest2, [(.R1, 0), (.R10, 0)]⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_D01_0_D0_cons (validD_D0_dec hvD0), rfl⟩
                              refine finish_step_DN .mBR .mFL _ _ _ _ 7 hv2 ?_ (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                              · refine jblu_DN .mBR .mFL _ _ _ _ 7 (by omega) 3 3 0 3 false false
                                  (Or.inl ⟨[(.L1, 0), (.L0, 1)], [(.L01, 0), (.L0, 0)], rest2, rfl, rfl,
                                    rfl, rfl, rfl⟩)
                                  (Or.inl ⟨[], [(.R1, 0), (.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
                                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encN_nil]; exact htm.2
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D0, encD_cons_D01, encN_nil, encN_cons_N1, encN_cons_N10]
                                change (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{7}
                                  (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))))
                                rw [zero_cons_default]; exact htm.1
                          | 2 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_main_nil_1_0 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2)
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, (.L01, 0) :: (.L0, 1) :: rest2, [(.R1, 0), (.R10, 0)]⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_D01_0_D0_cons (validD_D0_dec hvD0), rfl⟩
                              refine finish_step_DN .mBR .mFL _ _ _ _ 7 hv2 ?_ (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                              · refine jblu_DN .mBR .mFL _ _ _ _ 7 (by omega) 4 4 0 3 false false
                                  (Or.inl ⟨[(.L1, 0), (.L0, 2)], [(.L01, 0), (.L0, 1)], rest2, rfl, rfl,
                                    rfl, rfl, rfl⟩)
                                  (Or.inl ⟨[], [(.R1, 0), (.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
                                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encN_nil]; exact htm.2
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D0, encD_cons_D01, encN_nil, encN_cons_N1, encN_cons_N10]
                                change (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{7}
                                  (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))))
                                rw [zero_cons_default]; exact htm.1
                          | 3 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_main_nil_1_0 ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2)
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, (.L01, 0) :: (.L0, 2) :: rest2, [(.R1, 0), (.R10, 0)]⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_D01_0_D0_cons (validD_D0_dec hvD0), rfl⟩
                              refine finish_step_DN .mBR .mFL _ _ _ _ 7 hv2 ?_ (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                              · refine jblu_DN .mBR .mFL _ _ _ _ 7 (by omega) 5 5 0 3 false false
                                  (Or.inl ⟨[(.L1, 0), (.L0, 3)], [(.L01, 0), (.L0, 2)], rest2, rfl, rfl,
                                    rfl, rfl, rfl⟩)
                                  (Or.inl ⟨[], [(.R1, 0), (.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
                                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encN_nil]; exact htm.2
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D0, encD_cons_D01, encN_nil, encN_cons_N1, encN_cons_N10]
                                change (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{7}
                                  (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest2) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))))
                                rw [zero_cons_default]; exact htm.1
                          | d2' + 4 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_main_nil_1_0_ge4 ((([0] : List (Fin 2)) ^ d2') +> encGuardedHalf specL rest2)
                              have hvD0' : validD ((.L0, d2') :: rest2) = true :=
                                validD_D0_dec (validD_D0_dec (validD_D0_dec (validD_D0_dec hvD0)))
                              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, (.L1, 0) :: (.L0, 0) :: (.L01, 1) :: (.L0, d2') :: rest2, [(.R10, 0)]⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, hvD0', rfl⟩
                              refine finish_step_DN .mBR .mBR _ _ _ _ 27 hv2 ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                              · have hbl_lt : guardedStackBitLen specL ((.L1, 0) :: (.L0, d2' + 4) :: rest2) <
                                    guardedStackBitLen specL ((.L1, 0) :: (.L0, 0) :: (.L01, 1) :: (.L0, d2') :: rest2) := by
                                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                refine jblu_DN .mBR .mBR _ _ _ _ 27 (by omega) 5 6 0 2 (decide (2 ≤ d2' + 4)) false
                                  (huD_D1_0_D0_ge4 d2' rest2)
                                  (Or.inl ⟨[], [(.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
                                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                  (fun _ => ⟨Or.inr (Nat.le_of_lt hbl_lt), rfl⟩)
                                  (fun _ => Or.inl hbl_lt) (fun hf => nomatch hf)
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D0, encD_cons_D01, encN_nil, encN_cons_N10]
                                change (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d2') +> encGuardedHalf specL rest2)) {{1}}> (default : ListBlank (Fin 2)))
                                  [target_tm]⊢^{27}
                                  (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d2') +> encGuardedHalf specL rest2)) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))))
                                rw [zero_cons_default]; exact htm
              | 1 =>
                  cases restD with
                  | nil =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      refine finish_step_DN .mBR .mBR _ _ _ _ 8
                        ((evalValid_iff _).mpr ⟨rfl, rfl, rfl⟩) ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                      · refine jblu_DN .mBR .mBR _ _ _ _ 8 (by omega) 2 3 0 0 false false
                          (Or.inl ⟨[(.L1, 1)], [(.L1, 0), (.L01, 0)], [], rfl, rfl,
                            rfl, rfl, rfl⟩)
                          (hu_id specR _) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                          (fun _ => ⟨Or.inr (by decide), rfl⟩)
                          (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encD_nil, encN_nil]
                        exact tm_main_nil_11_empty
                  | cons f rest =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have hvR : validD (f :: rest) = true := validD_tail hvD
                      have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD10One (f :: rest), [(.R10, 0)]⟩ = true := by
                        have ⟨a', r', hr'⟩ := headD1_pushD1 1 (pushD0One (f :: rest)) (by omega)
                        refine (evalValid_iff _).mpr ⟨?_, validD_pushD10One hvR, rfl⟩
                        change headD .mBR (pushD1 1 (pushD0One (f :: rest))) = true
                        rw [hr']; rfl
                      refine finish_step_DN .mBR .mBR _ _ _ _ 6 hv2 ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                      · have hbl_eq : guardedStackBitLen specL ((.L1, 1) :: f :: rest) =
                            guardedStackBitLen specL (pushD10One (f :: rest)) := by
                          rw [blD_pushD10One_cons]; rw [guardedStackBitLen_cons]; rw [blD_D1]
                        have huD_clean : HalfUpdate specL ((.L1, 1) :: f :: rest) (pushD10One (f :: rest)) 2 2 false := by
                          rcases f with ⟨tf, df⟩
                          cases tf with
                          | L1 => nomatch hvD
                          | L0 =>
                              refine Or.inr ⟨[(.L1, 1)], [(.L1, 0)], .L0, df, df + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
                              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                              · exact (decide_eq_false (by omega)).symm
                          | L01 =>
                              refine Or.inl ⟨[(.L1, 1)], [(.L1, 0), (.L0, 0)], (.L01, df) :: rest, rfl, rfl, rfl, rfl, rfl⟩
                        refine jblu_DN .mBR .mBR _ _ _ _ 6 (by omega) 2 2 0 2 false false huD_clean
                          (Or.inl ⟨[], [(.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
                          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                          (fun _ => ⟨Or.inr (Nat.le_of_eq hbl_eq), rfl⟩) (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · simp only [evalStackCfg]; rw [encD_cons_D1, encD_pushD10One, encN_nil, encN_cons_N10, encN_nil]
                        have htm := tm_main_nil_11_rest (encGuardedHalf specL (f :: rest))
                        change (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (f :: rest)) {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{6}
                          (((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (f :: rest)) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))))
                        rw [zero_cons_default]; exact htm
              | 2 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hvR : validD restD = true := validD_tail hvD
                  have hv2 : evalOneSidedValid guardSpec ⟨.mBR, (.L1, 0) :: pushD01 2 restD, []⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, validD_D1_0_pushD01 1 hvR, rfl⟩
                  refine finish_step_DN .mBR .mBR _ _ _ _ 8 hv2 ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                  · have huD := hu_prepend_out specL [(.L1, 0)] (hu_prepend specL [(.L1, 2)] (huD_pushD01 2 restD))
                    have hbl1 : guardedStackBitLen specL [(.L1, 2)] + 0 = 3 := rfl
                    have hbl2 : guardedStackBitLen specL [(.L1, 0)] + 2 * 2 = 5 := rfl
                    rw [hbl1, hbl2] at huD
                    refine jblu_DN .mBR .mBR _ _ _ _ 8 (by omega) 3 5 0 0 false false huD (hu_id specR _)
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by change guardedFrameBitLen specL (.L1, 2) + guardedStackBitLen specL _ ≤ guardedFrameBitLen specL (.L1, 0) + guardedStackBitLen specL (pushD01 2 restD); rw [blD_D1, blD_D1, blD_pushD01]; omega), rfl⟩)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_cons_D1, encD_pushD01, encN_nil]
                    exact tm_main_nil_1_2 (encGuardedHalf specL restD)
              | a' + 3 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hvA : validD ((.L1, a') :: restD) = true := validD_D1_dec (validD_D1_dec (validD_D1_dec hvD))
                  have hv2 : evalOneSidedValid guardSpec ⟨.mBR, (.L1, 0) :: (.L01, 1) :: (.L1, a') :: restD, []⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hvA, rfl⟩
                  refine finish_step_DN .mBR .mBR _ _ _ _ 8 hv2 ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                  · have hbl_lt : guardedStackBitLen specL ((.L1, a' + 3) :: restD) <
                        guardedStackBitLen specL ((.L1, 0) :: (.L01, 1) :: (.L1, a') :: restD) := by
                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                    refine jblu_DN .mBR .mBR _ _ _ _ 8 (by omega) 3 5 0 0 (decide (2 ≤ a' + 3)) false
                      (huD_D1_a_ge3 a' restD) (hu_id specR _) (by omega) (by omega)
                      (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => ⟨Or.inr (Nat.le_of_lt hbl_lt), rfl⟩)
                      (fun _ => Or.inl hbl_lt) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encN_nil]
                    exact tm_main_nil_1_2 ((([1] : List (Fin 2)) ^ (a' + 1)) +> encGuardedHalf specL restD)
          | cons fN rs =>
              rcases fN with ⟨tN, dN⟩
              cases tN with
              | R10 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hvR : validN rs = true := validN_tail hvN
                  have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD10s (dN + 1) ((.L1, a) :: restD), rs⟩ = true := by
                    have ⟨a', r', hr'⟩ := headD1_pushD1 1 (pushD01 dN (pushD0One ((.L1, a) :: restD))) (by omega)
                    refine (evalValid_iff _).mpr ⟨?_, validD_pushD10s (dN + 1) hvD, hvR⟩
                    change headD .mBR (pushD1 1 (pushD01 dN (pushD0One ((.L1, a) :: restD)))) = true
                    rw [hr']; rfl
                  refine finish_step_DN .mBR .mBR _ _ _ _ (2 * (dN + 1)) hv2 ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                  · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushD10s dN ((.L1, a) :: restD)
                    refine jblu_DN .mBR .mBR _ _ _ _ (2 * (dN + 1)) (by omega) rdD wrD (2 * (dN + 1)) 0 pD false
                      huD (by simpa [blN_N10] using hu_pop_head specR (.R10, dN) rs)
                      (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by rw [blD_pushD10s_cons]; omega), rfl⟩)
                      (fun hp => Or.inl (hpD hp)) (fun hf => nomatch hf)
                  · simp only [evalStackCfg]; rw [encD_pushD10s, encN_cons_N10]
                    exact sweep_main_10 (dN + 1) (encGuardedHalf specL ((.L1, a) :: restD)) (encGuardedHalf specR rs)
              | R1 =>
                  obtain ⟨e, rest2, rfl⟩ := validN_cons_N1_head hvN
                  have hvR2 : validN rest2 = true := validN_tail (validN_tail hvN)
                  have hmod : (dN + 1) % 3 = 0 ∨ (dN + 1) % 3 = 1 ∨ (dN + 1) % 3 = 2 := by omega
                  rcases hmod with hrem0 | hrem1 | hrem2
                  · simp only [stepStack, hrem0] at hs; cases Option.some.inj hs
                    set q := (dN + 1) / 3
                    have hd_eq : dN + 1 = 3 * q := by omega
                    have hvMid : validD (pushD100s q ((.L1, a) :: restD)) = true := validD_pushD100s_D1 q a hvD
                    have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD10s (e + 1) (pushD100s q ((.L1, a) :: restD)), rest2⟩ = true := by
                      have ⟨a', r', hr'⟩ := headD1_pushD1 1 (pushD01 e (pushD0One (pushD100s q ((.L1, a) :: restD)))) (by omega)
                      refine (evalValid_iff _).mpr ⟨?_, validD_pushD10s (e + 1) hvMid, hvR2⟩
                      change headD .mBR (pushD1 1 (pushD01 e (pushD0One (pushD100s q ((.L1, a) :: restD))))) = true
                      rw [hr']; rfl
                    refine finish_step_DN .mBR .mBR _ _ _ _ (5 * q + 2 * (e + 1)) hv2 ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                    · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushD10s_pushD100s_D1 e q a restD
                      have huN : HalfUpdate specR ((.R1, dN) :: (.R10, e) :: rest2) rest2 (3 * q + 2 * (e + 1)) 0 false := by
                        refine Or.inl ⟨[(.R1, dN), (.R10, e)], [], rest2, rfl, rfl, ?_, rfl, rfl⟩
                        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      have hbl_le : guardedStackBitLen specL ((.L1, a) :: restD) ≤
                          guardedStackBitLen specL (pushD10s (e + 1) (pushD100s q ((.L1, a) :: restD))) := by
                        cases q with
                        | zero => rw [pushD100s, blD_pushD10s_cons]; omega
                        | succ q' =>
                            change _ ≤ guardedStackBitLen specL (pushD10s (e + 1) ((.L1, 0) :: _))
                            rw [blD_pushD10s_cons]; have h2 := blD_pushD100s_D1 (q' + 1) a restD
                            change guardedStackBitLen specL ((.L1, 0) :: _) = _ at h2; omega
                      refine jblu_DN .mBR .mBR _ _ _ _ (5 * q + 2 * (e + 1)) (by omega)
                        rdD wrD (3 * q + 2 * (e + 1)) 0 pD false huD huN (by omega) (by omega)
                        (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => ⟨Or.inr hbl_le, rfl⟩)
                        (fun hp => Or.inl (hpD hp)) (fun hf => nomatch hf)
                    · simp only [evalStackCfg]; rw [encD_pushD10s, encD_pushD100s, encN_cons_N1, encN_cons_N10,
                        pow_1_split3, hrem0, list_pow_zero, List.append_nil]
                      exact mstep_add (sweep_main_111 q _ _) (sweep_main_10 (e + 1) _ _)
                  · simp only [stepStack, hrem1] at hs; cases Option.some.inj hs
                    set q := (dN + 1) / 3
                    have hd_eq : dN = 3 * q := by omega
                    have hvMid : validD (pushD100s q ((.L1, a) :: restD)) = true := validD_pushD100s_D1 q a hvD
                    have hvN' : validN (pushN1 2 (decN10 e rest2)) = true := validN_pushN1 2 (validN_decN10 e (validN_tail hvN))
                    have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD0One (pushD100s q ((.L1, a) :: restD)), pushN1 2 (decN10 e rest2)⟩ = true :=
                      (evalValid_iff _).mpr ⟨rfl, validD_pushD0One hvMid, hvN'⟩
                    refine finish_step_DN .mBR .mFL _ _ _ _ (5 * q + 4) hv2 ?_ (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                    · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushD0One_pushD100s_D1 q a restD
                      have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN⟩ := huN_N1_rem1 q e rest2
                      rw [← hd_eq] at huN hpN
                      have hblD : guardedStackBitLen specL (pushD0One (pushD100s q ((.L1, a) :: restD))) =
                          3 * q + 1 + guardedStackBitLen specL ((.L1, a) :: restD) := by
                        cases q with
                        | zero => rw [pushD100s, blD_pushD0One_cons]
                        | succ q' =>
                            change guardedStackBitLen specL (pushD0One ((.L1, 0) :: _)) = _
                            rw [blD_pushD0One_cons]; have h2 := blD_pushD100s_D1 (q' + 1) a restD
                            change guardedStackBitLen specL ((.L1, 0) :: _) = _ at h2; omega
                      refine jblu_DN .mBR .mFL _ _ _ _ (5 * q + 4) (by omega)
                        rdD wrD rdN wrN pD pN huD huN (by omega) (by omega)
                        (fun ⟨⟨_, hnot⟩, _⟩ => hnot (by omega)) (fun hf => nomatch hf)
                        (fun hp => Or.inl (hpD hp))
                        (fun hp => Or.inr ⟨rfl, rfl, by have h := hpN hp; omega⟩)
                    · simp only [evalStackCfg]; rw [encN_cons_N1, encN_cons_N10_dec, pow_1_split3, hrem1, append_assoc_lb]
                      exact gsDir_add (by omega) (sweep_main_111 q _ _) (tm_main_R1_rem1 _ _).2
                    · simp only [evalStackCfg]; rw [encD_pushD0One, encD_pushD100s, encN_cons_N1, encN_cons_N10_dec,
                        encN_pushN1, pow_1_split3, hrem1, append_assoc_lb]
                      exact mstep_add (sweep_main_111 q _ _) (tm_main_R1_rem1 _ _).1
                  · simp only [stepStack, hrem2] at hs; cases Option.some.inj hs
                    set q := (dN + 1) / 3
                    have hd_eq : dN + 1 = 3 * q + 2 := by omega
                    have hvMid : validD (pushD100s q ((.L1, a) :: restD)) = true := validD_pushD100s_D1 q a hvD
                    have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD10s (e + 1) (pushD100s q ((.L1, a) :: restD)), pushN1 2 rest2⟩ = true := by
                      have ⟨a', r', hr'⟩ := headD1_pushD1 1 (pushD01 e (pushD0One (pushD100s q ((.L1, a) :: restD)))) (by omega)
                      refine (evalValid_iff _).mpr ⟨?_, validD_pushD10s (e + 1) hvMid, validN_pushN1 2 hvR2⟩
                      change headD .mBR (pushD1 1 (pushD01 e (pushD0One (pushD100s q ((.L1, a) :: restD))))) = true
                      rw [hr']; rfl
                    refine finish_step_DN .mBR .mBR _ _ _ _ (5 * q + 8 * (e + 1)) hv2 ?_ (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                    · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_pushD10s_pushD100s_D1 e q a restD
                      have ⟨wrN, huN0, hwrN⟩ := huN_pushN1 2 rest2
                      have huN := hu_prepend specR [(.R1, dN), (.R10, e)] huN0
                      have hblN : guardedStackBitLen specR [(.R1, dN), (.R10, e)] + 0 = 3 * q + 2 + 2 * (e + 1) := by
                        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      rw [hblN] at huN
                      have hbl_le : guardedStackBitLen specL ((.L1, a) :: restD) ≤
                          guardedStackBitLen specL (pushD10s (e + 1) (pushD100s q ((.L1, a) :: restD))) := by
                        cases q with
                        | zero => rw [pushD100s, blD_pushD10s_cons]; omega
                        | succ q' =>
                            change _ ≤ guardedStackBitLen specL (pushD10s (e + 1) ((.L1, 0) :: _))
                            rw [blD_pushD10s_cons]; have h2 := blD_pushD100s_D1 (q' + 1) a restD
                            change guardedStackBitLen specL ((.L1, 0) :: _) = _ at h2; omega
                      refine jblu_DN .mBR .mBR _ _ _ _ (5 * q + 8 * (e + 1)) (by omega)
                        rdD wrD (3 * q + 2 + 2 * (e + 1)) wrN pD false huD huN (by omega) (by omega)
                        (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun _ => ⟨Or.inr hbl_le, rfl⟩)
                        (fun hp => Or.inl (hpD hp)) (fun hf => nomatch hf)
                    · simp only [evalStackCfg]; rw [encD_pushD10s, encD_pushD100s, encN_cons_N1, encN_cons_N10,
                        encN_pushN1, pow_1_split3, hrem2, append_assoc_lb]
                      exact mstep_add (sweep_main_111 q _ _) (sweep_main_11_10s (e + 1) _ _)

private theorem step_sound_alt_nonD1 (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hnoD1 : notHeadD1 D)
    (hs : stepStack ⟨.mFL, D, N⟩ = some s') :
    StepSoundProp ⟨.mFL, D, N⟩ s' := by
  dsimp only [StepSoundProp]
  cases D with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have htm := tm_alt_nil (encGuardedHalf specR N)
      have hv2 : evalOneSidedValid guardSpec ⟨.mBR, [(.L1, 0)], pushN1 2 N⟩ = true :=
        (evalValid_iff _).mpr ⟨rfl, rfl, validN_pushN1 2 hvN⟩
      refine finish_step_DN .mFL .mBR _ _ _ _ 5 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
      · have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
        refine jblu_DN .mFL .mBR _ _ _ _ 5 (by omega) 0 1 0 wrN false false
          (Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
          huN (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
      · simp only [evalStackCfg]; rw [encD_nil]; exact htm.2
      · simp only [evalStackCfg]; rw [encD_nil, encD_cons_D1, encD_nil, encN_pushN1]; exact htm.1
  | cons fD restD =>
      rcases fD with ⟨tD, dD⟩
      cases tD with
      | L01 =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hvR : validD restD = true := validD_tail hvD
          have hv2 : evalOneSidedValid guardSpec ⟨.mFL, restD, pushN10 (dD + 1) N⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, hvR, validN_pushN10 (dD + 1) hvN⟩
          refine finish_step_DN .mFL .mFL _ _ _ _ (2 * (dD + 1)) hv2 ?_ (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
          · refine jblu_DN .mFL .mFL _ _ _ _ (2 * (dD + 1)) (by omega)
              (2 * (dD + 1)) 0 0 (2 * (dD + 1)) false false
              (by simpa [blD_D01] using hu_pop_head specL (.L01, dD) restD)
              (huN_pushN10 (dD + 1) N) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
              (fun _ => ⟨Or.inr (by rw [blN_pushN10]; omega), rfl⟩) (fun hf => nomatch hf) (fun hf => nomatch hf)
          · simp only [evalStackCfg]; rw [encD_cons_D01, encN_pushN10]
            exact sweep_alt_01 (dD + 1) (encGuardedHalf specL restD) (encGuardedHalf specR N)
      | L0 =>
          obtain ⟨k, rest2, rfl⟩ := validD_cons_D0_head hvD
          have hvD01 : validD ((.L01, k) :: rest2) = true := validD_tail hvD
          match dD with
          | 0 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have htm := tm_alt_D0_0 (encGuardedHalf specL (decD01 k rest2)) (encGuardedHalf specR N)
              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD10One (decD01 k rest2), pushN1 1 N⟩ = true := by
                have ⟨a', r', hr'⟩ := headD1_pushD1 1 (pushD0One (decD01 k rest2)) (by omega)
                refine (evalValid_iff _).mpr ⟨?_, validD_pushD10One (validD_decD01 k hvD01), validN_pushN1 1 hvN⟩
                change headD .mBR (pushD1 1 (pushD0One (decD01 k rest2))) = true
                rw [hr']; rfl
              refine finish_step_DN .mFL .mBR _ _ _ _ 8 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_D0_0_D01_dec k rest2
                have ⟨wrN, huN, hwrN⟩ := huN_pushN1 1 N
                have hblN := blN_pushN1_ge 1 N
                refine jblu_DN .mFL .mBR _ _ _ _ 8 (by omega) rdD wrD 0 wrN pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hf => nomatch hf)
                  (fun hp => Or.inr ⟨rfl, rfl, by have h := hpD hp; omega⟩) (fun hf => nomatch hf)
              · simp only [evalStackCfg]; rw [encD_cons_D0, encD_cons_D01_dec]; exact htm.2
              · simp only [evalStackCfg]; rw [encD_cons_D0, encD_cons_D01_dec, encD_pushD10One, encN_pushN1]; exact htm.1
          | 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have htm := tm_alt_D0_1 (encGuardedHalf specL (decD01 k rest2)) (encGuardedHalf specR N)
              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD1 2 (decD01 k rest2), pushN1 2 N⟩ = true := by
                have ⟨a', r', hr'⟩ := headD1_pushD1 2 (decD01 k rest2) (by omega)
                refine (evalValid_iff _).mpr ⟨?_, validD_pushD1 2 (validD_decD01 k hvD01), validN_pushN1 2 hvN⟩
                change headD .mBR (pushD1 2 (decD01 k rest2)) = true
                rw [hr']; rfl
              refine finish_step_DN .mFL .mBR _ _ _ _ 5 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_D0_1_D01_dec k rest2
                have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
                have hblN := blN_pushN1_ge 2 N
                refine jblu_DN .mFL .mBR _ _ _ _ 5 (by omega) rdD wrD 0 wrN pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hf => nomatch hf)
                  (fun hp => Or.inr ⟨rfl, rfl, by have h := hpD hp; omega⟩) (fun hf => nomatch hf)
              · simp only [evalStackCfg]; rw [encD_cons_D0, encD_cons_D01_dec]; exact htm.2
              · simp only [evalStackCfg]; rw [encD_cons_D0, encD_cons_D01_dec, encD_pushD1, encN_pushN1]; exact htm.1
          | 2 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have htm := tm_alt_D0_2 (encGuardedHalf specL ((.L01, k) :: rest2)) (encGuardedHalf specR N)
              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD1 1 ((.L01, k) :: rest2), pushN1 2 N⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, validD_pushD1 1 hvD01, validN_pushN1 2 hvN⟩
              refine finish_step_DN .mFL .mBR _ _ _ _ 5 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
                refine jblu_DN .mFL .mBR _ _ _ _ 5 (by omega) 3 1 0 wrN false false
                  (Or.inl ⟨[(.L0, 2)], [(.L1, 0)], (.L01, k) :: rest2, rfl, rfl,
                    rfl, rfl, rfl⟩)
                  huN (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg]; rw [encD_cons_D0]; exact htm.2
              · simp only [evalStackCfg]; rw [encD_cons_D0, encD_pushD1, encN_pushN1]; exact htm.1
          | d' + 3 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have htm := tm_alt_D0_2 ((([0] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specL ((.L01, k) :: rest2)) (encGuardedHalf specR N)
              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, (.L1, 0) :: (.L0, d') :: (.L01, k) :: rest2, pushN1 2 N⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, validD_D1_0_D0_cons hvD01, validN_pushN1 2 hvN⟩
              refine finish_step_DN .mFL .mBR _ _ _ _ 5 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
                have hblN := blN_pushN1_ge 2 N
                refine jblu_DN .mFL .mBR _ _ _ _ 5 (by omega) 3 1 0 wrN (decide (2 ≤ d' + 3)) false
                  (huD_D0_peel d' 3 ((.L01, k) :: rest2) (by omega)) huN (by omega) (by omega)
                  (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hf => nomatch hf)
                  (fun _ => Or.inr ⟨rfl, rfl, by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg]; rw [encD_cons_D0]; exact htm.2
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encN_pushN1]; exact htm.1
      | L1 => exact False.elim hnoD1

private theorem step_sound_alt_D1 (dD : ℕ) (restD : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD ((.L1, dD) :: restD) = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mFL, (.L1, dD) :: restD, N⟩ = some s') :
    StepSoundProp ⟨.mFL, (.L1, dD) :: restD, N⟩ s' := by
  dsimp only [StepSoundProp]
  match dD with
  | 0 =>
      cases restD with
      | nil =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have htm := tm_alt_D1_0_nil (encGuardedHalf specR N)
          have hv2 : evalOneSidedValid guardSpec ⟨.mBR, [(.L1, 0)], pushN10 1 N⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, rfl, validN_pushN10 1 hvN⟩
          refine finish_step_DN .mFL .mBR _ _ _ _ 3 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mFL .mBR _ _ _ _ 3 (by omega) 0 0 0 2 false false
              (hu_id specL _) (huN_pushN10 1 N) (by omega) (by omega)
              (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
          · simp only [evalStackCfg]; rw [encD_cons_D1, encD_nil]; exact htm.2
          · simp only [evalStackCfg]; rw [encD_cons_D1, encD_nil, encN_pushN10]; exact htm.1
      | cons f2 rest2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | L1 => nomatch hvD
          | L0 =>
              have hvD0 : validD ((.L0, d2) :: rest2) = true := validD_tail hvD
              obtain ⟨k, rest3, rfl⟩ := validD_cons_D0_head hvD0
              have hvD01 : validD ((.L01, k) :: rest3) = true := validD_tail hvD0
              match d2 with
              | 0 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have htm := tm_alt_D1_0_D0_0 (encGuardedHalf specL (decD01 k rest3)) (encGuardedHalf specR N)
                  have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD1 2 (decD01 k rest3), pushN10 1 N⟩ = true := by
                    have ⟨a', r', hr'⟩ := headD1_pushD1 2 (decD01 k rest3) (by omega)
                    refine (evalValid_iff _).mpr ⟨?_, validD_pushD1 2 (validD_decD01 k hvD01), validN_pushN10 1 hvN⟩
                    change headD .mBR (pushD1 2 (decD01 k rest3)) = true
                    rw [hr']; rfl
                  refine finish_step_DN .mFL .mBR _ _ _ _ 3 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
                  · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD⟩ := huD_D1_0_D0_0_D01_dec k rest3
                    refine jblu_DN .mFL .mBR _ _ _ _ 3 (by omega) rdD wrD 0 2 pD false huD (huN_pushN10 1 N)
                      (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hf => nomatch hf)
                      (fun hp => Or.inr ⟨rfl, rfl, by have h := hpD hp; rw [blN_pushN10]; omega⟩) (fun hf => nomatch hf)
                  · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encD_cons_D01_dec]; exact htm.2
                  · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encD_cons_D01_dec, encD_pushD1, encN_pushN10]; exact htm.1
              | 1 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have htm := tm_alt_D1_0_D0_1 (encGuardedHalf specL ((.L01, k) :: rest3)) (encGuardedHalf specR N)
                  have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD1 1 ((.L01, k) :: rest3), pushN10 1 N⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, validD_pushD1 1 hvD01, validN_pushN10 1 hvN⟩
                  refine finish_step_DN .mFL .mBR _ _ _ _ 3 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
                  · refine jblu_DN .mFL .mBR _ _ _ _ 3 (by omega) 3 1 0 2 false false
                      (Or.inl ⟨[(.L1, 0), (.L0, 1)], [(.L1, 0)], (.L01, k) :: rest3, rfl, rfl,
                        rfl, rfl, rfl⟩)
                      (huN_pushN10 1 N) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0]; exact htm.2
                  · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encD_pushD1, encN_pushN10]; exact htm.1
              | d2' + 2 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have htm := tm_alt_D1_0_D0_1 ((([0] : List (Fin 2)) ^ (d2' + 1)) +> encGuardedHalf specL ((.L01, k) :: rest3)) (encGuardedHalf specR N)
                  have hv2 : evalOneSidedValid guardSpec ⟨.mBR, (.L1, 0) :: (.L0, d2') :: (.L01, k) :: rest3, pushN10 1 N⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, validD_D1_0_D0_cons hvD01, validN_pushN10 1 hvN⟩
                  refine finish_step_DN .mFL .mBR _ _ _ _ 3 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
                  · refine jblu_DN .mFL .mBR _ _ _ _ 3 (by omega) 3 1 0 2 (decide (2 ≤ d2' + 2)) false
                      (huD_D1_0_D0_peel2 d2' ((.L01, k) :: rest3)) (huN_pushN10 1 N) (by omega) (by omega)
                      (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hf => nomatch hf)
                      (fun _ => Or.inr ⟨rfl, rfl, by rw [blN_pushN10]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩)
                      (fun hf => nomatch hf)
                  · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0]; exact htm.2
                  · simp only [evalStackCfg, encD_cons_D1, encD_cons_D0, encN_pushN10]; exact htm.1
          | L01 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hvR2 : validD rest2 = true := validD_tail (validD_tail hvD)
              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, rest2, pushN10 d2 (pushN110 N)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hvR2, validN_pushN10 d2 (validN_pushN110 hvN)⟩
              refine finish_step_DN .mFL .mFL _ _ _ _ (3 + 2 * d2) hv2 ?_ (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
              · refine jblu_DN .mFL .mFL _ _ _ _ (3 + 2 * d2) (by omega) (3 + 2 * d2) 0 0 (2 * d2 + 3) false false
                  (Or.inl ⟨[(.L1, 0), (.L01, d2)], [], rest2, rfl, rfl,
                    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl, rfl⟩)
                  (huN_pushN10_pushN110 d2 N) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                  (fun _ => ⟨Or.inr (by rw [blN_pushN10, blN_pushN110]; omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encN_pushN10, encN_pushN110]
                exact mstep_add
                  (tm_alt_D1_0_D01 ((([0, 1] : List (Fin 2)) ^ d2) +> encGuardedHalf specL rest2) (encGuardedHalf specR N))
                  (sweep_alt_01 d2 (encGuardedHalf specL rest2) _)
  | 1 =>
      cases restD with
      | nil => simp only [stepStack] at hs; nomatch hs
      | cons f2 rest2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | L1 => nomatch hvD
          | L0 => simp only [stepStack] at hs; nomatch hs
          | L01 =>
              have hvR2 : validD rest2 = true := validD_tail (validD_tail hvD)
              match d2 with
              | 0 =>
                  cases rest2 with
                  | nil =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have hv2 : evalOneSidedValid guardSpec ⟨.mFL, [(.L01, 0)], pushN110 N⟩ = true :=
                        (evalValid_iff _).mpr ⟨rfl, rfl, validN_pushN110 hvN⟩
                      refine finish_step_DN .mFL .mFL _ _ _ _ 9 hv2 ?_ (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                      · refine jblu_DN .mFL .mFL _ _ _ _ 9 (by omega) 4 2 0 3 false false
                          (Or.inl ⟨[(.L1, 1), (.L01, 0)], [(.L01, 0)], [], rfl, rfl,
                            rfl, rfl, rfl⟩)
                          (huN_pushN110 N) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                          (fun _ => ⟨Or.inr (by rw [blN_pushN110]; omega), rfl⟩)
                          (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encD_nil, encN_pushN110]
                        exact tm_alt_D1_1_01_nil (encGuardedHalf specR N)
                  | cons f3 rest3 =>
                      rcases f3 with ⟨t3, d3⟩
                      cases t3 with
                      | L01 => nomatch validD_tail hvD
                      | L1 =>
                          have hvD1_3 : validD ((.L1, d3) :: rest3) = true := hvR2
                          have hvR3 : validD rest3 = true := validD_tail hvR2
                          cases d3 with
                          | zero =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have hno3 : notHeadD1 rest3 := by
                                cases rest3 with | nil => trivial | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => nomatch hvD1_3 | L0 => trivial | L01 => trivial
                              have htm := tm_alt_D1_1_01_D1 (encGuardedHalf specL rest3) (encGuardedHalf specR N)
                              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD1 2 (pushD0One rest3), pushN1 2 N⟩ = true := by
                                have ⟨a', r', hr'⟩ := headD1_pushD1 2 (pushD0One rest3) (by omega)
                                refine (evalValid_iff _).mpr ⟨?_, validD_pushD1 2 (validD_pushD0One hvR3), validN_pushN1 2 hvN⟩
                                change headD .mBR (pushD1 2 (pushD0One rest3)) = true
                                rw [hr']; rfl
                              refine finish_step_DN .mFL .mBR _ _ _ _ 13 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
                              · have ⟨rdD, wrD, huD0, hrdD, hwrD⟩ := huD_pushD1_2_pushD0One_noD1 hno3
                                have huD := hu_prepend specL [(.L1, 1), (.L01, 0), (.L1, 0)] huD0
                                have hbl : guardedStackBitLen specL [(.L1, 1), (.L01, 0), (.L1, 0)] + rdD = 5 := by
                                  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                rw [hbl] at huD
                                have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
                                refine jblu_DN .mFL .mBR _ _ _ _ 13 (by omega) 5 wrD 0 wrN false false huD huN
                                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encD_cons_D1]; exact htm.2
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encD_pushD1, encD_pushD0One, encN_pushN1]; exact htm.1
                          | succ d3' =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_alt_D1_1_01_D1 ((([1] : List (Fin 2)) ^ (d3' + 1)) +> encGuardedHalf specL rest3) (encGuardedHalf specR N)
                              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD1 2 (pushD0One ((.L1, d3') :: rest3)), pushN1 2 N⟩ = true := by
                                have ⟨a', r', hr'⟩ := headD1_pushD1 2 (pushD0One ((.L1, d3') :: rest3)) (by omega)
                                refine (evalValid_iff _).mpr ⟨?_, validD_pushD1 2 (validD_pushD0One (validD_D1_dec hvD1_3)), validN_pushN1 2 hvN⟩
                                change headD .mBR (pushD1 2 (pushD0One ((.L1, d3') :: rest3))) = true
                                rw [hr']; rfl
                              refine finish_step_DN .mFL .mBR _ _ _ _ 13 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
                              · have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
                                have hblN := blN_pushN1_ge 2 N
                                cases d3' with
                                | zero =>
                                    have huD0 := hu_prepend_out specL [(.L1, 1)] (huD_pushD01 1 rest3)
                                    have huD := hu_prepend specL [(.L1, 1), (.L01, 0), (.L1, 1)] huD0
                                    have hbl1 : guardedStackBitLen specL [(.L1, 1), (.L01, 0), (.L1, 1)] + 0 = 6 := rfl
                                    have hbl2 : guardedStackBitLen specL [(.L1, 1)] + 2 * 1 = 4 := rfl
                                    rw [hbl1, hbl2] at huD
                                    have hEq : pushD1 2 (pushD0One ((.L1, 0) :: rest3)) = (.L1, 1) :: pushD01 1 rest3 := by
                                      simp only [pushD0One]; cases rest3 with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> rfl
                                    rw [hEq]
                                    refine jblu_DN .mFL .mBR _ _ _ _ 13 (by omega) 6 4 0 wrN false false huD huN
                                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                                | succ d3'' =>
                                    have hEq : pushD1 2 (pushD0One ((.L1, d3'' + 1) :: rest3)) = (.L1, 1) :: (.L01, 0) :: (.L1, d3'') :: rest3 := rfl
                                    rw [hEq]
                                    have huD : HalfUpdate specL ((.L1, 1) :: (.L01, 0) :: (.L1, d3'' + 2) :: rest3)
                                        ((.L1, 1) :: (.L01, 0) :: (.L1, d3'') :: rest3) 6 4 (decide (2 ≤ d3'' + 2)) := by
                                      refine Or.inr ⟨[(.L1, 1), (.L01, 0)], [(.L1, 1), (.L01, 0)], .L1, d3'' + 2, d3'', rest3, rfl, rfl, by decide, ?_, ?_, ?_⟩
                                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                                    refine jblu_DN .mFL .mBR _ _ _ _ 13 (by omega) 6 4 0 wrN (decide (2 ≤ d3'' + 2)) false huD huN
                                      (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hf => nomatch hf)
                                      (fun _ => Or.inr ⟨rfl, rfl, by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1, blD_D01]; omega⟩)
                                      (fun hf => nomatch hf)
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01]; exact htm.2
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encD_pushD1, encD_pushD0One, encN_pushN1]; exact htm.1
                      | L0 =>
                          have hvD0_3 : validD ((.L0, d3) :: rest3) = true := hvR2
                          have hvR3 : validD rest3 = true := validD_tail hvR2
                          match d3 with
                          | 0 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD01 1 rest3, pushN110 N⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_pushD01 1 hvR3, validN_pushN110 hvN⟩
                              refine finish_step_DN .mFL .mFL _ _ _ _ 9 hv2 ?_ (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                              · have huD := hu_prepend specL [(.L1, 1), (.L01, 0), (.L0, 0)] (huD_pushD01 1 rest3)
                                have hbl : guardedStackBitLen specL [(.L1, 1), (.L01, 0), (.L0, 0)] + 0 = 5 := rfl
                                rw [hbl] at huD
                                refine jblu_DN .mFL .mFL _ _ _ _ 9 (by omega) 5 2 0 3 false false huD (huN_pushN110 N)
                                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                  (fun _ => ⟨Or.inr (by rw [blN_pushN110]; omega), rfl⟩)
                                  (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encD_cons_D0, encD_pushD01, encN_pushN110]
                                exact tm_alt_D1_1_01_D0_0 (encGuardedHalf specL rest3) (encGuardedHalf specR N)
                          | 1 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, (.L01, 0) :: (.L0, 0) :: rest3, pushN110 N⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_D01_0_D0_cons (validD_D0_dec hvD0_3), validN_pushN110 hvN⟩
                              refine finish_step_DN .mFL .mFL _ _ _ _ 9 hv2 ?_ (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                              · refine jblu_DN .mFL .mFL _ _ _ _ 9 (by omega) 6 3 0 3 false false
                                  (Or.inl ⟨[(.L1, 1), (.L01, 0), (.L0, 1)], [(.L01, 0), (.L0, 0)], rest3, rfl, rfl,
                                    rfl, rfl, rfl⟩)
                                  (huN_pushN110 N) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                  (fun _ => ⟨Or.inr (by rw [blN_pushN110]; omega), rfl⟩)
                                  (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encD_cons_D0, encN_pushN110]
                                exact tm_alt_D1_1_01_D0_0 ((0 : Fin 2) >> encGuardedHalf specL rest3) (encGuardedHalf specR N)
                          | 2 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, (.L01, 0) :: (.L0, 1) :: rest3, pushN110 N⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_D01_0_D0_cons (validD_D0_dec hvD0_3), validN_pushN110 hvN⟩
                              refine finish_step_DN .mFL .mFL _ _ _ _ 9 hv2 ?_ (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                              · refine jblu_DN .mFL .mFL _ _ _ _ 9 (by omega) 7 4 0 3 false false
                                  (Or.inl ⟨[(.L1, 1), (.L01, 0), (.L0, 2)], [(.L01, 0), (.L0, 1)], rest3, rfl, rfl,
                                    rfl, rfl, rfl⟩)
                                  (huN_pushN110 N) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                  (fun _ => ⟨Or.inr (by rw [blN_pushN110]; omega), rfl⟩)
                                  (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encD_cons_D0, encN_pushN110]
                                exact tm_alt_D1_1_01_D0_0 ((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL rest3) (encGuardedHalf specR N)
                          | 3 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_alt_D1_1_01_D0_3 (encGuardedHalf specL rest3) (encGuardedHalf specR N)
                              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, pushD1 1 rest3, (.R1, 1) :: (.R10, 0) :: pushN110 N⟩ = true := by
                                have ⟨a', r', hr'⟩ := headD1_pushD1 1 rest3 (by omega)
                                refine (evalValid_iff _).mpr ⟨?_, validD_pushD1 1 hvR3, validN_N1_1_N10_0_pushN110 hvN⟩
                                change headD .mBR (pushD1 1 rest3) = true
                                rw [hr']; rfl
                              refine finish_step_DN .mFL .mBR _ _ _ _ 16 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
                              · have huD := hu_prepend specL [(.L1, 1), (.L01, 0), (.L0, 3)] (huD_pushD1 1 rest3)
                                have hblD : guardedStackBitLen specL [(.L1, 1), (.L01, 0), (.L0, 3)] + 0 = 8 := rfl
                                rw [hblD] at huD
                                have huN := hu_prepend_out specR [(.R1, 1), (.R10, 0)] (huN_pushN110 N)
                                have hblN : guardedStackBitLen specR [(.R1, 1), (.R10, 0)] + 3 = 7 := rfl
                                rw [hblN] at huN
                                refine jblu_DN .mFL .mBR _ _ _ _ 16 (by omega) 8 1 0 7 false false huD huN
                                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encD_cons_D0]; exact htm.2
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encD_cons_D0, encD_pushD1,
                                  encN_cons_N1, encN_cons_N10, encN_pushN110]; exact htm.1
                          | d3' + 4 =>
                              simp only [stepStack] at hs; cases Option.some.inj hs
                              have htm := tm_alt_D1_1_01_D0_3 ((([0] : List (Fin 2)) ^ (d3' + 1)) +> encGuardedHalf specL rest3) (encGuardedHalf specR N)
                              have hvD0' : validD ((.L0, d3') :: rest3) = true :=
                                validD_D0_dec (validD_D0_dec (validD_D0_dec (validD_D0_dec hvD0_3)))
                              have hv2 : evalOneSidedValid guardSpec ⟨.mBR, (.L1, 0) :: (.L0, d3') :: rest3, (.R1, 1) :: (.R10, 0) :: pushN110 N⟩ = true :=
                                (evalValid_iff _).mpr ⟨rfl, validD_D1_0_D0_cons hvD0', validN_N1_1_N10_0_pushN110 hvN⟩
                              refine finish_step_DN .mFL .mBR _ _ _ _ 16 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
                              · have huN := hu_prepend_out specR [(.R1, 1), (.R10, 0)] (huN_pushN110 N)
                                have hblN : guardedStackBitLen specR [(.R1, 1), (.R10, 0)] + 3 = 7 := rfl
                                rw [hblN] at huN
                                refine jblu_DN .mFL .mBR _ _ _ _ 16 (by omega) 8 1 0 7 (decide (2 ≤ d3' + 4)) false
                                  (huD_D1_1_01_0_D0_peel4 d3' rest3) huN (by omega) (by omega)
                                  (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hf => nomatch hf)
                                  (fun _ => Or.inr ⟨rfl, rfl, by
                                    have hblN2 : guardedStackBitLen specR ((.R1, 1) :: (.R10, 0) :: pushN110 N) =
                                        7 + guardedStackBitLen specR N := by
                                      change guardedFrameBitLen specR (.R1, 1) +
                                        (guardedFrameBitLen specR (.R10, 0) + guardedStackBitLen specR (pushN110 N)) = _
                                      rw [blN_N1, blN_N10, blN_pushN110]; omega
                                    rw [hblN2]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩)
                                  (fun hf => nomatch hf)
                              · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encD_cons_D0]; exact htm.2
                              · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encD_cons_D0, encN_cons_N1, encN_cons_N10, encN_pushN110]; exact htm.1
              | 1 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD1 1 rest2, pushN10 1 (pushN110 N)⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, validD_pushD1 1 hvR2, validN_pushN10 1 (validN_pushN110 hvN)⟩
                  refine finish_step_DN .mFL .mFL _ _ _ _ 11 hv2 ?_ (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                  · have huD := hu_prepend specL [(.L1, 1), (.L01, 1)] (huD_pushD1 1 rest2)
                    have hbl : guardedStackBitLen specL [(.L1, 1), (.L01, 1)] + 0 = 6 := rfl
                    rw [hbl] at huD
                    refine jblu_DN .mFL .mFL _ _ _ _ 11 (by omega) 6 1 0 5 false false huD
                      (huN_pushN10_pushN110 1 N) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by rw [blN_pushN10, blN_pushN110]; omega), rfl⟩)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D01, encD_pushD1, encN_pushN10, encN_pushN110]
                    exact tm_alt_D1_1_01_1 (encGuardedHalf specL rest2) (encGuardedHalf specR N)
              | d2' + 2 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv2 : evalOneSidedValid guardSpec ⟨.mFL, rest2, pushN10 d2' (pushN110 (pushN10 1 (pushN110 N)))⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hvR2, validN_pushN10 d2' (validN_pushN110 (validN_pushN10 1 (validN_pushN110 hvN)))⟩
                  refine finish_step_DN .mFL .mFL _ _ _ _ (14 + 2 * d2') hv2 ?_ (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                  · refine jblu_DN .mFL .mFL _ _ _ _ (14 + 2 * d2') (by omega) (8 + 2 * d2') 0 0 (2 * d2' + 8) false false
                      (Or.inl ⟨[(.L1, 1), (.L01, d2' + 2)], [], rest2, rfl, rfl,
                        by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl, rfl⟩)
                      (huN_pushN10_N110_N10_N110 d2' N) (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by rw [blN_pushN10, blN_pushN110, blN_pushN10, blN_pushN110]; omega), rfl⟩)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_cons_D1, encD_cons_D01, encN_pushN10, encN_pushN110]
                    exact mstep_add
                      (tm_alt_D1_1_01_ge2 ((([0, 1] : List (Fin 2)) ^ d2') +> encGuardedHalf specL rest2) (encGuardedHalf specR N))
                      (sweep_alt_01 d2' (encGuardedHalf specL rest2) _)
  | d' + 2 =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have htm := tm_alt_D1_ge2 ((([1] : List (Fin 2)) ^ d') +> encGuardedHalf specL restD) (encGuardedHalf specR N)
      have hv2 : evalOneSidedValid guardSpec ⟨.mBR, (.L1, d') :: restD, pushN1 2 N⟩ = true :=
        (evalValid_iff _).mpr ⟨rfl, validD_D1_dec (validD_D1_dec hvD), validN_pushN1 2 hvN⟩
      refine finish_step_DN .mFL .mBR _ _ _ _ 7 hv2 ?_ (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
      · have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
        have hblN := blN_pushN1_ge 2 N
        refine jblu_DN .mFL .mBR _ _ _ _ 7 (by omega) 2 0 0 wrN (decide (2 ≤ d' + 2)) false
          (huD_D1_peel d' restD) huN (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hf => nomatch hf)
          (fun _ => Or.inr ⟨rfl, rfl, by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩)
          (fun hf => nomatch hf)
      · simp only [evalStackCfg]; rw [encD_cons_D1]; exact htm.2
      · simp only [evalStackCfg, encD_cons_D1, encN_pushN1]; exact htm.1

theorem one_sided_word_stack_step_sound :
    ∀ s s', evalOneSidedValid guardSpec s = true →
      stepStack s = some s' →
      evalOneSidedValid guardSpec s' = true ∧
      ∃ n,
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
  rcases s with ⟨m, D, N⟩
  have ⟨hhd, hvD, hvN⟩ := (evalValid_iff _).mp hv
  dsimp only at hhd hvD hvN
  cases m with
  | mBR => exact step_sound_main D N s' hhd hvD hvN hs
  | mFL =>
      cases D with
      | nil => exact step_sound_alt_nonD1 [] N s' hvD hvN trivial hs
      | cons fD restD =>
          rcases fD with ⟨tD, dD⟩
          cases tD with
          | L0 => exact step_sound_alt_nonD1 ((.L0, dD) :: restD) N s' hvD hvN trivial hs
          | L01 => exact step_sound_alt_nonD1 ((.L01, dD) :: restD) N s' hvD hvN trivial hs
          | L1 => exact step_sound_alt_D1 dD restD N s' hvD hvN hs
private theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true →
      stepStack s = none →
      ∃ n_h c_h, n_h ≤ 64 ∧
        ((evalStackCfg s) [target_tm]⊢^{n_h} c_h) ∧
        (step target_tm c_h).isNone = true := by
  intro s hv hs
  rcases s with ⟨m, D, N⟩
  have ⟨hhd, hvD, hvN⟩ := (evalValid_iff _).mp hv
  dsimp only at hhd hvD hvN
  cases m with
  | mBR =>
      cases D with
      | nil => nomatch hhd
      | cons fD restD =>
          rcases fD with ⟨tD, a⟩
          cases tD with
          | L0 => nomatch hhd
          | L01 => nomatch hhd
          | L1 =>
              cases N with
              | nil =>
                  match a with
                  | 0 =>
                      cases restD with
                      | nil => simp only [stepStack] at hs; nomatch hs
                      | cons f2 rest2 =>
                          rcases f2 with ⟨t2, d2⟩
                          cases t2 with
                          | L1 => nomatch hvD
                          | L01 => cases d2 <;> (simp only [stepStack] at hs; nomatch hs)
                          | L0 =>
                              match d2 with
                              | 0 | 1 | 2 | 3 | _ + 4 => simp only [stepStack] at hs; nomatch hs
                  | 1 => cases restD <;> (simp only [stepStack] at hs; nomatch hs)
                  | 2 => simp only [stepStack] at hs; nomatch hs
                  | _ + 3 => simp only [stepStack] at hs; nomatch hs
              | cons fN rs =>
                  rcases fN with ⟨tN, dN⟩
                  cases tN with
                  | R10 => simp only [stepStack] at hs; nomatch hs
                  | R1 =>
                      obtain ⟨e, rest2, rfl⟩ := validN_cons_N1_head hvN
                      have hmod : (dN + 1) % 3 = 0 ∨ (dN + 1) % 3 = 1 ∨ (dN + 1) % 3 = 2 := by omega
                      rcases hmod with h | h | h <;> (simp only [stepStack, h] at hs; nomatch hs)
  | mFL =>
      cases D with
      | nil => simp only [stepStack] at hs; nomatch hs
      | cons fD restD =>
          rcases fD with ⟨tD, dD⟩
          cases tD with
          | L01 => simp only [stepStack] at hs; nomatch hs
          | L0 =>
              obtain ⟨k, rest2, rfl⟩ := validD_cons_D0_head hvD
              match dD with
              | 0 | 1 | 2 | _ + 3 => simp only [stepStack] at hs; nomatch hs
          | L1 =>
              match dD with
              | 0 =>
                  cases restD with
                  | nil => simp only [stepStack] at hs; nomatch hs
                  | cons f2 rest2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L1 => nomatch hvD
                      | L01 => simp only [stepStack] at hs; nomatch hs
                      | L0 =>
                          obtain ⟨k, rest3, rfl⟩ := validD_cons_D0_head (validD_tail hvD)
                          match d2 with
                          | 0 | 1 | _ + 2 => simp only [stepStack] at hs; nomatch hs
              | 1 =>
                  cases restD with
                  | nil =>
                      have ⟨c_h, hstep, hnone⟩ := tm_halt_1100 default (encGuardedHalf specR N)
                      refine ⟨3, c_h, by decide, ?_, by rw [hnone]; rfl⟩
                      simp only [evalStackCfg]; rw [encD_cons_D1, encD_nil]
                      change (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} encGuardedHalf specR N) [target_tm]⊢^{3} c_h
                      rw [← zero_cons_default]; conv_lhs => rw [← zero_cons_default]
                      exact hstep
                  | cons f2 rest2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L1 => nomatch hvD
                      | L0 =>
                          have hvD0 : validD ((.L0, d2) :: rest2) = true := validD_tail hvD
                          obtain ⟨k, rest3, rfl⟩ := validD_cons_D0_head hvD0
                          cases d2 with
                          | zero =>
                              have ⟨c_h, hstep, hnone⟩ := tm_halt_1100
                                ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL rest3)) (encGuardedHalf specR N)
                              refine ⟨3, c_h, by decide, ?_, by rw [hnone]; rfl⟩
                              simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0, encD_cons_D01]; exact hstep
                          | succ d2' =>
                              have ⟨c_h, hstep, hnone⟩ := tm_halt_1100
                                (((([0] : List (Fin 2)) ^ d2') +> encGuardedHalf specL ((.L01, k) :: rest3))) (encGuardedHalf specR N)
                              refine ⟨3, c_h, by decide, ?_, by rw [hnone]; rfl⟩
                              simp only [evalStackCfg]; rw [encD_cons_D1, encD_cons_D0]; exact hstep
                      | L01 =>
                          match d2 with
                          | 0 =>
                              cases rest2 with
                              | nil => simp only [stepStack] at hs; nomatch hs
                              | cons f3 rest3 =>
                                  rcases f3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | L01 => nomatch validD_tail hvD
                                  | L1 => cases d3 <;> (simp only [stepStack] at hs; nomatch hs)
                                  | L0 =>
                                      match d3 with
                                      | 0 | 1 | 2 | 3 | _ + 4 => simp only [stepStack] at hs; nomatch hs
                          | 1 => simp only [stepStack] at hs; nomatch hs
                          | _ + 2 => simp only [stepStack] at hs; nomatch hs
              | _ + 2 => simp only [stepStack] at hs; nomatch hs


-- ============================================================================
-- Section 9: Audits, Blank-Tape Orbit, & Final `HasOneSidedWordStackReduction`
-- ============================================================================

private theorem specL_word_inj : Function.Injective specL.word := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd h (by decide)

private theorem specR_word_inj : Function.Injective specR.word := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd h (by decide)

private theorem audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mBR, .mFL], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.L0, .L1, .L01], [.R1, .R10],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L0 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L01 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
  · intro t
    cases t with
    | R1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R10 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩

private theorem audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mBR => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mFL => exact ⟨5, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private theorem audit_frame_hygiene :
    ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hv
  have ⟨_, hvD, hvN⟩ := (evalValid_iff s).mp hv
  exact ⟨merged_D hvD, merged_N hvN, noAdjStride0_D s.L, noAdjStride0_N s.R,
    noTripleCommute_D hvD, noTripleCommute_N hvN, noAdjNonPrim_D hvD, noAdjNonPrim_N hvN,
    no3Distinct_D s.L, no3Distinct_N s.R, anchored_D hvD, anchored_N hvN⟩

private theorem audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨0, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mBR => change some (1 : Fin 6) ≠ some 0; decide
  | mFL => change some (5 : Fin 6) ≠ some 0; decide

private def depthDPair : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L1, 0) :: (.L01, 0) :: depthDPair k

private theorem validD_depthDPair : ∀ k : ℕ, validD (depthDPair k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => validD_depthDPair (k + 1)

private theorem length_depthDPair : ∀ k : ℕ, (depthDPair k).length = 2 * k
  | 0 => rfl
  | k + 1 => by change (depthDPair k).length + 2 = 2 * (k + 1); rw [length_depthDPair k]; omega

private theorem audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mFL, depthDPair D, []⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, validD_depthDPair D, rfl⟩, ?_⟩
  change D ≤ (depthDPair D).length + 0
  rw [length_depthDPair D]; omega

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
  refine ⟨fun D => ⟨.mFL, [(.L01, D)], []⟩, fun D => ?_⟩
  dsimp only
  have hv0 : evalOneSidedValid guardSpec ⟨.mFL, [(.L01, D)], []⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, rfl, rfl⟩
  have hsw := sweep_alt_01 (D + 1) default default
  refine ⟨hv0, ⟨.mFL, [], pushN10 (D + 1) []⟩, 2 * (D + 1), rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine jblu_DN .mFL .mFL [(.L01, D)] [] [] (pushN10 (D + 1) []) (2 * (D + 1)) (by omega)
      (2 * (D + 1)) 0 0 (2 * (D + 1)) false false
      (by simpa [blD_D01] using hu_pop_head specL (.L01, D) [])
      (huN_pushN10 (D + 1) [])
      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
      (fun _ => ⟨Or.inr (by rw [blN_pushN10]; omega), rfl⟩)
      (fun hf => nomatch hf) (fun hf => nomatch hf)
  · intro hf _; nomatch hf
  · intro _ hf; nomatch hf
  · simp only [evalStackCfg]; rw [encD_cons_D01, encD_nil, encN_nil, encN_pushN10]; exact hsw
  · left
    refine ⟨[(.L01, D)], [], [], rfl, rfl, ?_⟩
    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private theorem iterStack_add (a b : ℕ) (s s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (h1 : iterGuardedStack stepStack a s = some s₁)
    (h2 : iterGuardedStack stepStack b s₁ = some s₂) :
    iterGuardedStack stepStack (a + b) s = some s₂ := by
  induction a generalizing s with
  | zero =>
      cases Option.some.inj h1
      rw [Nat.zero_add]
      exact h2
  | succ k ih =>
      rw [show (k + 1) + b = (k + b) + 1 by omega]
      rw [GuardedStack.iterGuardedStack_succ] at h1 ⊢
      cases hs : stepStack s with
      | none => rw [hs] at h1; nomatch h1
      | some s' => rw [hs] at h1; exact ih s' h1

private theorem iterStack_trans_eq (a b c : ℕ) (s s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hab : a + b = c)
    (h1 : iterGuardedStack stepStack a s = some s₁)
    (h2 : iterGuardedStack stepStack b s₁ = some s₂) :
    iterGuardedStack stepStack c s = some s₂ := by
  rw [← hab]; exact iterStack_add a b s s₁ s₂ h1 h2

private def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0)], []⟩
private def s_2 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L01, 0)], [(.R1, 0), (.R10, 0)]⟩
private def s_8 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L1, 0), (.L0, 0), (.L01, 1)], [(.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_11 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L01, 2), (.L1, 0), (.L01, 0)], [(.R1, 0), (.R10, 0)]⟩
private def s_13 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [], [(.R1, 0), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_16 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L01, 4), (.L0, 0), (.L01, 0)], [(.R1, 0), (.R10, 0)]⟩
private def s_22 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0), (.L01, 0)], [(.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_28 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0)], [(.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_34 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0), (.L01, 0), (.L0, 0), (.L01, 3), (.L0, 0), (.L01, 0), (.L0, 0), (.L01, 1)], []⟩
private def s_39 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L01, 2), (.L1, 0), (.L01, 2), (.L0, 0), (.L01, 0), (.L0, 0), (.L01, 1)], [(.R1, 0), (.R10, 0)]⟩
private def s_45 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 1), (.L01, 0)], [(.R1, 1), (.R10, 0), (.R1, 1), (.R10, 0), (.R1, 0), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_51 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 0), (.L01, 0), (.L1, 0), (.L01, 0)], [(.R10, 0), (.R1, 4), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_54 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [], [(.R10, 2), (.R1, 6), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_60 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0), (.L0, 1), (.L01, 0), (.L0, 0), (.L01, 3)], [(.R1, 0), (.R10, 4), (.R1, 0), (.R10, 0)]⟩
private def s_66 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 0), (.L01, 1), (.L1, 0), (.L0, 0), (.L01, 3)], [(.R10, 0), (.R1, 1), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_72 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 0), (.L01, 3)], [(.R10, 1), (.R1, 5), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_78 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 0), (.L01, 1)], [(.R10, 0), (.R1, 3), (.R10, 0), (.R1, 5), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_84 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [], [(.R10, 0), (.R1, 7), (.R10, 0), (.R1, 5), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_90 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L01, 0), (.L0, 1), (.L01, 0), (.L0, 0), (.L01, 1)], [(.R1, 9), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_96 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 0), (.L01, 0), (.L0, 0), (.L01, 0), (.L0, 0), (.L01, 0), (.L0, 0), (.L01, 1), (.L1, 0), (.L0, 0), (.L01, 1)], [(.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_102 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L01, 0), (.L0, 0), (.L01, 1), (.L1, 0), (.L0, 0), (.L01, 0), (.L0, 0), (.L01, 1), (.L1, 0), (.L0, 0), (.L01, 1)], [(.R1, 1), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_108 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L01, 1), (.L0, 0), (.L01, 0), (.L0, 0), (.L01, 1), (.L1, 0), (.L0, 0), (.L01, 1)], [(.R1, 5), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_114 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0), (.L01, 0), (.L1, 0), (.L01, 0), (.L1, 0), (.L0, 0), (.L01, 1)], [(.R1, 3), (.R10, 0), (.R1, 5), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_120 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0), (.L01, 1), (.L1, 0), (.L0, 0), (.L01, 1)], [(.R1, 0), (.R10, 0), (.R1, 9), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_123 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 1), (.L01, 0)], [(.R10, 3), (.R1, 11), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_17 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 0), (.L01, 0)], [(.R10, 4), (.R1, 0), (.R10, 0)]⟩
private def s_124 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0), (.L01, 3), (.L1, 0), (.L01, 0)], [(.R1, 11), (.R10, 1), (.R1, 0), (.R10, 0)]⟩

private theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨1, by decide, ?_⟩
  have h1 : step target_tm (init []) = some (evalStackCfg s₀) := by
    have hr := raw_A0 default default
    rw [evalStackCfg, s₀, encD_cons_D1, encD_nil, encN_nil]; exact hr
  exact mstep_cons h1 (mstep_0 _)

private theorem hop_0_2 : iterGuardedStack stepStack 2 s₀ = some s_2 := rfl
private theorem hop_2_8 : iterGuardedStack stepStack 6 s_2 = some s_8 := rfl
private theorem hop_8_11 : iterGuardedStack stepStack 3 s_8 = some s_11 := rfl
private theorem hop_11_13 : iterGuardedStack stepStack 2 s_11 = some s_13 := rfl
private theorem hop_13_16 : iterGuardedStack stepStack 3 s_13 = some s_16 := rfl
private theorem hop_16_22 : iterGuardedStack stepStack 6 s_16 = some s_22 := rfl
private theorem hop_22_28 : iterGuardedStack stepStack 6 s_22 = some s_28 := rfl
private theorem hop_28_34 : iterGuardedStack stepStack 6 s_28 = some s_34 := rfl
private theorem hop_34_39 : iterGuardedStack stepStack 5 s_34 = some s_39 := rfl
private theorem hop_39_45 : iterGuardedStack stepStack 6 s_39 = some s_45 := rfl
private theorem hop_45_51 : iterGuardedStack stepStack 6 s_45 = some s_51 := rfl
private theorem hop_51_54 : iterGuardedStack stepStack 3 s_51 = some s_54 := rfl
private theorem hop_54_60 : iterGuardedStack stepStack 6 s_54 = some s_60 := rfl
private theorem hop_60_66 : iterGuardedStack stepStack 6 s_60 = some s_66 := rfl
private theorem hop_66_72 : iterGuardedStack stepStack 6 s_66 = some s_72 := rfl
private theorem hop_72_78 : iterGuardedStack stepStack 6 s_72 = some s_78 := rfl
private theorem hop_78_84 : iterGuardedStack stepStack 6 s_78 = some s_84 := rfl
private theorem hop_84_90 : iterGuardedStack stepStack 6 s_84 = some s_90 := rfl
private theorem hop_90_96 : iterGuardedStack stepStack 6 s_90 = some s_96 := rfl
private theorem hop_96_102 : iterGuardedStack stepStack 6 s_96 = some s_102 := rfl
private theorem hop_102_108 : iterGuardedStack stepStack 6 s_102 = some s_108 := rfl
private theorem hop_108_114 : iterGuardedStack stepStack 6 s_108 = some s_114 := rfl
private theorem hop_114_120 : iterGuardedStack stepStack 6 s_114 = some s_120 := rfl
private theorem hop_120_123 : iterGuardedStack stepStack 3 s_120 = some s_123 := rfl

private theorem orb_2 : iterGuardedStack stepStack 2 s₀ = some s_2 := hop_0_2
private theorem orb_8 : iterGuardedStack stepStack 8 s₀ = some s_8 :=
  iterStack_trans_eq 2 6 8 s₀ s_2 s_8 rfl orb_2 hop_2_8
private theorem orb_11 : iterGuardedStack stepStack 11 s₀ = some s_11 :=
  iterStack_trans_eq 8 3 11 s₀ s_8 s_11 rfl orb_8 hop_8_11
private theorem orb_13 : iterGuardedStack stepStack 13 s₀ = some s_13 :=
  iterStack_trans_eq 11 2 13 s₀ s_11 s_13 rfl orb_11 hop_11_13
private theorem orb_16 : iterGuardedStack stepStack 16 s₀ = some s_16 :=
  iterStack_trans_eq 13 3 16 s₀ s_13 s_16 rfl orb_13 hop_13_16
private theorem orb_22 : iterGuardedStack stepStack 22 s₀ = some s_22 :=
  iterStack_trans_eq 16 6 22 s₀ s_16 s_22 rfl orb_16 hop_16_22
private theorem orb_28 : iterGuardedStack stepStack 28 s₀ = some s_28 :=
  iterStack_trans_eq 22 6 28 s₀ s_22 s_28 rfl orb_22 hop_22_28
private theorem orb_34 : iterGuardedStack stepStack 34 s₀ = some s_34 :=
  iterStack_trans_eq 28 6 34 s₀ s_28 s_34 rfl orb_28 hop_28_34
private theorem orb_39 : iterGuardedStack stepStack 39 s₀ = some s_39 :=
  iterStack_trans_eq 34 5 39 s₀ s_34 s_39 rfl orb_34 hop_34_39
private theorem orb_45 : iterGuardedStack stepStack 45 s₀ = some s_45 :=
  iterStack_trans_eq 39 6 45 s₀ s_39 s_45 rfl orb_39 hop_39_45
private theorem orb_51 : iterGuardedStack stepStack 51 s₀ = some s_51 :=
  iterStack_trans_eq 45 6 51 s₀ s_45 s_51 rfl orb_45 hop_45_51
private theorem orb_54 : iterGuardedStack stepStack 54 s₀ = some s_54 :=
  iterStack_trans_eq 51 3 54 s₀ s_51 s_54 rfl orb_51 hop_51_54
private theorem orb_60 : iterGuardedStack stepStack 60 s₀ = some s_60 :=
  iterStack_trans_eq 54 6 60 s₀ s_54 s_60 rfl orb_54 hop_54_60
private theorem orb_66 : iterGuardedStack stepStack 66 s₀ = some s_66 :=
  iterStack_trans_eq 60 6 66 s₀ s_60 s_66 rfl orb_60 hop_60_66
private theorem orb_72 : iterGuardedStack stepStack 72 s₀ = some s_72 :=
  iterStack_trans_eq 66 6 72 s₀ s_66 s_72 rfl orb_66 hop_66_72
private theorem orb_78 : iterGuardedStack stepStack 78 s₀ = some s_78 :=
  iterStack_trans_eq 72 6 78 s₀ s_72 s_78 rfl orb_72 hop_72_78
private theorem orb_84 : iterGuardedStack stepStack 84 s₀ = some s_84 :=
  iterStack_trans_eq 78 6 84 s₀ s_78 s_84 rfl orb_78 hop_78_84
private theorem orb_90 : iterGuardedStack stepStack 90 s₀ = some s_90 :=
  iterStack_trans_eq 84 6 90 s₀ s_84 s_90 rfl orb_84 hop_84_90
private theorem orb_96 : iterGuardedStack stepStack 96 s₀ = some s_96 :=
  iterStack_trans_eq 90 6 96 s₀ s_90 s_96 rfl orb_90 hop_90_96
private theorem orb_102 : iterGuardedStack stepStack 102 s₀ = some s_102 :=
  iterStack_trans_eq 96 6 102 s₀ s_96 s_102 rfl orb_96 hop_96_102
private theorem orb_108 : iterGuardedStack stepStack 108 s₀ = some s_108 :=
  iterStack_trans_eq 102 6 108 s₀ s_102 s_108 rfl orb_102 hop_102_108
private theorem orb_114 : iterGuardedStack stepStack 114 s₀ = some s_114 :=
  iterStack_trans_eq 108 6 114 s₀ s_108 s_114 rfl orb_108 hop_108_114
private theorem orb_120 : iterGuardedStack stepStack 120 s₀ = some s_120 :=
  iterStack_trans_eq 114 6 120 s₀ s_114 s_120 rfl orb_114 hop_114_120
private theorem orb_123 : iterGuardedStack stepStack 123 s₀ = some s_123 :=
  iterStack_trans_eq 120 3 123 s₀ s_120 s_123 rfl orb_120 hop_120_123

private theorem orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨11, 39, s_11, s_39, by decide, by decide, by decide, orb_11, orb_39,
    by decide, by decide, by decide⟩

private theorem orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.R.length ∧
       12 ≤ guardedStackBitLen specR s_nd1.R ∧
       guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) :=
  ⟨13, 54, s_13, s_54, by decide, by decide, by decide, orb_13, orb_54,
    by decide, by decide, by decide⟩

private theorem orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨16, s_16, s_17, by decide, orb_16, rfl,
    4, [(.L0, 0), (.L01, 0)], rfl, by decide, ⟨(.L01, 4), rfl⟩⟩

private theorem orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R10, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨123, s_123, s_124, by decide, orb_123, rfl,
    3, [(.R1, 11), (.R10, 1), (.R1, 0), (.R10, 0)], rfl, by decide, ⟨(.R10, 3), rfl⟩⟩

private theorem orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mBR => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mFL => exact ⟨2, s_2, by decide, orb_2, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L01, .R10,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    nd_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_D ((evalValid_iff s).mp hv).2.1⟩,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s _ => coalesced_N s.R⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    audit_unbounded_depth,
    audit_unbounded_sweep,
    s₀, (evalValid_iff s₀).mpr ⟨rfl, rfl, rfl⟩, by decide,
    init_reaches_one_sided_word_stack_system,
    orbit_growth_witness,
    orbit_nd_growth_witness,
    orbit_word_sweep_L_witness,
    orbit_word_sweep_R_witness,
    orbit_modes_visited⟩

end BusyBeaver.M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE

