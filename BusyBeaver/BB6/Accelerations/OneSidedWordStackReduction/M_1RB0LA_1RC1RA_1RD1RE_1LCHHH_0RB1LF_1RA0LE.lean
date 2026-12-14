/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BusyBeaver.Defs
public import BusyBeaver.Bridge
import Mathlib.Tactic.Ring
public import BusyBeaver.Basic
public import BusyBeaver.Calculi.Counter
public import BusyBeaver.Stack
public import BusyBeaver.WordRunStack
public import BusyBeaver.Calculi.Compat

/-!
# Busy Beaver Machine `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

set_option maxHeartbeats 800000

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB0LA_1RC1RA_1RD1RE_1LCHHH_0RB1LF_1RA0LE

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 0 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 3, 1 => none
  | 4, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 4, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# Holdout `797:#577 / 608:#434` (`1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`) — Official One-Sided Word-Stack Reduction

Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm` (`G511` sibling):
- **3 nullary control modes (`StackMode`, `3 ≤ 6`):** `mCR` (`q = 1`), `mAL` (`q = 5`), `mBL` (`q = 0`),
  eliminating 3 raw TM states (`q ∈ {2, 3, 4}`, witness `q_elim = 2`).
- **Zero cushions (`modePfxL = []`, `modePfxR = []`).**
- **Nowhere-dense left word-stack alphabet (`3 ≤ 5`, `NoFactor [0, 0, 1]`):**
  `L1 = [1]`, `L01 = [0, 1]`, `L011 = [0, 1, 1]` (designated).
- **Dense right word-stack alphabet (`3 ≤ 5`):**
  `R0 = [0]`, `R1 = [1]`, `R01 = [0, 1]` (designated).
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** purely local window/head/tail invariants.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- ============================================================================

inductive StackMode
  | mCR
  | mAL
  | mBL
  deriving DecidableEq, Repr

inductive TokL
  | L1
  | L01
  | L011
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | R01
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL (_ : StackMode) (_ : List (TokL × WordStackCountTag)) : Bool := true

def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | .mAL, (.R1, (0, _)) :: _ :: _ => true
  | .mAL, _ => false
  | .mCR, _ => true
  | .mBL, _ => true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L1, _), (.L1, _), _ => false
  | (.L01, _), (.L01, _), _ => false
  | (.L011, _), (.L011, _), _ => false
  | (.L01, _), (.L1, _), _ => false
  | _, _, _ => true

def tailOkL (_ : TokL × WordStackCountTag) : Bool := true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R0, _), (.R0, _), _ => false
  | (.R1, _), (.R1, _), _ => false
  | (.R01, _), (.R01, _), _ => false
  | (.R0, _), (.R1, _), _ => false
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.R0, _) => false
  | _ => true

def trivialDfa : OneSidedWordStackDfa StackMode TokL TokR 0 where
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
  dfa := .leftSide trivialDfa

-- ----- Isolated `stepStack` subtree (ZERO reference to `guardSpec` helpers) -----

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, xs => (.L1, n) :: xs

def pushL011 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L011, d) :: rest => (.L011, d + n + 1) :: rest
  | n + 1, xs => (.L011, n) :: xs

def decL01 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L01, d) :: rest

def decL011 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L011, d) :: rest

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, xs => (.R1, n) :: xs

def pushR01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R01, d) :: rest => (.R01, d + n + 1) :: rest
  | n + 1, xs => (.R01, n) :: xs

def pushR0One : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | (.R01, d) :: rest => (.R0, 0) :: (.R01, d) :: rest
  | (.R1, 0) :: rest => pushR01 1 rest
  | (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest

def pushR0Many : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | _, [] => []
  | n + 1, (.R0, d) :: rest => (.R0, d + n + 1) :: rest
  | n + 1, (.R01, d) :: rest => (.R0, n) :: (.R01, d) :: rest
  | 1, (.R1, 0) :: rest => pushR01 1 rest
  | 1, (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest
  | n + 2, (.R1, 0) :: rest => (.R0, n) :: pushR01 1 rest
  | n + 2, (.R1, d + 1) :: rest => (.R0, n) :: (.R01, 0) :: (.R1, d) :: rest

def pushR10Many : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, xs => pushR1 1 (pushR01 n (pushR0One xs))

def decR0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R0, d) :: rest

def decR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R1, d) :: rest

def decR01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R01, d) :: rest

def bounceAfterR0 (L : List (TokL × ℕ)) (z : ℕ) (k : ℕ) (rs3 : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  let tail1 := pushR1 1 (decR01 k rs3)
  let afterZeros := pushR0Many z tail1
  ⟨.mAL, L, pushR10Many 1 (pushR1 1 afterZeros)⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mBL =>
      match s.L with
      | [] => some ⟨.mCR, [(.L1, 0)], s.R⟩
      | (.L1, d) :: ls => some ⟨.mBL, ls, pushR0Many (d + 1) s.R⟩
      | (.L01, d) :: ls => some ⟨.mCR, pushL1 2 (decL01 d ls), s.R⟩
      | (.L011, d) :: ls => some ⟨.mCR, pushL1 3 (decL011 d ls), s.R⟩
  | .mAL =>
      match s.L, s.R with
      | [(.L011, 3)], (.R1, 0) :: (.R01, 8) :: (.R0, d2 + 11) :: rs =>
          let tailAfter := pushR0Many d2 rs
          let pfxFrames : List (TokR × ℕ) :=
            [(.R01, 2), (.R0, 0), (.R01, 2), (.R0, 0), (.R01, 4), (.R0, 0)]
          some ⟨.mCR, [], pfxFrames ++ pushR01 9 tailAfter⟩
      | _, (.R1, 0) :: f1 :: rs2 =>
          let rAfterOpt : Option (List (TokR × ℕ)) :=
            match f1 with
            | (.R01, d1) => some ((.R1, 0) :: decR01 d1 rs2)
            | (.R0, d1) => some (decR0 d1 rs2)
            | (.R1, _) => none
          match rAfterOpt with
          | none => none
          | some rAfter =>
              match s.L with
              | [] => some ⟨.mBL, [], pushR0Many 3 rAfter⟩
              | (.L1, d) :: ls =>
                  if (d + 1) % 2 = 0 then
                    some ⟨.mAL, ls, pushR10Many ((d + 1) / 2) s.R⟩
                  else
                    some ⟨.mCR, ls, pushR0One (pushR10Many (d / 2) s.R)⟩
              | (.L01, 0) :: ls =>
                  some ⟨.mBL, pushL1 1 ls, pushR0Many 3 rAfter⟩
              | (.L01, d' + 1) :: ls =>
                  some ⟨.mCR, pushL1 2 (decL01 d' ls), pushR0Many 4 rAfter⟩
              | (.L011, 0) :: ls =>
                  some ⟨.mBL, pushL1 2 ls, pushR0Many 3 rAfter⟩
              | (.L011, d' + 1) :: ls =>
                  some ⟨.mCR, pushL1 3 (decL011 d' ls), pushR0Many 5 rAfter⟩
      | _, _ => none
  | .mCR =>
      match s.R with
      | [] => some ⟨.mAL, s.L, [(.R1, 0), (.R01, 0)]⟩
      | (.R01, d) :: rs =>
          let lMid := pushL011 1 s.L
          let lOut :=
            match d with
            | 0 => lMid
            | d' + 1 => (.L1, 2 * d' + 1) :: lMid
          match rs with
          | [] => some ⟨.mCR, lOut, []⟩
          | (.R0, 0) :: rs2 => some ⟨.mCR, lOut, rs2⟩
          | (.R0, 1) :: rs2 => some ⟨.mCR, lOut, (.R0, 0) :: rs2⟩
          | (.R0, d2' + 2) :: (.R01, k) :: rs3 =>
              some (bounceAfterR0 lOut d2' k rs3)
          | (.R0, _ + 2) :: _ => none
          | (.R1, d2) :: rs2 =>
              match d with
              | 0 => some ⟨.mAL, s.L, pushR10Many 1 (pushR1 (d2 + 1) rs2)⟩
              | d' + 1 => some ⟨.mBL, (.L1, 2 * d') :: lMid, pushR0One (decR1 d2 rs2)⟩
          | (.R01, _) :: _ => none
      | (.R0, 0) :: _ => none
      | (.R0, z' + 1) :: (.R01, k) :: rs3 =>
          some (bounceAfterR0 s.L z' k rs3)
      | (.R0, _ + 1) :: _ => none
      | (.R1, 0) :: rs =>
          let lAdd2 := pushL1 2 s.L
          match rs with
          | [] => some ⟨.mCR, lAdd2, []⟩
          | (.R0, 0) :: rs2 => some ⟨.mCR, lAdd2, rs2⟩
          | (.R0, 1) :: rs2 => some ⟨.mCR, lAdd2, (.R0, 0) :: rs2⟩
          | (.R0, d2' + 2) :: (.R01, k) :: rs3 =>
              some (bounceAfterR0 lAdd2 d2' k rs3)
          | (.R0, _ + 2) :: _ => none
          | (.R01, d2) :: rs2 =>
              some ⟨.mCR, pushL1 (2 * (d2 + 1)) s.L, pushR1 1 rs2⟩
          | (.R1, _) :: _ => none
      | (.R1, 1) :: rs =>
          some ⟨.mBL, s.L, pushR0Many 2 rs⟩
      | (.R1, d' + 2) :: rs =>
          match s.L with
          | (.L01, _) :: _ => none
          | (.L011, _) :: _ => none
          | _ => some ⟨.mBL, s.L, pushR0Many 2 ((.R1, d') :: rs)⟩

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L011 => [0, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0 => [0]
    | .R1 => [1]
    | .R01 => [0, 1]
  stride _ := 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mCR => true
  | .mAL => false
  | .mBL => false

def modePfxL (_ : StackMode) : List (Fin 2) := []
def modePfxR (_ : StackMode) : List (Fin 2) := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mCR => l {{1}}> r
  | .mAL => l <{{5}} r
  | .mBL => l <{{0}} r

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Structural Validity Mirrors & `ListBlank` / `^` Algebra
-- ============================================================================

private def headR : StackMode → List (TokR × ℕ) → Bool
  | .mAL, (.R1, 0) :: _ :: _ => true
  | .mAL, _ => false
  | .mCR, _ => true
  | .mBL, _ => true

private def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [_] => true
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L011, _) :: (.L011, _) :: _ => false
  | (.L01, _) :: (.L1, _) :: _ => false
  | _ :: f :: rest => validL (f :: rest)

private def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, _)] => true
  | [(.R01, _)] => true
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R01, _) :: (.R01, _) :: _ => false
  | (.R0, _) :: (.R1, _) :: _ => false
  | _ :: f :: rest => validR (f :: rest)

private lemma validL_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validL (f :: rest) = true → validL rest = true
  | _, [], _ => rfl
  | (.L1, _), (.L1, _) :: _, hv => by nomatch hv
  | (.L1, _), (.L01, _) :: _, hv => hv
  | (.L1, _), (.L011, _) :: _, hv => hv
  | (.L01, _), (.L01, _) :: _, hv => by nomatch hv
  | (.L01, _), (.L1, _) :: _, hv => by nomatch hv
  | (.L01, _), (.L011, _) :: _, hv => hv
  | (.L011, _), (.L011, _) :: _, hv => by nomatch hv
  | (.L011, _), (.L1, _) :: _, hv => hv
  | (.L011, _), (.L01, _) :: _, hv => hv

private lemma validR_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validR (f :: rest) = true → validR rest = true
  | _, [], _ => rfl
  | (.R0, _), (.R0, _) :: _, hv => by nomatch hv
  | (.R0, _), (.R1, _) :: _, hv => by nomatch hv
  | (.R0, _), (.R01, _) :: _, hv => hv
  | (.R1, _), (.R1, _) :: _, hv => by nomatch hv
  | (.R1, _), (.R0, _) :: _, hv => hv
  | (.R1, _), (.R01, _) :: _, hv => hv
  | (.R01, _), (.R01, _) :: _, hv => by nomatch hv
  | (.R01, _), (.R0, _) :: _, hv => hv
  | (.R01, _), (.R1, _) :: _, hv => hv

private lemma checkWinTailL_eq : ∀ xs : List (TokL × ℕ),
    (checkWordStackWindows winOkL xs && checkWordStackTail tailOkL xs) = validL xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, _), (t₂, _)] => by cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailL_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ <;> cases t₂ <;> rfl

private lemma checkWinTailR_eq : ∀ xs : List (TokR × ℕ),
    (checkWordStackWindows winOkR xs && checkWordStackTail tailOkR xs) = validR xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, _), (t₂, _)] => by cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ <;> cases t₂ <;> rfl

private lemma headOkR_eq (m : StackMode) (xs : List (TokR × ℕ)) :
    headOkR m (xs.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = headR m xs := by
  cases m with
  | mCR => rfl
  | mBL => rfl
  | mAL =>
      cases xs with
      | nil => rfl
      | cons f1 rest =>
          rcases f1 with ⟨t1, d1⟩
          cases rest with
          | nil =>
              cases t1 <;> cases d1 <;> simp [headOkR, headR, tagWordStackCount]
          | cons f2 _ =>
              cases t1 with
              | R0 => rfl
              | R01 => rfl
              | R1 =>
                  cases d1 with
                  | zero => rfl
                  | succ d1' =>
                      cases d1' with
                      | zero => rfl
                      | succ d1'' =>
                          cases d1'' with
                          | zero => rfl
                          | succ d1''' =>
                              cases d1''' <;> simp [headOkR, headR, tagWordStackCount]

private lemma evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = (headR s.mode s.R && validL s.L && validR s.R) := by
  have hL := checkWinTailL_eq s.L
  have hR := checkWinTailR_eq s.R
  have hdfa : evalOneSidedDfa trivialDfa s.mode s.L s.R = true := rfl
  have hhdR := headOkR_eq s.mode s.R
  change (true && headOkR s.mode (s.R.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) &&
    checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R &&
    checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R &&
    evalOneSidedDfa trivialDfa s.mode s.L s.R) = (headR s.mode s.R && validL s.L && validR s.R)
  rw [Bool.true_and, hhdR, hdfa, ← hL, ← hR]
  cases headR s.mode s.R <;> cases checkWordStackWindows winOkL s.L <;>
    cases checkWordStackTail tailOkL s.L <;>
    cases checkWordStackWindows winOkR s.R <;> cases checkWordStackTail tailOkR s.R <;> rfl

private lemma evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      headR s.mode s.R = true ∧ validL s.L = true ∧ validR s.R = true := by
  rw [evalOneSidedValid_eq, Bool.and_eq_true, Bool.and_eq_true, and_assoc]

-- Basic `ListBlank` and `^` algebra

private lemma head_default : (default : ListBlank (Fin 2)).head = 0 := rfl
private lemma tail_default : (default : ListBlank (Fin 2)).tail = default := rfl

private lemma default_nth (n : ℕ) : (default : ListBlank (Fin 2)).nth n = 0 := by
  induction n with
  | zero => rw [ListBlank.nth_zero, head_default]
  | succ _ ih => rw [ListBlank.nth_succ, tail_default]; exact ih

private lemma zero_cons_default :
    (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
  ext n; cases n <;> rfl

private lemma list_pow_zero (w : List (Fin 2)) : w ^ 0 = [] := rfl
private lemma list_pow_succ_left (w : List (Fin 2)) (n : ℕ) : w ^ (n + 1) = w ++ w ^ n := rfl

private lemma list_pow_add (w : List (Fin 2)) (a b : ℕ) : w ^ (a + b) = w ^ a ++ w ^ b := by
  induction a with
  | zero => simp [list_pow_zero]
  | succ a ih => simp [Nat.succ_add, list_pow_succ_left, ih, List.append_assoc]

private lemma list_pow_length (w : List (Fin 2)) (n : ℕ) : (w ^ n).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero]
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      change x >> ((xs ++ b) +> t) = x >> (xs +> (b +> t))
      rw [ih]

private lemma lb_pow_0_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_1_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_01_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_10_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_011_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl

private lemma lb_cons_inj {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ := by
  have h1 := congrArg ListBlank.head h
  have h2 := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private lemma encL_nil : encGuardedHalf specL [] = default := rfl
private lemma encR_nil : encGuardedHalf specR [] = default := rfl

private lemma encL_cons_L1 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encL_cons_L01 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: xs) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encL_cons_L011 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L011, d) :: xs) = (([0, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0, 1, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encR_cons_R0 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: xs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encR_cons_R1 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encR_cons_R01 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R01, d) :: xs) = (([0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma blL_L1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blL_L01 (d : ℕ) : guardedFrameBitLen specL (.L01, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega
private lemma blL_L011 (d : ℕ) : guardedFrameBitLen specL (.L011, d) = 3 * (d + 1) := by
  change 3 * (1 * d + 1) = 3 * (d + 1); omega
private lemma blR_R0 (d : ℕ) : guardedFrameBitLen specR (.R0, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blR_R1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blR_R01 (d : ℕ) : guardedFrameBitLen specR (.R01, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega

private lemma bitLen_append {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (a b : List (Tok × ℕ)) :
    guardedStackBitLen spec (a ++ b) = guardedStackBitLen spec a + guardedStackBitLen spec b := by
  induction a with
  | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | cons x xs ih => simp [guardedStackBitLen_nil, guardedStackBitLen_cons, ih, Nat.add_assoc]

-- ============================================================================
-- Section 4: Frame Hygiene, Anti-Cofactoring (`NoAdjNonPrimRawNonComm`),
--            and `GuardedCoalescedWord`
-- ============================================================================

private lemma merged_L : ∀ {xs : List (TokL × ℕ)}, validL xs = true → GuardedMergedFrames specL xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_L (validL_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma merged_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → GuardedMergedFrames specR xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_R (validR_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma noAdjStride0_L : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_L (f :: rest)⟩

private lemma noAdjStride0_R : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_R (f :: rest)⟩

private lemma noTripleCommute_L : ∀ {xs : List (TokL × ℕ)}, validL xs = true → NoTripleCommute specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_L (validL_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | L1 =>
          cases t₂ with
          | L1 => nomatch hv
          | L01 => exact absurd h12 (by decide)
          | L011 => exact absurd h12 (by decide)
      | L01 =>
          cases t₂ with
          | L1 => nomatch hv
          | L01 => nomatch hv
          | L011 => exact absurd h12 (by decide)
      | L011 =>
          cases t₂ with
          | L1 => exact absurd h12 (by decide)
          | L01 => exact absurd h12 (by decide)
          | L011 => nomatch hv

private lemma noTripleCommute_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → NoTripleCommute specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_R (validR_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | R0 =>
          cases t₂ with
          | R0 => nomatch hv
          | R1 => nomatch hv
          | R01 => exact absurd h12 (by decide)
      | R1 =>
          cases t₂ with
          | R0 => exact absurd h12 (by decide)
          | R1 => nomatch hv
          | R01 => exact absurd h12 (by decide)
      | R01 =>
          cases t₂ with
          | R0 => exact absurd h12 (by decide)
          | R1 => exact absurd h12 (by decide)
          | R01 => nomatch hv

private lemma no3Distinct_L : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_L ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma no3Distinct_R : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_R ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma anchored_L : ∀ xs : List (TokL × ℕ), GuardedAnchoredFrames specL xs
  | [] => trivial
  | [(t, _)] => by
      cases t with
      | L1 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | L01 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | L011 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest => anchored_L (f :: rest)

private lemma anchored_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → GuardedAnchoredFrames specR xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | R0 => nomatch hv
      | R1 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | R01 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => anchored_R (xs := f :: rest) (validR_tail hv)

-- Cyclic-shift contradiction helpers for `NoAdjNonPrimRawNonComm`

private lemma getElem_pow_bit (b : Fin 2) (n i : ℕ) (hi : i < n) :
    (([b] : List (Fin 2)) ^ n)[i]? = some b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by omega)

private lemma getElem_pow01 (n i : ℕ) (hi : i < 2 * n) :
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

private lemma getElem_pow011 (n i : ℕ) (hi : i < 3 * n) :
    (([0, 1, 1] : List (Fin 2)) ^ n)[i]? = some (if i % 3 = 0 then (0 : Fin 2) else 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | i + 3 =>
          change (([0, 1, 1] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 3) % 3 = i % 3 by omega]

private lemma rot_getElem {u : List (Fin 2)} {p i : ℕ}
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

private lemma not_pp_of_shift {w : List (Fin 2)}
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

private lemma not_pp_of_rot {u v : List (Fin 2)} (k : ℕ) (hk : k ≤ u.length)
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

private lemma rot_append_swap (a b : List (Fin 2)) :
    b ++ a = (a ++ b).drop a.length ++ (a ++ b).take a.length := by
  rw [List.drop_append_of_le_length (Nat.le_refl _),
    List.take_append_of_le_length (Nat.le_refl _),
    List.drop_length, List.nil_append, List.take_length]

private lemma not_pp_of_bitflip {u : List (Fin 2)}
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

private lemma map_bitflip_pow (w : List (Fin 2)) (n : ℕ) :
    (w ^ n).map (fun b : Fin 2 => 1 - b) = (w.map (fun b : Fin 2 => 1 - b)) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [list_pow_succ_left, list_pow_succ_left, List.map_append, ih]

private lemma not_pp_01_1 (a b : ℕ) :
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
      have h_u2 : u[u.length - 2]? = some 1 := by rw [hget (u.length - 2) (by omega), if_neg (by omega)]
      have hr3 := rot_getElem hp (i := u.length - 2) (by omega) hrot
      rw [h_u2, show (u.length - 2 + p) % u.length = p - 2 by
        have : u.length - 2 + p = (p - 2) + u.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
        hget (p - 2) (by omega), if_pos (by omega)] at hr3
      have hp2e : (p - 2) % 2 = 0 := by omega
      rw [if_pos hp2e] at hr3; nomatch hr3
  · rw [if_neg h2] at hp_zero; nomatch hp_zero

private lemma not_pp_1_0 (a b : ℕ) :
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

private lemma not_pp_1_01 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_01_1 b a)

private lemma not_pp_10_1 (a b : ℕ) :
    gsIsProperPower (([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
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
    | succ b ih => rw [list_pow_succ_left, List.append_assoc, ih]
  rw [List.append_assoc _ _ [(1 : Fin 2)], h1s]
  simp [List.append_assoc]

private lemma not_pp_01_0 (a b : ℕ) :
    gsIsProperPower (([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_bitflip ?_
  rw [List.map_append, map_bitflip_pow, map_bitflip_pow]
  exact not_pp_10_1 a b

private lemma not_pp_0_01 (a b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_01_0 b a)

private lemma not_pp_011_1 (a b : ℕ) :
    gsIsProperPower (([0, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([0, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 3 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 3 * (a + 1) then (if i % 3 = 0 then (0 : Fin 2) else 1) else 1) := by
    intro i hi
    by_cases hlt : i < 3 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 3; omega),
        getElem_pow011 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 3 ≤ i; omega),
        list_pow_length, getElem_pow_bit 1 (b + 1) _ (by change i - (a + 1) * 3 < b + 1; omega), if_neg hlt]
  have h0 : u[0]? = some 0 := by rw [hget 0 (by omega)]; rfl
  have hp_zero : u[p]? = some 0 := by
    have hr := rot_getElem hp (i := 0) (by omega) hrot
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp] at hr; rw [← hr, h0]
  rw [hget p hp] at hp_zero
  by_cases h3 : p < 3 * (a + 1)
  · rw [if_pos h3] at hp_zero
    have hp_mod3 : p % 3 = 0 := by
      by_cases hm : p % 3 = 0
      · exact hm
      · rw [if_neg hm] at hp_zero; nomatch hp_zero
    have hlast_zero : u[3 * (a + 1) - 3]? = some 0 := by
      rw [hget (3 * (a + 1) - 3) (by omega), if_pos (by omega)]
      have : (3 * (a + 1) - 3) % 3 = 0 := by omega
      rw [if_pos this]
    have hr2 := rot_getElem hp (i := 3 * (a + 1) - 3) (by omega) hrot
    rw [hlast_zero] at hr2
    by_cases hwrap : 3 * (a + 1) - 3 + p < u.length
    · rw [Nat.mod_eq_of_lt hwrap, hget _ hwrap, if_neg (by omega)] at hr2; nomatch hr2
    · have h3dvd : 3 ∣ u.length := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp_mod3) hdvd
      have h_u3 : u[u.length - 3]? = some 1 := by rw [hget (u.length - 3) (by omega), if_neg (by omega)]
      have hr3 := rot_getElem hp (i := u.length - 3) (by omega) hrot
      rw [h_u3, show (u.length - 3 + p) % u.length = p - 3 by
        have : u.length - 3 + p = (p - 3) + u.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
        hget (p - 3) (by omega), if_pos (by omega)] at hr3
      have hp3m : (p - 3) % 3 = 0 := by omega
      rw [if_pos hp3m] at hr3; nomatch hr3
  · rw [if_neg h3] at hp_zero; nomatch hp_zero

private lemma not_pp_1_011 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_011_1 b a)

private lemma not_pp_011_01 (a b : ℕ) :
    gsIsProperPower (([0, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([0, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 3 * (a + 1) + 2 * (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 3 * (a + 1) then (if i % 3 = 0 then (0 : Fin 2) else 1)
            else (if (i - 3 * (a + 1)) % 2 = 0 then (0 : Fin 2) else 1)) := by
    intro i hi
    by_cases hlt : i < 3 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 3; omega),
        getElem_pow011 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 3 ≤ i; omega),
        list_pow_length]; change ([0, 1] ^ (b + 1))[i - (a + 1) * 3]? = _; rw [show i - (a + 1) * 3 = i - 3 * (a + 1) by omega,
        getElem_pow01 (b + 1) _ (by omega), if_neg hlt]
  have h0 : u[0]? = some 0 := by rw [hget 0 (by omega)]; rfl
  have h2 : u[2]? = some 1 := by rw [hget 2 (by omega)]; rfl
  have hp_zero : u[p]? = some 0 := by
    have hr := rot_getElem hp (i := 0) (by omega) hrot
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp] at hr; rw [← hr, h0]
  have hp2_one : u[(2 + p) % u.length]? = some 1 := by
    have hr := rot_getElem hp (i := 2) (by omega) hrot
    rw [← hr, h2]
  by_cases h3 : p < 3 * (a + 1)
  · rw [hget p hp, if_pos h3] at hp_zero
    have hp_mod3 : p % 3 = 0 := by
      by_cases hm : p % 3 = 0
      · exact hm
      · rw [if_neg hm] at hp_zero; nomatch hp_zero
    -- Look at `u[u.length - 2]? = some 0` mapping to `u[p - 2]? = some 1`!
    have hlast0 : u[u.length - 2]? = some 0 := by
      rw [hget (u.length - 2) (by omega), if_neg (by omega)]
      have he : (u.length - 2 - 3 * (a + 1)) % 2 = 0 := by omega
      rw [if_pos he]
    have hr_last := rot_getElem hp (i := u.length - 2) (by omega) hrot
    rw [hlast0, show (u.length - 2 + p) % u.length = p - 2 by
      have : u.length - 2 + p = (p - 2) + u.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
      hget (p - 2) (by omega), if_pos (by omega)] at hr_last
    have hpm2 : (p - 2) % 3 ≠ 0 := by omega
    rw [if_neg hpm2] at hr_last; nomatch hr_last
  · -- `p ≥ 3 * (a + 1)`: `u[p] = 0` forces `(p - 3*(a+1)) % 2 = 0`, so `(2 + p) % u.length` has `0`!
    rw [hget p hp, if_neg h3] at hp_zero
    have hp_even : (p - 3 * (a + 1)) % 2 = 0 := by
      by_cases he : (p - 3 * (a + 1)) % 2 = 0
      · exact he
      · rw [if_neg he] at hp_zero; nomatch hp_zero
    by_cases hwrap : 2 + p < u.length
    · rw [Nat.mod_eq_of_lt hwrap, hget (2 + p) hwrap, if_neg (by omega)] at hp2_one
      have he2 : (2 + p - 3 * (a + 1)) % 2 = 0 := by omega
      rw [if_pos he2] at hp2_one; nomatch hp2_one
    · have heq0 : (2 + p) % u.length = 0 := by
        have : 2 + p = u.length := by omega
        rw [this, Nat.mod_self]
      rw [heq0, h0] at hp2_one; nomatch hp2_one

private lemma not_pp_01_011 (a b : ℕ) :
    gsIsProperPower (([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0, 1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_011_01 b a)

private lemma noAdjNonPrim_L : ∀ {xs : List (TokL × ℕ)}, validL xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.L1, _) :: (.L1, _) :: _, hv => by nomatch hv
  | (.L01, _) :: (.L01, _) :: _, hv => by nomatch hv
  | (.L011, _) :: (.L011, _) :: _, hv => by nomatch hv
  | (.L01, _) :: (.L1, _) :: _, hv => by nomatch hv
  | (.L1, a) :: (.L01, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .L01 ^ (specL.stride .L01 * b + specL.offset .L01) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_01 a b hp
  | (.L1, a) :: (.L011, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .L011 ^ (specL.stride .L011 * b + specL.offset .L011) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_011 a b hp
  | (.L011, a) :: (.L1, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .L011 ^ (specL.stride .L011 * a + specL.offset .L011) ++
          specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
          ([0, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_011_1 a b hp
  | (.L01, a) :: (.L011, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .L01 ^ (specL.stride .L01 * a + specL.offset .L01) ++
          specL.word .L011 ^ (specL.stride .L011 * b + specL.offset .L011) =
          ([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_01_011 a b hp
  | (.L011, a) :: (.L01, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .L011 ^ (specL.stride .L011 * a + specL.offset .L011) ++
          specL.word .L01 ^ (specL.stride .L01 * b + specL.offset .L01) =
          ([0, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_011_01 a b hp

private lemma noAdjNonPrim_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.R0, _) :: (.R0, _) :: _, hv => by nomatch hv
  | (.R0, _) :: (.R1, _) :: _, hv => by nomatch hv
  | (.R1, _) :: (.R1, _) :: _, hv => by nomatch hv
  | (.R01, _) :: (.R01, _) :: _, hv => by nomatch hv
  | (.R0, a) :: (.R01, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .R0 ^ (specR.stride .R0 * a + specR.offset .R0) ++
          specR.word .R01 ^ (specR.stride .R01 * b + specR.offset .R01) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_01 a b hp
  | (.R1, a) :: (.R0, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .R0 ^ (specR.stride .R0 * b + specR.offset .R0) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_0 a b hp
  | (.R1, a) :: (.R01, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .R01 ^ (specR.stride .R01 * b + specR.offset .R01) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_01 a b hp
  | (.R01, a) :: (.R0, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .R01 ^ (specR.stride .R01 * a + specR.offset .R01) ++
          specR.word .R0 ^ (specR.stride .R0 * b + specR.offset .R0) =
          ([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_01_0 a b hp
  | (.R01, a) :: (.R1, b) :: _, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .R01 ^ (specR.stride .R01 * a + specR.offset .R01) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_01_1 a b hp

-- `takeNonTwPrefix` & `GuardedCoalescedWord` on both sides

private lemma takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by
  cases xs <;> rfl

private lemma takeNonTw_L011 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L011 ((.L011, d) :: rest) (f + 1) = [] := by
  change (if specL.word .L011 ≠ specL.word .L011 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma takeNonTw_L1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L011 ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L011 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L011 ((.L1, d) :: rest) (f + 1) =
      if specL.word .L1 ≠ specL.word .L011 then
        ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
          takeNonTwPrefix specL .L011 rest
            (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L1 ≠ specL.word .L011), he]; rfl

private lemma takeNonTw_L01 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L011 ((.L01, d) :: rest) (f + 1) =
      ((([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L011 rest
          (f + 1 - ((([0, 1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L01 * d + specL.offset .L01 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L011 ((.L01, d) :: rest) (f + 1) =
      if specL.word .L01 ≠ specL.word .L011 then
        ((specL.word .L01 ^ (specL.stride .L01 * d + specL.offset .L01)).take (f + 1)) ++
          takeNonTwPrefix specL .L011 rest
            (f + 1 - ((specL.word .L01 ^ (specL.stride .L01 * d + specL.offset .L01)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L01 ≠ specL.word .L011), he]; rfl

private lemma takeNonTw_R01 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R01 ((.R01, d) :: rest) (f + 1) = [] := by
  change (if specR.word .R01 ≠ specR.word .R01 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma takeNonTw_R1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R01 ((.R1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R01 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R1 * d + specR.offset .R1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R01 ((.R1, d) :: rest) (f + 1) =
      if specR.word .R1 ≠ specR.word .R01 then
        ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)) ++
          takeNonTwPrefix specR .R01 rest
            (f + 1 - ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R1 ≠ specR.word .R01), he]; rfl

private lemma takeNonTw_R0 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R01 ((.R0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .R01 rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R0 * d + specR.offset .R0 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .R01 ((.R0, d) :: rest) (f + 1) =
      if specR.word .R0 ≠ specR.word .R01 then
        ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)) ++
          takeNonTwPrefix specR .R01 rest
            (f + 1 - ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R0 ≠ specR.word .R01), he]; rfl

-- Left side coalescing (`No011`: `1^k (01)^m` never contains `[0, 1, 1]`)
private def No011 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 1 ∧ xs[i + 2]? = some 1)

private lemma no011_nil : No011 [] :=
  fun i ⟨h, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private lemma no011_take {xs : List (Fin 2)} (h : No011 xs) (n : ℕ) : No011 (xs.take n) := by
  intro i ⟨h0, h1, h2⟩
  by_cases hi : i + 2 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0
    rw [List.getElem?_take_of_lt (by omega)] at h1
    rw [List.getElem?_take_of_lt hi] at h2
    exact h i ⟨h0, h1, h2⟩
  · have hnone : (xs.take n)[i + 2]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h2; nomatch h2

private lemma no011_pow01 (n : ℕ) : No011 (([0, 1] : List (Fin 2)) ^ n) := by
  intro i ⟨h0, _, h2⟩
  by_cases hlt2 : i + 2 < 2 * n
  · rw [getElem_pow01 n i (by omega)] at h0
    rw [getElem_pow01 n (i + 2) hlt2] at h2
    by_cases he : i % 2 = 0
    · have he2 : (i + 2) % 2 = 0 := by omega
      rw [if_pos he2] at h2; nomatch h2
    · rw [if_neg he] at h0; nomatch h0
  · rw [List.getElem?_eq_none (by rw [list_pow_length]; change n * 2 ≤ i + 2; omega)] at h2
    nomatch h2

private lemma no011_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No011 xs) :
    No011 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1, h2⟩
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 1 n i hlt] at h0; nomatch h0
  · rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i; omega), list_pow_length] at h0
    rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i + 1; omega), list_pow_length] at h1
    rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i + 2; omega), list_pow_length] at h2
    change xs[i - n * 1]? = some 0 at h0
    change xs[i + 1 - n * 1]? = some 1 at h1
    change xs[i + 2 - n * 1]? = some 1 at h2
    have e0 : i - n * 1 = i - n := by omega
    have e1 : i + 1 - n * 1 = (i - n) + 1 := by omega
    have e2 : i + 2 - n * 1 = (i - n) + 2 := by omega
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    exact h (i - n) ⟨h0, h1, h2⟩

private lemma takeNonTw_L_no011 : ∀ (xs : List (TokL × ℕ)) (fuel : ℕ),
    validL xs = true → No011 (takeNonTwPrefix specL .L011 xs fuel)
  | [], f, _ => by cases f <;> exact no011_nil
  | _ :: _, 0, _ => no011_nil
  | (.L011, _) :: _, _ + 1, _ => by rw [takeNonTw_L011]; exact no011_nil
  | (.L01, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L01]
      have hnil : ∀ m, takeNonTwPrefix specL .L011 rest m = [] := by
        intro m
        cases rest with
        | nil => cases m <;> rfl
        | cons g rest2 =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | L01 => nomatch hv
            | L1 => nomatch hv
            | L011 =>
                cases m with
                | zero => exact takeNonTw_zero _ _ _
                | succ _ => exact takeNonTw_L011 _ _ _
      rw [hnil, List.append_nil]
      exact no011_take (no011_pow01 (d + 1)) (f + 1)
  | (.L1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_L1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 1) = 0; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        exact no011_take (by simpa using no011_pow1 (d + 1) no011_nil) (f + 1)
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 1 ≤ f + 1; omega)
        rw [htk]
        have hdec : f + 1 - (([1] : List (Fin 2)) ^ (d + 1)).length < f + 1 := by
          rw [list_pow_length]; change f + 1 - (d + 1) * 1 < f + 1; omega
        exact no011_pow1 (d + 1) (takeNonTw_L_no011 rest _ (validL_tail hv))
termination_by _ fuel _ => fuel

private lemma coalesced_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → GuardedCoalescedWord specL .L011 xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_L (validL_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_L_no011 (f :: rest) (3 * (specL.word .L011).length) hv
      have hpow : (specL.word .L011 ^ 2) = [(0 : Fin 2), 1, 1, 0, 1, 1] := rfl
      have get_eq : ∀ k, k < 3 →
          (takeNonTwPrefix specL .L011 (f :: rest) (3 * (specL.word .L011).length))[p.length + k]? =
            ([(0 : Fin 2), 1, 1, 0, 1, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 6; omega)] at hq
        exact hq.symm
      exact hno p.length ⟨get_eq 0 (by omega), get_eq 1 (by omega), get_eq 2 (by omega)⟩

-- Right side coalescing (`No01`: `1^k 0^m` never contains `[0, 1]`)
private def No01 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 1)

private lemma no01_nil : No01 [] :=
  fun i ⟨h, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private lemma no01_take {xs : List (Fin 2)} (h : No01 xs) (n : ℕ) : No01 (xs.take n) := by
  intro i ⟨h0, h1⟩
  by_cases hi : i + 1 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0
    rw [List.getElem?_take_of_lt hi] at h1
    exact h i ⟨h0, h1⟩
  · have hnone : (xs.take n)[i + 1]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h1; nomatch h1

private lemma no01_pow0 (n : ℕ) : No01 (([0] : List (Fin 2)) ^ n) := by
  intro i ⟨_, h1⟩
  by_cases hlt : i + 1 < n
  · rw [getElem_pow_bit 0 n (i + 1) hlt] at h1; nomatch h1
  · rw [List.getElem?_eq_none (by rw [list_pow_length]; change n * 1 ≤ i + 1; omega)] at h1; nomatch h1

private lemma no01_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No01 xs) :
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

private lemma takeNonTw_R_no01 : ∀ (xs : List (TokR × ℕ)) (fuel : ℕ),
    validR xs = true → No01 (takeNonTwPrefix specR .R01 xs fuel)
  | [], f, _ => by cases f <;> exact no01_nil
  | _ :: _, 0, _ => no01_nil
  | (.R01, _) :: _, _ + 1, _ => by rw [takeNonTw_R01]; exact no01_nil
  | (.R0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R0]
      cases rest with
      | nil => nomatch hv
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R0 => nomatch hv
          | R1 => nomatch hv
          | R01 =>
              have hnil : ∀ m, takeNonTwPrefix specR .R01 ((.R01, dg) :: rest2) m = [] := by
                intro m; cases m with
                | zero => exact takeNonTw_zero _ _ _
                | succ _ => exact takeNonTw_R01 _ _ _
              rw [hnil, List.append_nil]
              exact no01_take (no01_pow0 (d + 1)) (f + 1)
  | (.R1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_R1]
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
        exact no01_pow1 (d + 1) (takeNonTw_R_no01 rest _ (validR_tail hv))
termination_by _ fuel _ => fuel

private lemma coalesced_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → GuardedCoalescedWord specR .R01 xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_R (validR_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_R_no01 (f :: rest) (3 * (specR.word .R01).length) hv
      have hpow : (specR.word .R01 ^ 2) = [(0 : Fin 2), 1, 0, 1] := rfl
      have get_eq : ∀ k, k < 2 →
          (takeNonTwPrefix specR .R01 (f :: rest) (3 * (specR.word .R01).length))[p.length + k]? =
            ([(0 : Fin 2), 1, 0, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 4; omega)] at hq
        exact hq.symm
      exact hno p.length ⟨get_eq 0 (by omega), get_eq 1 (by omega)⟩

-- ============================================================================
-- Section 5: Global Injectivity (`evalStackCfg_inj`) & Nowhere-Density (`NoFactor [0, 0, 1]`)
-- ============================================================================

private def notHeadL (t : TokL) : List (TokL × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private def notHeadR (t : TokR) : List (TokR × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private lemma encL_head_one_of_L1 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L1, d) :: xs)).head = 1 := by
  rw [encL_cons_L1, lb_pow_1_succ, ListBlank.head_cons]
private lemma encL_head_zero_of_L01 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L01, d) :: xs)).head = 0 := by
  rw [encL_cons_L01, lb_pow_01_succ, ListBlank.head_cons]
private lemma encL_head_zero_of_L011 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L011, d) :: xs)).head = 0 := by
  rw [encL_cons_L011, lb_pow_011_succ, ListBlank.head_cons]

private lemma encL_ne_default_of_cons (f : TokL × ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (f :: xs) ≠ default := by
  rcases f with ⟨t, d⟩
  cases t with
  | L1 =>
      intro heq; rw [encL_cons_L1, lb_pow_1_succ] at heq
      have h0 := congrArg ListBlank.head heq
      rw [ListBlank.head_cons, head_default] at h0; nomatch h0
  | L01 =>
      intro heq; rw [encL_cons_L01, lb_pow_01_succ] at heq
      have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at h1; nomatch h1
  | L011 =>
      intro heq; rw [encL_cons_L011, lb_pow_011_succ] at heq
      have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at h1; nomatch h1

private lemma encL_L01_bit2_zero {d : ℕ} {xs : List (TokL × ℕ)}
    (hv : validL ((.L01, d) :: xs) = true) :
    (encGuardedHalf specL ((.L01, d) :: xs)).tail.tail.head = 0 := by
  rw [encL_cons_L01, lb_pow_01_succ, ListBlank.tail_cons, ListBlank.tail_cons]
  cases d with
  | zero =>
      cases xs with
      | nil => exact head_default
      | cons g rest =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | L01 => nomatch hv
          | L1 => nomatch hv
          | L011 => exact encL_head_zero_of_L011 _ _
  | succ _ => rw [lb_pow_01_succ, ListBlank.head_cons]

private lemma encL_L011_bit2_one (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L011, d) :: xs)).tail.tail.head = 1 := by
  rw [encL_cons_L011, lb_pow_011_succ, ListBlank.tail_cons, ListBlank.tail_cons, ListBlank.head_cons]

private lemma encL_L01_vs_L011_absurd {d₁ d₂ : ℕ} {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validL ((.L01, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specL ((.L01, d₁) :: xs₁) = encGuardedHalf specL ((.L011, d₂) :: xs₂)) :
    False := by
  have hb := congrArg (fun t : ListBlank (Fin 2) => t.tail.tail.head) heq
  rw [encL_L01_bit2_zero hv1, encL_L011_bit2_one] at hb; nomatch hb

private lemma encL_L1_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (h1 : notHeadL .L1 xs₁) (h2 : notHeadL .L1 xs₂)
    (heq : encGuardedHalf specL ((.L1, d₁) :: xs₁) = encGuardedHalf specL ((.L1, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L1, encL_cons_L1] at heq
          change (1 : Fin 2) >> encGuardedHalf specL xs₁ = (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encL_cons_L1, encL_cons_L1] at heq
          change (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases xs₁ with
          | nil => rw [encL_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | L1 => exact False.elim (h1 rfl)
              | L01 => rw [encL_head_zero_of_L01] at hhd; nomatch hhd
              | L011 => rw [encL_head_zero_of_L011] at hhd; nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L1, encL_cons_L1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases xs₂ with
          | nil => rw [encL_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | L1 => exact False.elim (h2 rfl)
              | L01 => rw [encL_head_zero_of_L01] at hhd; nomatch hhd
              | L011 => rw [encL_head_zero_of_L011] at hhd; nomatch hhd
      | succ d₂' =>
          rw [encL_cons_L1, encL_cons_L1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encL_cons_L1, ← encL_cons_L1] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encL_L01_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validL ((.L01, d₁) :: xs₁) = true) (hv2 : validL ((.L01, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specL ((.L01, d₁) :: xs₁) = encGuardedHalf specL ((.L01, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  have hnot : ∀ {xs : List (TokL × ℕ)} {d' : ℕ} {ys : List (TokL × ℕ)},
      validL ((.L01, 0) :: xs) = true → validL ((.L01, d') :: ys) = true →
      encGuardedHalf specL xs = encGuardedHalf specL ((.L01, d') :: ys) → False := by
    intro xs d' ys hvx hvy h
    cases xs with
    | nil => exact encL_ne_default_of_cons _ _ h.symm
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | L01 => nomatch hvx
        | L1 => nomatch hvx
        | L011 => exact encL_L01_vs_L011_absurd hvy h.symm
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L01, encL_cons_L01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj heq).2).2⟩
      | succ d₂' =>
          rw [encL_cons_L01, encL_cons_L01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encL_cons_L01] at htail
          have hv2' : validL ((.L01, d₂') :: xs₂) = true := by
            cases xs₂ with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv2
          exact False.elim (hnot hv1 hv2' htail)
  | succ d₁' ih =>
      have hv1' : validL ((.L01, d₁') :: xs₁) = true := by
        cases xs₁ with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv1
      cases d₂ with
      | zero =>
          rw [encL_cons_L01, encL_cons_L01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encL_cons_L01] at htail
          exact False.elim (hnot hv2 hv1' htail.symm)
      | succ d₂' =>
          have hv2' : validL ((.L01, d₂') :: xs₂) = true := by
            cases xs₂ with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv2
          rw [encL_cons_L01, encL_cons_L01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encL_cons_L01, ← encL_cons_L01] at htail
          have ⟨hd, hr⟩ := ih d₂' hv1' hv2' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encL_L011_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (h1 : notHeadL .L011 xs₁) (h2 : notHeadL .L011 xs₂)
    (hv1 : validL xs₁ = true) (hv2 : validL xs₂ = true)
    (heq : encGuardedHalf specL ((.L011, d₁) :: xs₁) = encGuardedHalf specL ((.L011, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  have hnot011 : ∀ {xs : List (TokL × ℕ)} {d' : ℕ} {ys : List (TokL × ℕ)},
      validL xs = true → notHeadL .L011 xs →
      encGuardedHalf specL xs = encGuardedHalf specL ((.L011, d') :: ys) → False := by
    intro xs d' ys hv hnt h
    cases xs with
    | nil => exact encL_ne_default_of_cons _ _ h.symm
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | L011 => exact False.elim (hnt rfl)
        | L1 =>
            have h0 := congrArg ListBlank.head h
            rw [encL_head_one_of_L1, encL_head_zero_of_L011] at h0; nomatch h0
        | L01 => exact encL_L01_vs_L011_absurd hv h
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L011, encL_cons_L011] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2⟩
      | succ d₂' =>
          rw [encL_cons_L011, encL_cons_L011] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
          rw [← encL_cons_L011] at htail
          exact False.elim (hnot011 hv1 h1 htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encL_cons_L011, encL_cons_L011] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
          rw [← encL_cons_L011] at htail
          exact False.elim (hnot011 hv2 h2 htail.symm)
      | succ d₂' =>
          rw [encL_cons_L011, encL_cons_L011] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
          rw [← encL_cons_L011, ← encL_cons_L011] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encL_inj : ∀ {xs₁ xs₂ : List (TokL × ℕ)},
    validL xs₁ = true → validL xs₂ = true →
    encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, _, heq => absurd heq.symm (encL_ne_default_of_cons f _)
  | f :: _, [], _, _, heq => absurd heq (encL_ne_default_of_cons f _)
  | (.L1, _) :: _, (.L01, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encL_head_one_of_L1, encL_head_zero_of_L01] at h; nomatch h
  | (.L1, _) :: _, (.L011, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encL_head_one_of_L1, encL_head_zero_of_L011] at h; nomatch h
  | (.L01, _) :: _, (.L1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encL_head_zero_of_L01, encL_head_one_of_L1] at h; nomatch h
  | (.L011, _) :: _, (.L1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encL_head_zero_of_L011, encL_head_one_of_L1] at h; nomatch h
  | (.L01, _) :: _, (.L011, _) :: _, hv1, _, heq => False.elim (encL_L01_vs_L011_absurd hv1 heq)
  | (.L011, _) :: _, (.L01, _) :: _, _, hv2, heq => False.elim (encL_L01_vs_L011_absurd hv2 heq.symm)
  | (.L1, d₁) :: rest₁, (.L1, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadL .L1 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => nomatch hv1 | L01 => exact fun h => nomatch h | L011 => exact fun h => nomatch h
      have h2 : notHeadL .L1 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => nomatch hv2 | L01 => exact fun h => nomatch h | L011 => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encL_L1_cancel d₁ d₂ h1 h2 heq
      rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]
  | (.L01, d₁) :: rest₁, (.L01, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encL_L01_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]
  | (.L011, d₁) :: rest₁, (.L011, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadL .L011 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => exact fun h => nomatch h | L01 => exact fun h => nomatch h | L011 => nomatch hv1
      have h2 : notHeadL .L011 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => exact fun h => nomatch h | L01 => exact fun h => nomatch h | L011 => nomatch hv2
      have ⟨hd, hr⟩ := encL_L011_cancel d₁ d₂ h1 h2 (validL_tail hv1) (validL_tail hv2) heq
      rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]

-- Right side injectivity (`R0 = [0]`, `R1 = [1]`, `R01 = [0, 1]`)

private lemma encR_head_zero_of_R0 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R0, d) :: xs)).head = 0 := by
  rw [encR_cons_R0, lb_pow_0_succ, ListBlank.head_cons]
private lemma encR_head_one_of_R1 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R1, d) :: xs)).head = 1 := by
  rw [encR_cons_R1, lb_pow_1_succ, ListBlank.head_cons]
private lemma encR_head_zero_of_R01 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R01, d) :: xs)).head = 0 := by
  rw [encR_cons_R01, lb_pow_01_succ, ListBlank.head_cons]

private lemma encR_ne_default_of_valid_cons : ∀ {f : TokR × ℕ} {xs : List (TokR × ℕ)},
    validR (f :: xs) = true → encGuardedHalf specR (f :: xs) ≠ default
  | (.R1, d), xs, _ => by
      intro heq
      rw [encR_cons_R1, lb_pow_1_succ] at heq
      have h0 := congrArg ListBlank.head heq
      rw [ListBlank.head_cons, head_default] at h0; nomatch h0
  | (.R01, d), xs, _ => by
      intro heq
      rw [encR_cons_R01, lb_pow_01_succ] at heq
      have h1 := congrArg (fun t : ListBlank (Fin 2) => t.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at h1; nomatch h1
  | (.R0, d), [], hv => by nomatch hv
  | (.R0, d), f₂ :: rest, hv => by
      intro heq
      rw [encR_cons_R0] at heq
      have hstrip : ∀ (k : ℕ) (t : ListBlank (Fin 2)), (([0] : List (Fin 2)) ^ k) +> t = default → t = default := by
        intro k t hk
        induction k with
        | zero => exact hk
        | succ k ih =>
            rw [lb_pow_0_succ] at hk
            have ht := congrArg ListBlank.tail hk
            rw [ListBlank.tail_cons, tail_default] at ht; exact ih ht
      exact encR_ne_default_of_valid_cons (validR_tail hv) (hstrip (d + 1) _ heq)

private lemma encR_R1_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (h1 : notHeadR .R1 xs₁) (h2 : notHeadR .R1 xs₂)
    (heq : encGuardedHalf specR ((.R1, d₁) :: xs₁) = encGuardedHalf specR ((.R1, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encR_cons_R1, encR_cons_R1] at heq
          change (1 : Fin 2) >> encGuardedHalf specR xs₁ = (1 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encR_cons_R1, encR_cons_R1] at heq
          change (1 : Fin 2) >> encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases xs₁ with
          | nil => rw [encR_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | R1 => exact False.elim (h1 rfl)
              | R0 => rw [encR_head_zero_of_R0] at hhd; nomatch hhd
              | R01 => rw [encR_head_zero_of_R01] at hhd; nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encR_cons_R1, encR_cons_R1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases xs₂ with
          | nil => rw [encR_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | R1 => exact False.elim (h2 rfl)
              | R0 => rw [encR_head_zero_of_R0] at hhd; nomatch hhd
              | R01 => rw [encR_head_zero_of_R01] at hhd; nomatch hhd
      | succ d₂' =>
          rw [encR_cons_R1, encR_cons_R1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encR_cons_R1, ← encR_cons_R1] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encR_R0_vs_R01_absurd {d₁ d₂ : ℕ} {xs₁ xs₂ : List (TokR × ℕ)}
    (hv1 : validR ((.R0, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specR ((.R0, d₁) :: xs₁) = encGuardedHalf specR ((.R01, d₂) :: xs₂)) :
    False := by
  cases xs₁ with
  | nil => nomatch hv1
  | cons g rest1 =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 => nomatch hv1
      | R1 => nomatch hv1
      | R01 =>
          conv_lhs at heq => rw [encR_cons_R0, lb_pow_0_succ]
          conv_rhs at heq => rw [encR_cons_R01, lb_pow_01_succ]
          have ht1 := (lb_cons_inj heq).2
          have h0 : (([0] : List (Fin 2)) ^ d₁ +> encGuardedHalf specR ((.R01, dg) :: rest1)).head = 0 := by
            cases d₁ with
            | zero => exact encR_head_zero_of_R01 _ _
            | succ _ => rw [lb_pow_0_succ, ListBlank.head_cons]
          have hhd := congrArg ListBlank.head ht1
          rw [h0, ListBlank.head_cons] at hhd; nomatch hhd

private lemma encR_R01_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (h1 : notHeadR .R01 xs₁) (h2 : notHeadR .R01 xs₂)
    (hv1 : validR xs₁ = true) (hv2 : validR xs₂ = true)
    (heq : encGuardedHalf specR ((.R01, d₁) :: xs₁) = encGuardedHalf specR ((.R01, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  have hnot01 : ∀ {xs : List (TokR × ℕ)}, validR xs = true → notHeadR .R01 xs →
      ∀ t, encGuardedHalf specR xs = (0 : Fin 2) >> (1 : Fin 2) >> t → False := by
    intro xs hv hnt t h
    cases xs with
    | nil =>
        rw [encR_nil] at h
        have h1 := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) h
        rw [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h1; nomatch h1
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | R01 => exact False.elim (hnt rfl)
        | R1 =>
            have h0 := congrArg ListBlank.head h
            rw [encR_head_one_of_R1, ListBlank.head_cons] at h0; nomatch h0
        | R0 =>
            cases rest with
            | nil => nomatch hv
            | cons g2 rest2 =>
                rcases g2 with ⟨tg2, dg2⟩
                cases tg2 with
                | R0 => nomatch hv
                | R1 => nomatch hv
                | R01 =>
                    rw [encR_cons_R0, lb_pow_0_succ] at h
                    have ht1 := (lb_cons_inj h).2
                    have h0 : (([0] : List (Fin 2)) ^ dg +> encGuardedHalf specR ((.R01, dg2) :: rest2)).head = 0 := by
                      cases dg with
                      | zero => exact encR_head_zero_of_R01 _ _
                      | succ _ => rw [lb_pow_0_succ, ListBlank.head_cons]
                    have hhd := congrArg ListBlank.head ht1
                    rw [h0, ListBlank.head_cons] at hhd; nomatch hhd
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encR_cons_R01, encR_cons_R01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj heq).2).2⟩
      | succ d₂' =>
          rw [encR_cons_R01, encR_cons_R01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_01_succ] at htail
          exact False.elim (hnot01 hv1 h1 _ htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encR_cons_R01, encR_cons_R01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_01_succ] at htail
          exact False.elim (hnot01 hv2 h2 _ htail.symm)
      | succ d₂' =>
          rw [encR_cons_R01, encR_cons_R01] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encR_cons_R01, ← encR_cons_R01] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encR_R0_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (hv1 : validR ((.R0, d₁) :: xs₁) = true) (hv2 : validR ((.R0, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specR ((.R0, d₁) :: xs₁) = encGuardedHalf specR ((.R0, d₂) :: xs₂)) :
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
          | R0 => nomatch hv1
          | R1 => nomatch hv1
          | R01 =>
              cases tg₂ with
              | R0 => nomatch hv2
              | R1 => nomatch hv2
              | R01 =>
                  induction d₁ generalizing d₂ with
                  | zero =>
                      cases d₂ with
                      | zero =>
                          rw [encR_cons_R0, encR_cons_R0] at heq
                          change (0 : Fin 2) >> encGuardedHalf specR ((.R01, dg₁) :: rest₁) =
                            (0 : Fin 2) >> encGuardedHalf specR ((.R01, dg₂) :: rest₂) at heq
                          exact ⟨rfl, (lb_cons_inj heq).2⟩
                      | succ d₂' =>
                          rw [encR_cons_R0, encR_cons_R0] at heq
                          change (0 : Fin 2) >> encGuardedHalf specR ((.R01, dg₁) :: rest₁) =
                            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR ((.R01, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encR_cons_R0] at ht
                          have hv2' : validR ((.R0, d₂') :: (.R01, dg₂) :: rest₂) = true := hv2
                          exact False.elim (encR_R0_vs_R01_absurd hv2' ht.symm)
                  | succ d₁' ih =>
                      cases d₂ with
                      | zero =>
                          rw [encR_cons_R0, encR_cons_R0] at heq
                          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR ((.R01, dg₁) :: rest₁)) =
                            (0 : Fin 2) >> encGuardedHalf specR ((.R01, dg₂) :: rest₂) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encR_cons_R0] at ht
                          have hv1' : validR ((.R0, d₁') :: (.R01, dg₁) :: rest₁) = true := hv1
                          exact False.elim (encR_R0_vs_R01_absurd hv1' ht)
                      | succ d₂' =>
                          rw [encR_cons_R0, encR_cons_R0] at heq
                          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR ((.R01, dg₁) :: rest₁)) =
                            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR ((.R01, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encR_cons_R0, ← encR_cons_R0] at ht
                          have ⟨hd, hr⟩ := ih d₂' hv1 hv2 ht
                          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encR_inj : ∀ {xs₁ xs₂ : List (TokR × ℕ)},
    validR xs₁ = true → validR xs₂ = true →
    encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, hv2, heq => absurd heq.symm (encR_ne_default_of_valid_cons hv2)
  | f :: _, [], hv1, _, heq => absurd heq (encR_ne_default_of_valid_cons hv1)
  | (.R1, _) :: _, (.R0, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encR_head_one_of_R1, encR_head_zero_of_R0] at h; nomatch h
  | (.R1, _) :: _, (.R01, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encR_head_one_of_R1, encR_head_zero_of_R01] at h; nomatch h
  | (.R0, _) :: _, (.R1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encR_head_zero_of_R0, encR_head_one_of_R1] at h; nomatch h
  | (.R01, _) :: _, (.R1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encR_head_zero_of_R01, encR_head_one_of_R1] at h; nomatch h
  | (.R0, _) :: _, (.R01, _) :: _, hv1, _, heq => False.elim (encR_R0_vs_R01_absurd hv1 heq)
  | (.R01, _) :: _, (.R0, _) :: _, _, hv2, heq => False.elim (encR_R0_vs_R01_absurd hv2 heq.symm)
  | (.R1, d₁) :: rest₁, (.R1, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadR .R1 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => exact fun h => nomatch h | R1 => nomatch hv1 | R01 => exact fun h => nomatch h
      have h2 : notHeadR .R1 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => exact fun h => nomatch h | R1 => nomatch hv2 | R01 => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encR_R1_cancel d₁ d₂ h1 h2 heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]
  | (.R01, d₁) :: rest₁, (.R01, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadR .R01 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => exact fun h => nomatch h | R1 => exact fun h => nomatch h | R01 => nomatch hv1
      have h2 : notHeadR .R01 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R0 => exact fun h => nomatch h | R1 => exact fun h => nomatch h | R01 => nomatch hv2
      have ⟨hd, hr⟩ := encR_R01_cancel d₁ d₂ h1 h2 (validR_tail hv1) (validR_tail hv2) heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]
  | (.R0, d₁) :: rest₁, (.R0, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encR_R0_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]

private lemma listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private lemma evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv1 hv2 heq
  have ⟨_, hvL1, hvR1⟩ := (evalValid_iff _).mp hv1
  have ⟨_, hvL2, hvR2⟩ := (evalValid_iff _).mp hv2
  dsimp only at hvL1 hvR1 hvL2 hvR2
  cases m₁ with
  | mCR =>
      cases m₂ with
      | mCR =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            congrArg (fun c => c.tape.left) heq
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.right) heq)
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mAL => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mBL => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mAL =>
      cases m₂ with
      | mCR => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mAL =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.left) heq)
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            congrArg (fun c => c.tape.right) heq
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mBL => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mBL =>
      cases m₂ with
      | mCR => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mAL => have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mBL =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.left) heq)
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            congrArg (fun c => c.tape.right) heq
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]

-- Left side constructive `NoFactor [0, 0, 1]`

private def No001LB (t : ListBlank (Fin 2)) : Prop :=
  ∀ pos : ℕ, ¬ (t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)

private lemma nth_cons_zero (a : Fin 2) (t : ListBlank (Fin 2)) : (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]
private lemma nth_cons_succ (a : Fin 2) (t : ListBlank (Fin 2)) (n : ℕ) :
    (a >> t).nth (n + 1) = t.nth n := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private lemma no001LB_default : No001LB (default : ListBlank (Fin 2)) := by
  intro pos ⟨_, _, h2⟩
  rw [default_nth] at h2; nomatch h2

private lemma no001LB_cons1 {t : ListBlank (Fin 2)} (h : No001LB t) : No001LB ((1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero => rw [nth_cons_zero] at h0; nomatch h0
  | succ pos =>
      rw [nth_cons_succ] at h0
      rw [nth_cons_succ] at h1
      rw [show pos + 1 + 2 = (pos + 2) + 1 by omega, nth_cons_succ] at h2
      exact h pos ⟨h0, h1, h2⟩

private lemma no001LB_cons01 {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((0 : Fin 2) >> (1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero => rw [nth_cons_succ, nth_cons_zero] at h1; nomatch h1
  | succ pos =>
      rw [nth_cons_succ] at h0
      rw [nth_cons_succ] at h1
      rw [show pos + 1 + 2 = (pos + 2) + 1 by omega, nth_cons_succ] at h2
      exact no001LB_cons1 h pos ⟨h0, h1, h2⟩

private lemma no001LB_pow1 (n : ℕ) {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((([1] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [lb_pow_1_succ]; exact no001LB_cons1 ih

private lemma no001LB_pow01 (n : ℕ) {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((([0, 1] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [lb_pow_01_succ]; exact no001LB_cons01 ih

private lemma no001LB_pow011 (n : ℕ) {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((([0, 1, 1] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [lb_pow_011_succ]; exact no001LB_cons01 (no001LB_cons1 ih)

private lemma no001LB_encL : ∀ xs : List (TokL × ℕ), No001LB (encGuardedHalf specL xs)
  | [] => no001LB_default
  | (.L1, d) :: ls => by rw [encL_cons_L1]; exact no001LB_pow1 (d + 1) (no001LB_encL ls)
  | (.L01, d) :: ls => by rw [encL_cons_L01]; exact no001LB_pow01 (d + 1) (no001LB_encL ls)
  | (.L011, d) :: ls => by rw [encL_cons_L011]; exact no001LB_pow011 (d + 1) (no001LB_encL ls)

theorem nd_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specL s.L) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 : (encGuardedHalf specL s.L).nth pos = 0 := hmatch 0 (by decide)
  have h1 : (encGuardedHalf specL s.L).nth (pos + 1) = 0 := hmatch 1 (by decide)
  have h2 : (encGuardedHalf specL s.L).nth (pos + 2) = 1 := hmatch 2 (by decide)
  exact no001LB_encL s.L pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 6: Push / Dec Validity, Encoding, Bit-Length, & `HalfUpdate` Lemmas
-- ============================================================================

private lemma pow0_default (n : ℕ) : (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lb_pow_0_succ, ih, zero_cons_default]

private lemma hu_id {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private lemma hu_pop_head {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    HalfUpdate spec (f :: rest) rest (guardedFrameBitLen spec f) 0 false := by
  refine Or.inl ⟨[f], [], rest, rfl, rfl, ?_, rfl, rfl⟩
  simp [guardedStackBitLen_nil, guardedStackBitLen_cons]

private lemma hu_prepend {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (w : List (Tok × ℕ)) (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec (w ++ xs) xs' (guardedStackBitLen spec w + rd) wr p := by
  rcases h with ⟨u, v, rest, rfl, rfl, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, hrd, hwr, hp⟩
  · refine Or.inl ⟨w ++ u, v, rest, (List.append_assoc w u rest).symm, rfl, ?_, hwr, hp⟩
    rw [bitLen_append, hrd]
  · refine Or.inr ⟨w ++ u, v, t, d, d', rest, (List.append_assoc w u ((t, d) :: rest)).symm, rfl, hs, ?_, hwr, hp⟩
    rw [bitLen_append, hrd, Nat.add_assoc]

private lemma hu_prepend_out {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (w : List (Tok × ℕ)) (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec xs (w ++ xs') rd (guardedStackBitLen spec w + wr) p := by
  rcases h with ⟨u, v, rest, rfl, rfl, hrd, hwr, hp⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hs, hrd, hwr, hp⟩
  · refine Or.inl ⟨u, w ++ v, rest, rfl, (List.append_assoc w v rest).symm, hrd, ?_, hp⟩
    rw [bitLen_append, hwr]
  · refine Or.inr ⟨u, w ++ v, t, d, d', rest, rfl, (List.append_assoc w v ((t, d') :: rest)).symm, hs, hrd, ?_, hp⟩
    rw [bitLen_append, hwr, Nat.add_assoc]

-- `pushL1`
private lemma validL_pushL1 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    validL (pushL1 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              change validL ((.L1, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L01 => exact hv
          | L011 => exact hv

private lemma encL_pushL1 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL1 n xs) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushL1]; rw [encL_cons_L1, encL_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              simp only [pushL1]; rw [encL_cons_L1, encL_cons_L1,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | L01 => simp only [pushL1]; rw [encL_cons_L1]
          | L011 => simp only [pushL1]; rw [encL_cons_L1]

private lemma blL_pushL1 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL1 n xs) = n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp [pushL1]
  | succ n' =>
      cases xs with
      | nil => simp [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 => simp [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]; omega
          | L01 => simp [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]
          | L011 => simp [pushL1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1]

private lemma huL_pushL1 (n : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushL1 n xs) 0 n false := by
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
          | L01 =>
              refine Or.inl ⟨[], [(.L1, n')], (.L01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          | L011 =>
              refine Or.inl ⟨[], [(.L1, n')], (.L011, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

-- `pushL011`
private lemma validL_pushL011 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    validL (pushL011 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L011 =>
              change validL ((.L011, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L1 => exact hv
          | L01 => exact hv

private lemma headL011_pushL011_pos (n : ℕ) (xs : List (TokL × ℕ)) :
    ∃ a rest, pushL011 (n + 1) xs = (.L011, a) :: rest := by
  cases xs with
  | nil => exact ⟨n, [], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L011 => exact ⟨d + n + 1, rest, rfl⟩
      | L1 => exact ⟨n, (.L1, d) :: rest, rfl⟩
      | L01 => exact ⟨n, (.L01, d) :: rest, rfl⟩

private lemma validL_L1_cons_pushL011 (k n : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    validL ((.L1, k) :: pushL011 (n + 1) xs) = true := by
  have hv1 := validL_pushL011 (n + 1) hv
  obtain ⟨a, rest, hr⟩ := headL011_pushL011_pos n xs
  rw [hr] at hv1 ⊢
  exact hv1

private lemma encL_pushL011 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL011 n xs) = (([0, 1, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushL011]; rw [encL_cons_L011, encL_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L011 =>
              simp only [pushL011]; rw [encL_cons_L011, encL_cons_L011,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | L1 => simp only [pushL011]; rw [encL_cons_L011]
          | L01 => simp only [pushL011]; rw [encL_cons_L011]

private lemma blL_pushL011 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL011 n xs) = 3 * n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp [pushL011]
  | succ n' =>
      cases xs with
      | nil => simp [pushL011, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L011 => simp [pushL011, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011]; omega
          | L1 => simp [pushL011, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011]
          | L01 => simp [pushL011, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011]

private lemma huL_pushL011 (n : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushL011 n xs) 0 (3 * n) false := by
  cases n with
  | zero => exact hu_id specL xs
  | succ n' =>
      cases xs with
      | nil =>
          refine Or.inl ⟨[], [(.L011, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L011 =>
              refine Or.inr ⟨[], [], .L011, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · exact (decide_eq_false (by omega)).symm
          | L1 =>
              refine Or.inl ⟨[], [(.L011, n')], (.L1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          | L01 =>
              refine Or.inl ⟨[], [(.L011, n')], (.L01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

-- `decL01` & `decL011`
private lemma validL_decL01 (d : ℕ) {rest : List (TokL × ℕ)} (hv : validL ((.L01, d) :: rest) = true) :
    validL (decL01 d rest) = true := by
  cases d with
  | zero => exact validL_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encL_cons_L01_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L01, d) :: rest) =
      (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decL01 d rest) := by
  cases d with
  | zero => rw [encL_cons_L01]; rfl
  | succ _ => rw [encL_cons_L01, decL01, encL_cons_L01, lb_pow_01_succ]

private lemma blL_decL01 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L01, d) :: rest) = 2 + guardedStackBitLen specL (decL01 d rest) := by
  cases d with
  | zero => simp [decL01, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01]
  | succ d' => simp [decL01, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01]; omega

private lemma huL_L01_pushL1_2 (d : ℕ) (ls : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L01, d) :: ls) (pushL1 2 (decL01 d ls)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specL ((.L01, d) :: ls) =
        guardedStackBitLen specL (pushL1 2 (decL01 d ls))) := by
  have hbl_eq : guardedStackBitLen specL ((.L01, d) :: ls) =
      guardedStackBitLen specL (pushL1 2 (decL01 d ls)) := by
    rw [blL_decL01, blL_pushL1]
  cases d with
  | zero =>
      have h := hu_prepend specL [(.L01, 0)] (huL_pushL1 2 ls)
      exact ⟨2, 2, false, by simpa [decL01, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01] using h,
        by omega, by omega, fun hf => by nomatch hf⟩
  | succ d' =>
      refine ⟨2, 2, decide (2 ≤ d' + 1),
        Or.inr ⟨[], [(.L1, 1)], .L01, d' + 1, d', ls, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => hbl_eq⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma huL_L01_succ_pushL1_2 (d' : ℕ) (ls : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L01, d' + 1) :: ls) (pushL1 2 (decL01 d' ls)) rd wr p ∧
      rd ≤ 4 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specL ((.L01, d' + 1) :: ls) =
        2 + guardedStackBitLen specL (pushL1 2 (decL01 d' ls))) := by
  have hbl_eq : guardedStackBitLen specL ((.L01, d' + 1) :: ls) =
      2 + guardedStackBitLen specL (pushL1 2 (decL01 d' ls)) := by
    rw [blL_pushL1]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01]; rw [← blL_decL01]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01]; omega
  cases d' with
  | zero =>
      have h := hu_prepend specL [(.L01, 1)] (huL_pushL1 2 ls)
      exact ⟨4, 2, false, by simpa [decL01, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01] using h,
        by omega, by omega, fun hf => by nomatch hf⟩
  | succ d'' =>
      refine ⟨4, 2, decide (2 ≤ d'' + 2),
        Or.inr ⟨[], [(.L1, 1)], .L01, d'' + 2, d'', ls, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => hbl_eq⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma validL_decL011 (d : ℕ) {rest : List (TokL × ℕ)} (hv : validL ((.L011, d) :: rest) = true) :
    validL (decL011 d rest) = true := by
  cases d with
  | zero => exact validL_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encL_cons_L011_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L011, d) :: rest) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decL011 d rest) := by
  cases d with
  | zero => rw [encL_cons_L011]; rfl
  | succ _ => rw [encL_cons_L011, decL011, encL_cons_L011, lb_pow_011_succ]

private lemma blL_decL011 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L011, d) :: rest) = 3 + guardedStackBitLen specL (decL011 d rest) := by
  cases d with
  | zero => simp [decL011, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011]
  | succ d' => simp [decL011, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011]; omega

private lemma huL_L011_pushL1_3 (d : ℕ) (ls : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L011, d) :: ls) (pushL1 3 (decL011 d ls)) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specL ((.L011, d) :: ls) =
        guardedStackBitLen specL (pushL1 3 (decL011 d ls))) := by
  have hbl_eq : guardedStackBitLen specL ((.L011, d) :: ls) =
      guardedStackBitLen specL (pushL1 3 (decL011 d ls)) := by
    rw [blL_decL011, blL_pushL1]
  cases d with
  | zero =>
      have h := hu_prepend specL [(.L011, 0)] (huL_pushL1 3 ls)
      exact ⟨3, 3, false, by simpa [decL011, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011] using h,
        by omega, by omega, fun hf => by nomatch hf⟩
  | succ d' =>
      refine ⟨3, 3, decide (2 ≤ d' + 1),
        Or.inr ⟨[], [(.L1, 2)], .L011, d' + 1, d', ls, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => hbl_eq⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma huL_L011_succ_pushL1_3 (d' : ℕ) (ls : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L011, d' + 1) :: ls) (pushL1 3 (decL011 d' ls)) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ 3 ∧
      (p = true → guardedStackBitLen specL ((.L011, d' + 1) :: ls) =
        3 + guardedStackBitLen specL (pushL1 3 (decL011 d' ls))) := by
  have hbl_eq : guardedStackBitLen specL ((.L011, d' + 1) :: ls) =
      3 + guardedStackBitLen specL (pushL1 3 (decL011 d' ls)) := by
    rw [blL_pushL1]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011]; rw [← blL_decL011]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011]; omega
  cases d' with
  | zero =>
      have h := hu_prepend specL [(.L011, 1)] (huL_pushL1 3 ls)
      exact ⟨6, 3, false, by simpa [decL011, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011] using h,
        by omega, by omega, fun hf => by nomatch hf⟩
  | succ d'' =>
      refine ⟨6, 3, decide (2 ≤ d'' + 2),
        Or.inr ⟨[], [(.L1, 2)], .L011, d'' + 2, d'', ls, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega, fun _ => hbl_eq⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

-- Right-side `pushR1`, `pushR01`, `pushR0One`, `pushR0Many`, `pushR10Many`, `decR*`

private lemma validR_pushR1 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushR1 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              change validR ((.R1, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R0 => exact hv
          | R01 => exact hv

private lemma encR_pushR1 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR1 n xs) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushR1]; rw [encR_cons_R1, encR_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              simp only [pushR1]; rw [encR_cons_R1, encR_cons_R1,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | R0 => simp only [pushR1]; rw [encR_cons_R1]
          | R01 => simp only [pushR1]; rw [encR_cons_R1]

private lemma blR_pushR1 (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR1 n xs) = n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp [pushR1]
  | succ n' =>
      cases xs with
      | nil => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]; omega
          | R0 => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]
          | R01 => simp [pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]

private lemma huR_pushR1 (n : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushR1 n xs) 0 n false := by
  cases n with
  | zero => exact hu_id specR xs
  | succ n' =>
      cases xs with
      | nil =>
          refine Or.inl ⟨[], [(.R1, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              refine Or.inr ⟨[], [], .R1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | R0 =>
              refine Or.inl ⟨[], [(.R1, n')], (.R0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | R01 =>
              refine Or.inl ⟨[], [(.R1, n')], (.R01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma validR_pushR01 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushR01 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 =>
              change validR ((.R01, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R0 => exact hv
          | R1 => exact hv

private lemma encR_pushR01 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR01 n xs) = (([0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushR01]; rw [encR_cons_R01, encR_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 =>
              simp only [pushR01]; rw [encR_cons_R01, encR_cons_R01,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | R0 => simp only [pushR01]; rw [encR_cons_R01]
          | R1 => simp only [pushR01]; rw [encR_cons_R01]

private lemma blR_pushR01 (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR01 n xs) = 2 * n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp [pushR01]
  | succ n' =>
      cases xs with
      | nil => simp [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 => simp [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01]; omega
          | R0 => simp [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01]
          | R1 => simp [pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01]

private lemma huR_pushR01 (n : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushR01 n xs) 0 (2 * n) false := by
  cases n with
  | zero => exact hu_id specR xs
  | succ n' =>
      cases xs with
      | nil =>
          refine Or.inl ⟨[], [(.R01, n')], [], rfl, rfl, rfl, ?_, rfl⟩
          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R01 =>
              refine Or.inr ⟨[], [], .R01, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | R0 =>
              refine Or.inl ⟨[], [(.R01, n')], (.R0, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | R1 =>
              refine Or.inl ⟨[], [(.R01, n')], (.R1, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

-- `pushR0One` & `pushR0Many`
private lemma validR_pushR0One {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushR0One xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          change validR ((.R0, d + 1) :: rest) = true
          cases rest with
          | nil => nomatch hv
          | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
      | R01 => exact hv
      | R1 =>
          cases d with
          | zero => exact validR_pushR01 1 (validR_tail hv)
          | succ d' =>
              change validR ((.R01, 0) :: (.R1, d') :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encR_pushR0One (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR0One xs) = (0 : Fin 2) >> encGuardedHalf specR xs := by
  cases xs with
  | nil => exact zero_cons_default.symm
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => simp only [pushR0One]; rw [encR_cons_R0, encR_cons_R0, lb_pow_0_succ]
      | R01 => simp only [pushR0One]; rw [encR_cons_R0]; rfl
      | R1 =>
          cases d with
          | zero => simp only [pushR0One]; rw [encR_pushR01, encR_cons_R1]; rfl
          | succ _ => simp only [pushR0One]; rw [encR_cons_R01, encR_cons_R1, encR_cons_R1, lb_pow_1_succ]; rfl

private lemma blR_pushR0One_cons (f : TokR × ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR0One (f :: rest)) = 1 + guardedStackBitLen specR (f :: rest) := by
  rcases f with ⟨t, d⟩
  cases t with
  | R0 => simp [pushR0One, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]; omega
  | R01 => simp [pushR0One, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]
  | R1 =>
      cases d with
      | zero => rw [pushR0One, blR_pushR01]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]; omega
      | succ _ => simp [pushR0One, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01, blR_R1]; omega

private lemma huR_pushR0One (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (pushR0One xs) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (pushR0One xs)) := by
  cases xs with
  | nil => exact ⟨0, 0, false, hu_id specR [], by omega, by omega, fun h => by nomatch h⟩
  | cons f rest =>
      have hlt : guardedStackBitLen specR (f :: rest) < guardedStackBitLen specR (pushR0One (f :: rest)) := by
        rw [blR_pushR0One_cons]; omega
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          refine ⟨0, 1, false, Or.inr ⟨[], [], .R0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun h => by nomatch h⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · exact (decide_eq_false (by omega)).symm
      | R01 =>
          exact ⟨0, 1, false, Or.inl ⟨[], [(.R0, 0)], (.R01, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
      | R1 =>
          cases d with
          | zero =>
              have h := hu_prepend specR [(.R1, 0)] (huR_pushR01 1 rest)
              exact ⟨1, 2, false, by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, pushR0One] using h,
                by omega, by omega, fun h => by nomatch h⟩
          | succ d' =>
              refine ⟨1, 2, decide (2 ≤ d' + 1),
                Or.inr ⟨[], [(.R01, 0)], .R1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun _ => hlt⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma validR_pushR0Many (n : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushR0Many n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              change validR ((.R0, d + n' + 1) :: rest) = true
              cases rest with
              | nil => nomatch hv
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R01 => exact hv
          | R1 =>
              cases n' with
              | zero =>
                  cases d with
                  | zero => exact validR_pushR01 1 (validR_tail hv)
                  | succ d' =>
                      change validR ((.R01, 0) :: (.R1, d') :: rest) = true
                      cases rest with
                      | nil => rfl
                      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
              | succ n'' =>
                  cases d with
                  | zero =>
                      have hv1 := validR_pushR01 1 (validR_tail hv)
                      change validR ((.R0, n'') :: pushR01 1 rest) = true
                      cases rest with
                      | nil => exact hv1
                      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv1
                  | succ d' =>
                      change validR ((.R0, n'') :: (.R01, 0) :: (.R1, d') :: rest) = true
                      cases rest with
                      | nil => rfl
                      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encR_pushR0Many (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR0Many n xs) = (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushR0Many, encR_nil]; exact (pow0_default (n' + 1)).symm
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              simp only [pushR0Many]; rw [encR_cons_R0, encR_cons_R0,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | R01 => simp only [pushR0Many]; rw [encR_cons_R0]
          | R1 =>
              cases n' with
              | zero =>
                  cases d with
                  | zero => simp only [pushR0Many]; rw [encR_pushR01, encR_cons_R1]; rfl
                  | succ _ => simp only [pushR0Many]; rw [encR_cons_R01, encR_cons_R1, encR_cons_R1, lb_pow_1_succ]; rfl
              | succ n'' =>
                  cases d with
                  | zero =>
                      simp only [pushR0Many]; rw [encR_cons_R0, encR_pushR01, encR_cons_R1]
                      conv_rhs => rw [show n'' + 1 + 1 = (n'' + 1) + 1 by rfl, list_pow_add, append_assoc_lb]
                      rfl
                  | succ d' =>
                      simp only [pushR0Many]; rw [encR_cons_R0, encR_cons_R01, encR_cons_R1, encR_cons_R1, lb_pow_1_succ]
                      conv_rhs => rw [show n'' + 1 + 1 = (n'' + 1) + 1 by rfl, list_pow_add, append_assoc_lb]
                      rfl

private lemma blR_pushR0Many_cons (n : ℕ) (f : TokR × ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR0Many n (f :: rest)) = n + guardedStackBitLen specR (f :: rest) := by
  cases n with
  | zero => simp [pushR0Many]
  | succ n' =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 => simp [pushR0Many, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]; omega
      | R01 => simp [pushR0Many, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0]
      | R1 =>
          cases n' with
          | zero =>
              cases d with
              | zero => simp [pushR0Many, blR_pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]; omega
              | succ _ => simp [pushR0Many, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01, blR_R1]; omega
          | succ n'' =>
              cases d with
              | zero => simp [pushR0Many, blR_pushR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]; omega
              | succ _ => simp [pushR0Many, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R01, blR_R1]; omega

private lemma blR_pushR0Many_nondec (n : ℕ) (xs : List (TokR × ℕ)) :
    pushR0Many n xs = [] ∨ guardedStackBitLen specR xs ≤ guardedStackBitLen specR (pushR0Many n xs) := by
  cases xs with
  | nil =>
      cases n with
      | zero => exact Or.inl rfl
      | succ _ => exact Or.inl rfl
  | cons f rest =>
      right; rw [blR_pushR0Many_cons]; omega

private lemma huR_pushR0Many (n : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (pushR0Many n xs) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ n + 1 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (pushR0Many n xs)) := by
  cases n with
  | zero => exact ⟨0, 0, false, hu_id specR xs, by omega, by omega, fun h => by nomatch h⟩
  | succ n' =>
      cases xs with
      | nil => exact ⟨0, 0, false, hu_id specR [], by omega, by omega, fun h => by nomatch h⟩
      | cons f rest =>
          have hlt : guardedStackBitLen specR (f :: rest) < guardedStackBitLen specR (pushR0Many (n' + 1) (f :: rest)) := by
            rw [blR_pushR0Many_cons]; omega
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              refine ⟨0, n' + 1, false,
                Or.inr ⟨[], [], .R0, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | R01 =>
              refine ⟨0, n' + 1, false,
                Or.inl ⟨[], [(.R0, n')], (.R01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          | R1 =>
              cases n' with
              | zero =>
                  cases d with
                  | zero =>
                      have h := hu_prepend specR [(.R1, 0)] (huR_pushR01 1 rest)
                      exact ⟨1, 2, false, by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, pushR0Many] using h,
                        by omega, by omega, fun h => by nomatch h⟩
                  | succ d' =>
                      refine ⟨1, 2, decide (2 ≤ d' + 1),
                        Or.inr ⟨[], [(.R01, 0)], .R1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                        by omega, by omega, fun _ => hlt⟩
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
              | succ n'' =>
                  cases d with
                  | zero =>
                      have h := hu_prepend_out specR [(.R0, n'')]
                        (hu_prepend specR [(.R1, 0)] (huR_pushR01 1 rest))
                      refine ⟨1, n'' + 3, false, ?_, by omega, by omega, fun h => by nomatch h⟩
                      simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1, pushR0Many, Nat.add_comm] using h
                  | succ d' =>
                      refine ⟨1, n'' + 3, decide (2 ≤ d' + 1),
                        Or.inr ⟨[], [(.R0, n''), (.R01, 0)], .R1, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                        by omega, by omega, fun _ => hlt⟩
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

-- `pushR10Many`
private lemma validR_pushR10Many (n : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushR10Many n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' => exact validR_pushR1 1 (validR_pushR01 n' (validR_pushR0One hv))

private lemma headR_mAL_pushR10Many_pos (n : ℕ) {xs : List (TokR × ℕ)}
    (hne : pushR01 n (pushR0One xs) ≠ []) :
    headR .mAL (pushR10Many (n + 1) xs) = true := by
  change headR .mAL (pushR1 1 (pushR01 n (pushR0One xs))) = true
  have hno1 : ∀ k ys, ∀ a r, pushR01 k (pushR0One ys) = (.R1, a) :: r → False := by
    intro k ys a r h
    cases k with
    | zero =>
        cases ys with
        | nil => nomatch h
        | cons g rest =>
            rcases g with ⟨tg, dg⟩
            cases tg with
            | R0 => nomatch h
            | R01 => nomatch h
            | R1 =>
                cases dg with
                | zero =>
                    simp only [pushR01, pushR0One] at h
                    cases rest with
                    | nil => nomatch h
                    | cons g2 _ => rcases g2 with ⟨tg2, _⟩; cases tg2 <;> nomatch h
                | succ _ => nomatch h
    | succ k' =>
        cases h0 : pushR0One ys with
        | nil => rw [h0] at h; nomatch h
        | cons g rest => rw [h0] at h; rcases g with ⟨tg, _⟩; cases tg <;> nomatch h
  cases h : pushR01 n (pushR0One xs) with
  | nil => exact absurd h hne
  | cons g rest =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | R0 => rfl
      | R01 => rfl
      | R1 => exact False.elim (hno1 n xs dg rest h)

private lemma pushR01_pushR0One_ne_nil_of_cons (n : ℕ) (f : TokR × ℕ) (rest : List (TokR × ℕ)) :
    pushR01 n (pushR0One (f :: rest)) ≠ [] := by
  have hne0 : pushR0One (f :: rest) ≠ [] := by
    rcases f with ⟨t, d⟩
    cases t with
    | R0 => simp [pushR0One]
    | R01 => simp [pushR0One]
    | R1 =>
        cases d with
        | zero =>
            simp only [pushR0One]
            cases rest with
            | nil => simp [pushR01]
            | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [pushR01]
        | succ _ => simp [pushR0One]
  cases n with
  | zero => exact hne0
  | succ n' =>
      cases h : pushR0One (f :: rest) with
      | nil => exact absurd h hne0
      | cons g r => rcases g with ⟨tg, _⟩; cases tg <;> simp [pushR01]

private lemma encR_pushR10Many (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR10Many n xs) = (([1, 0] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      rw [pushR10Many, encR_pushR1, encR_pushR01, encR_pushR0One]
      have h10 : ∀ m (t : ListBlank (Fin 2)),
          (([1, 0] : List (Fin 2)) ^ (m + 1)) +> t =
            (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ m) +> ((0 : Fin 2) >> t)) := by
        intro m t
        induction m with
        | zero => rfl
        | succ m ih => rw [lb_pow_10_succ, ih, lb_pow_01_succ]
      exact (h10 n' _).symm

private lemma blR_pushR10Many_cons (n : ℕ) (f : TokR × ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR10Many n (f :: rest)) =
      2 * n + guardedStackBitLen specR (f :: rest) := by
  cases n with
  | zero => simp [pushR10Many]
  | succ n' => rw [pushR10Many, blR_pushR1, blR_pushR01, blR_pushR0One_cons]; omega

private lemma huR_pushR10Many_pos (k : ℕ) (xs : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR xs (pushR10Many (k + 1) xs) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ 2 * (k + 1) + 1 ∧
      (p = true → guardedStackBitLen specR xs < guardedStackBitLen specR (pushR10Many (k + 1) xs)) := by
  cases xs with
  | nil =>
      refine ⟨0, guardedStackBitLen specR (pushR10Many (k + 1) []), false,
        Or.inl ⟨[], pushR10Many (k + 1) [], [], rfl, by simp, rfl, rfl, rfl⟩,
        by omega, ?_, fun h => by nomatch h⟩
      rw [pushR10Many, blR_pushR1, blR_pushR01]; simp [pushR0One, guardedStackBitLen_nil, guardedStackBitLen_cons]; omega
  | cons f rest =>
      have hbl_lt : guardedStackBitLen specR (f :: rest) <
          guardedStackBitLen specR (pushR10Many (k + 1) (f :: rest)) := by
        rw [blR_pushR10Many_cons]; omega
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          cases k with
          | zero =>
              refine ⟨0, 2, false, Or.inr ⟨[], [(.R1, 0)], .R0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | succ k' =>
              refine ⟨0, 2 * (k' + 2), false,
                Or.inr ⟨[], [(.R1, 0), (.R01, k')], .R0, d, d + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun h => by nomatch h⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact (decide_eq_false (by omega)).symm
      | R01 =>
          cases k with
          | zero =>
              exact ⟨0, 2, false, Or.inl ⟨[], [(.R1, 0), (.R0, 0)], (.R01, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | succ k' =>
              refine ⟨0, 2 * (k' + 2), false,
                Or.inl ⟨[], [(.R1, 0), (.R01, k'), (.R0, 0)], (.R01, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      | R1 =>
          cases d with
          | zero =>
              have hpush : pushR10Many (k + 1) ((.R1, 0) :: rest) = (.R1, 0) :: pushR01 (k + 1) rest := by
                simp only [pushR10Many, pushR0One]
                cases rest with
                | nil => cases k <;> simp [pushR01, pushR1]
                | cons g r2 =>
                    rcases g with ⟨tg, dg⟩
                    cases tg <;> (cases k <;> simp [pushR01, pushR1]; try omega)
              rw [hpush]
              have h := hu_prepend_out specR [(.R1, 0)] (hu_prepend specR [(.R1, 0)] (huR_pushR01 (k + 1) rest))
              refine ⟨1, 1 + 2 * (k + 1), false, ?_, by omega, by omega, fun h => by nomatch h⟩
              simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1] using h
          | succ d' =>
              refine ⟨1, 2 * (k + 1) + 1, decide (2 ≤ d' + 1),
                Or.inr ⟨[], [(.R1, 0), (.R01, k)], .R1, d' + 1, d', rest, rfl, ?_, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun _ => hbl_lt⟩
              · cases k <;> simp [pushR10Many, pushR0One, pushR01, pushR1]
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma huR_pushR0One_pushR10Many_R10 (k : ℕ) (f1 : TokR × ℕ) (rs2 : List (TokR × ℕ)) :
    ∃ rd wr, HalfUpdate specR ((.R1, 0) :: f1 :: rs2)
      (pushR0One (pushR10Many k ((.R1, 0) :: f1 :: rs2))) rd wr false ∧
      rd ≤ 1 ∧ wr ≤ 2 * k + 2 := by
  cases k with
  | zero =>
      have h := hu_prepend specR [(.R1, 0)] (huR_pushR01 1 (f1 :: rs2))
      exact ⟨1, 2, by simpa [pushR10Many, pushR0One, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1] using h,
        by omega, by omega⟩
  | succ k' =>
      have hpush2 : pushR0One (pushR10Many (k' + 1) ((.R1, 0) :: f1 :: rs2)) =
          pushR01 (k' + 2) (f1 :: rs2) := by
        have hp10 : pushR10Many (k' + 1) ((.R1, 0) :: f1 :: rs2) =
            (.R1, 0) :: pushR01 (k' + 1) (f1 :: rs2) := by
          simp only [pushR10Many, pushR0One]
          rcases f1 with ⟨tf, df⟩
          cases tf <;> (cases k' <;> simp [pushR01, pushR1]; try omega)
        rw [hp10, pushR0One]
        rcases f1 with ⟨tf, df⟩
        cases tf <;> (simp [pushR01]; try omega)
      rw [hpush2]
      have h := hu_prepend specR [(.R1, 0)] (huR_pushR01 (k' + 2) (f1 :: rs2))
      exact ⟨1, 2 * (k' + 2), by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1] using h, by omega, by omega⟩

-- `decR0`, `decR1`, `decR01`
private lemma validR_decR0 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.R0, d) :: rest) = true) :
    validR (decR0 d rest) = true := by
  cases d with
  | zero => exact validR_tail hv
  | succ _ =>
      cases rest with
      | nil => nomatch hv
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encR_cons_R0_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: rest) =
      (0 : Fin 2) >> encGuardedHalf specR (decR0 d rest) := by
  cases d with
  | zero => rw [encR_cons_R0]; rfl
  | succ _ => rw [encR_cons_R0, decR0, encR_cons_R0, lb_pow_0_succ]

private lemma validR_decR1 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.R1, d) :: rest) = true) :
    validR (decR1 d rest) = true := by
  cases d with
  | zero => exact validR_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encR_cons_R1_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: rest) =
      (1 : Fin 2) >> encGuardedHalf specR (decR1 d rest) := by
  cases d with
  | zero => rw [encR_cons_R1]; rfl
  | succ _ => rw [encR_cons_R1, decR1, encR_cons_R1, lb_pow_1_succ]

private lemma validR_decR01 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validR ((.R01, d) :: rest) = true) :
    validR (decR01 d rest) = true := by
  cases d with
  | zero => exact validR_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encR_cons_R01_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R01, d) :: rest) =
      (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decR01 d rest) := by
  cases d with
  | zero => rw [encR_cons_R01]; rfl
  | succ _ => rw [encR_cons_R01, decR01, encR_cons_R01, lb_pow_01_succ]

private lemma blR_decR01 (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.R01, d) :: rest) = 2 + guardedStackBitLen specR (decR01 d rest) := by
  cases d with
  | zero => simp [decR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01]
  | succ d' => simp [decR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01]; omega

private lemma validR_cons_R0_head {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validR ((.R0, d) :: rest) = true) :
    ∃ k rest2, rest = (.R01, k) :: rest2 := by
  cases rest with
  | nil => nomatch hv
  | cons f rest2 =>
      rcases f with ⟨t, k⟩
      cases t with
      | R0 => nomatch hv
      | R1 => nomatch hv
      | R01 => exact ⟨k, rest2, rfl⟩

private lemma pow0_cons_zero (k : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> t) =
      (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ k) +> t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lb_pow_0_succ, ih, lb_pow_0_succ]


-- ============================================================================
-- Section 7: Raw-TM Micro-Steps & Live Inductive Sweeps (`target_tm`)
-- ============================================================================

private lemma mstep_0 (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c := rfl

private lemma mstep_add {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {a b : ℕ}
    (h1 : multiStep target_tm c₁ a = some c₂)
    (h2 : multiStep target_tm c₂ b = some c₃) :
    multiStep target_tm c₁ (a + b) = some c₃ := by
  unfold multiStep at *
  rw [Nat.add_comm a b, Function.iterate_add_apply]
  rcases h : (Option.bind · (step target_tm))^[a] (some c₁) with _ | c'
  · rw [h] at h1; nomatch h1
  · rw [h] at h1; cases h1; exact h2

private lemma mstep_cons {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h1 : step target_tm c₁ = some c₂)
    (h2 : multiStep target_tm c₂ n = some c₃) :
    multiStep target_tm c₁ (n + 1) = some c₃ := by
  rw [show n + 1 = 1 + n by omega]
  exact mstep_add (c₂ := c₂) h1 h2

private lemma gsDir_add {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {a b : ℕ} {dir : Dir}
    (hb : 1 ≤ b)
    (h1 : (c₁ [target_tm]⊢^{a} c₂))
    (h2 : GSFinalStepDir target_tm c₂ b dir) :
    GSFinalStepDir target_tm c₁ (a + b) dir := by
  rcases h2 with ⟨c_pre, hpre, hdir⟩
  refine ⟨c_pre, ?_, hdir⟩
  rw [show a + b - 1 = a + (b - 1) by omega]
  exact mstep_add h1 hpre

private lemma headRight_cons (q : Fin 6) (a : Fin 2) (L R : ListBlank (Fin 2)) :
    (L {{q}}> (a >> R)) = ⟨some q, ⟨a, L, R⟩⟩ := by
  rw [ListBlank.head_cons, ListBlank.tail_cons]

private lemma headLeft_cons (q : Fin 6) (a : Fin 2) (L R : ListBlank (Fin 2)) :
    ((a >> L) <{{q}} R) = ⟨some q, ⟨a, L, R⟩⟩ := by
  rw [ListBlank.head_cons, ListBlank.tail_cons]

private lemma step_headR {q : Fin 6} {a : Fin 2} {L R : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, L, R⟩⟩ = some c') :
    step target_tm (L {{q}}> (a >> R)) = some c' := by
  rw [headRight_cons]; exact h

private lemma step_headL {q : Fin 6} {a : Fin 2} {L R : ListBlank (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)}
    (h : step target_tm ⟨some q, ⟨a, L, R⟩⟩ = some c') :
    step target_tm ((a >> L) <{{q}} R) = some c' := by
  rw [headLeft_cons]; exact h

private lemma raw_A0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{1}}> R) := rfl
private lemma raw_A1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ = some (L <{{0}} ((0 : Fin 2) >> R)) := rfl
private lemma raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{2}}> R) := rfl
private lemma raw_B1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{0}}> R) := rfl
private lemma raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{3}}> R) := rfl
private lemma raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{4}}> R) := rfl
private lemma raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ = some (L <{{2}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ = none := rfl
private lemma raw_E0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{1}}> R) := rfl
private lemma raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ = some (L <{{5}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{0}}> R) := rfl
private lemma raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ = some (L <{{4}} ((0 : Fin 2) >> R)) := rfl

-- Live inductive sweep 1: `mBL` across `[1]^k` (`k` raw steps)
theorem walk_mBL_L1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ k) +> L) <{{0}} R)) [target_tm]⊢^{k}
      (L <{{0}} ((([0] : List (Fin 2)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [lb_pow_1_succ]
      have h1 : step target_tm (((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> L)) <{{0}} R) =
          some (((([1] : List (Fin 2)) ^ k) +> L) <{{0}} ((0 : Fin 2) >> R)) :=
        step_headL (raw_A1 _ R)
      have htail := ih ((0 : Fin 2) >> R)
      have hcomp := mstep_cons h1 htail
      have hpow : ((([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> R)) =
          ((([0] : List (Fin 2)) ^ (k + 1)) +> R) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 2: `mAL` across `[1, 1]^k` (`2 * k` raw steps)
theorem walk_mAL_11 (k : ℕ) (L R : ListBlank (Fin 2)) :
    ((((([1, 1] : List (Fin 2)) ^ k) +> L) <{{5}} R)) [target_tm]⊢^{2 * k}
      (L <{{5}} ((([1, 0] : List (Fin 2)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> L)) <{{5}} R) =
          some (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> L)) <{{4}} ((0 : Fin 2) >> R)) :=
        step_headL (raw_F1 _ R)
      have h2 : step target_tm (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> L)) <{{4}} ((0 : Fin 2) >> R)) =
          some (((([1, 1] : List (Fin 2)) ^ k) +> L) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
        step_headL (raw_E1 _ _)
      have htail := ih ((1 : Fin 2) >> (0 : Fin 2) >> R)
      have hcomp := mstep_cons h1 (mstep_cons h2 htail)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
          ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> R) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 3: `mCR` across `[1, 0]^k` (`2 * k` raw steps)
theorem walk_mCR_10 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((([1, 0] : List (Fin 2)) ^ k) +> R)) [target_tm]⊢^{2 * k}
      ((((([1, 1] : List (Fin 2)) ^ k) +> L) {{1}}> R)) := by
  induction k generalizing L with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> R))) =
          some (((1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> R))) :=
        step_headR (raw_B1 L _)
      have h2 : step target_tm (((1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> R))) =
          some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((([1, 0] : List (Fin 2)) ^ k) +> R)) :=
        step_headR (raw_A0 _ _)
      have htail := ih ((1 : Fin 2) >> (1 : Fin 2) >> L)
      have hcomp := mstep_cons h1 (mstep_cons h2 htail)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (1 : Fin 2) >> L)) =
          ((([1, 1] : List (Fin 2)) ^ (k + 1)) +> L) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

private lemma tm_mBL_nil (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{0}} R) [target_tm]⊢^{1} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> R)) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{0}} R) 1 Dir.right := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} R) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> R) := raw_A0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) <{{0}} R) 0 = some ((default : ListBlank (Fin 2)) <{{0}} R) :=
    mstep_0 _
  refine ⟨mstep_cons h1 (mstep_0 _), ⟨((default : ListBlank (Fin 2)) <{{0}} R), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mBL_0 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> L) <{{0}} R) [target_tm]⊢^{1} (((1 : Fin 2) >> L) {{1}}> R)) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> L) <{{0}} R) 1 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> L) <{{0}} R) = some (((1 : Fin 2) >> L) {{1}}> R) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> L) <{{0}} R) 0 = some (((0 : Fin 2) >> L) <{{0}} R) :=
    mstep_0 _
  refine ⟨mstep_cons h1 (mstep_0 _), ⟨(((0 : Fin 2) >> L) <{{0}} R), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mAL_nil (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) [target_tm]⊢^{3} ((default : ListBlank (Fin 2)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) := raw_F0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headR (raw_A1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) = some ((default : ListBlank (Fin 2)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))

private lemma tm_mAL_odd_nil (R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} R) [target_tm]⊢^{2} ((default : ListBlank (Fin 2)) {{1}}> ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} R) 2 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} R) = some ((default : ListBlank (Fin 2)) <{{4}} ((0 : Fin 2) >> R)) := step_headL (raw_F1 _ _)
  have h2_raw : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((0 : Fin 2) >> R)) := raw_E0 _ _
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{1}}> ((0 : Fin 2) >> R)) := by rw [zero_cons_default] at h2_raw; exact h2_raw
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} R) 1 = some ((default : ListBlank (Fin 2)) <{{4}} ((0 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨((default : ListBlank (Fin 2)) <{{4}} ((0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mAL_odd_0 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> ((0 : Fin 2) >> L)) <{{5}} R) [target_tm]⊢^{2} (((0 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> ((0 : Fin 2) >> L)) <{{5}} R) 2 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> ((0 : Fin 2) >> L)) <{{5}} R) = some (((0 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> R)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := step_headL (raw_E0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> ((0 : Fin 2) >> L)) <{{5}} R) 1 = some (((0 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨(((0 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mAL_L01_0 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> ((1 : Fin 2) >> L)) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) [target_tm]⊢^{3} (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) := by
  have h1 : step target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> L)) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headR (raw_A1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))

private lemma tm_mAL_L01_succ (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L)))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) [target_tm]⊢^{5} (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L)))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) 5 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L)))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L)))) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L)))) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L)))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headR (raw_A1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L)))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) := step_headL (raw_A1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) = some (((0 : Fin 2) >> ((1 : Fin 2) >> L)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) := step_headL (raw_A1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> L)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> L)))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) 4 = some (((0 : Fin 2) >> ((1 : Fin 2) >> L)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))), ⟨(((0 : Fin 2) >> ((1 : Fin 2) >> L)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mAL_L011_0 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) [target_tm]⊢^{3} (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) := by
  have h1 : step target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headR (raw_A1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))

private lemma tm_mAL_L011_succ (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) [target_tm]⊢^{6} (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) 6 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))))) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))))) {{0}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headR (raw_A1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) := step_headL (raw_A1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) = some (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) := step_headL (raw_A1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R))))) = some (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))))) := step_headL (raw_A1 _ _)
  have h6 : step target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))))) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L)))))) <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> R))) 5 = some (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))))) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _)))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _)))))), ⟨(((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))))), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mCR_nil (L : ListBlank (Fin 2)) :
    ((L {{1}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{7} (L <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))))) ∧
    GSFinalStepDir target_tm (L {{1}}> (default : ListBlank (Fin 2))) 7 Dir.left := by
  have h1 : step target_tm (L {{1}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> L) {{2}}> (default : ListBlank (Fin 2))) := raw_B0 _ _
  have h2 : step target_tm (((1 : Fin 2) >> L) {{2}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{3}}> (default : ListBlank (Fin 2))) := raw_C0 _ _
  have h3 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{3}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_D0 _ _
  have h4 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{4}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{4}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{5}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_E1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{5}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) := step_headL (raw_F1 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) = some (L <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))))) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> (default : ListBlank (Fin 2))) 6 = some (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_0 _))))))), ⟨(((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> (default : ListBlank (Fin 2))))), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mCR_010 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((L {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> R)))) [target_tm]⊢^{3} (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) {{1}}> R)) := by
  have h1 : step target_tm (L {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((0 : Fin 2) >> R)))) = some (((1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headR (raw_B0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{4}}> ((0 : Fin 2) >> R)) := step_headR (raw_C1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{4}}> ((0 : Fin 2) >> R)) = some (((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> L))) {{1}}> R) := step_headR (raw_E0 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))

private lemma tm_mCR_011 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((L {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R)))) [target_tm]⊢^{5} (L <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R))))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R)))) 5 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R)))) = some (((1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) := step_headR (raw_B0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{2}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{4}}> ((1 : Fin 2) >> R)) := step_headR (raw_C1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{4}}> ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{5}} ((1 : Fin 2) >> R)) := step_headR (raw_E1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{5}} ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> R))) := step_headL (raw_F1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> R))) = some (L <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R)))) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((0 : Fin 2) >> ((1 : Fin 2) >> ((1 : Fin 2) >> R)))) 4 = some (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> R))) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))), ⟨(((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> R))), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mCR_10 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) [target_tm]⊢^{2} (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{1}}> R)) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{0}}> ((0 : Fin 2) >> R)) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{1}}> R) := step_headR (raw_A0 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

private lemma tm_mCR_1_nil (L : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) [target_tm]⊢^{2} (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{1}}> (default : ListBlank (Fin 2)))) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> L) {{0}}> (default : ListBlank (Fin 2))) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{0}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{1}}> (default : ListBlank (Fin 2))) := raw_A0 _ _
  exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

private lemma tm_mCR_11 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) [target_tm]⊢^{3} (L <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) 3 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) = some (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) := step_headR (raw_A1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) = some (L <{{0}} ((0 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headL (raw_A1 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) 2 = some (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_0 _))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))), ⟨(((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mCR_11_exit_succ (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) [target_tm]⊢^{2} (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) 2 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) = some (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) := step_headR (raw_A1 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> ((1 : Fin 2) >> R))) 1 = some (((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨(((1 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_bounce_000 (L : ListBlank (Fin 2)) (R : ListBlank (Fin 2)) :
    ((L {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) [target_tm]⊢^{7} (L <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R))))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) 7 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) = some (((1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> ((0 : Fin 2) >> R))) := step_headR (raw_B0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> ((0 : Fin 2) >> R))) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{3}}> ((0 : Fin 2) >> R)) := step_headR (raw_C0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{3}}> ((0 : Fin 2) >> R)) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{2}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{2}} ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{4}}> ((1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) {{4}}> ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{5}} ((1 : Fin 2) >> R)) := step_headR (raw_E1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> ((1 : Fin 2) >> L)) <{{5}} ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> R))) := step_headL (raw_F1 _ _)
  have h7 : step target_tm (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> R))) = some (L <{{5}} ((1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> R)))) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((0 : Fin 2) >> ((0 : Fin 2) >> ((0 : Fin 2) >> R)))) 6 = some (((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> R))) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_0 _))))))), ⟨(((1 : Fin 2) >> L) <{{4}} ((0 : Fin 2) >> ((1 : Fin 2) >> R))), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private inductive RawQ | q0 | q1 | q2 | q3 | q4 | q5 deriving DecidableEq

private def rawQFin : RawQ → Fin 6
  | .q0 => 0 | .q1 => 1 | .q2 => 2 | .q3 => 3 | .q4 => 4 | .q5 => 5

private def bFin : Bool → Fin 2
  | false => 0 | true => 1

private def pushBlankB (b : Bool) (l : List Bool) : List Bool :=
  match l, b with
  | [], false => []
  | _, _ => b :: l

private def appendB : List Bool → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], t => t
  | b :: bs, t => bFin b >> appendB bs t

private lemma map_bFin_append (bs : List Bool) (t : ListBlank (Fin 2)) :
    (bs.map bFin) +> t = appendB bs t := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      change bFin b >> ((bs.map bFin) +> t) = bFin b >> appendB bs t
      rw [ih]

private lemma pushBlankB_eq (b : Bool) (l : List Bool) :
    appendB (pushBlankB b l) (default : ListBlank (Fin 2)) =
      bFin b >> appendB l (default : ListBlank (Fin 2)) := by
  cases l with
  | nil => cases b with | false => exact zero_cons_default.symm | true => rfl
  | cons _ _ => rfl

private def symCfgB (dirR : Bool) (q : RawQ) (l r : List Bool) (R : ListBlank (Fin 2)) :
    Cfg (Fin 2) (Fin 6) :=
  match dirR with
  | true  => appendB l (default : ListBlank (Fin 2)) {{rawQFin q}}> appendB r R
  | false => appendB l (default : ListBlank (Fin 2)) <{{rawQFin q}} appendB r R

private def tmTableB : RawQ → Bool → Option (RawQ × Bool × Bool)
  | .q0, false => some (.q1, true,  true)
  | .q0, true  => some (.q0, false, false)
  | .q1, false => some (.q2, true,  true)
  | .q1, true  => some (.q0, true,  true)
  | .q2, false => some (.q3, true,  true)
  | .q2, true  => some (.q4, true,  true)
  | .q3, false => some (.q2, true,  false)
  | .q3, true  => none
  | .q4, false => some (.q1, false, true)
  | .q4, true  => some (.q5, true,  false)
  | .q5, false => some (.q0, true,  true)
  | .q5, true  => some (.q4, false, false)

private lemma step_tm_cfgB (q : RawQ) (a : Bool) (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some (rawQFin q), ⟨bFin a, L, R⟩⟩ =
      match tmTableB q a with
      | none => none
      | some (q', b, true)  => some ((bFin b >> L) {{rawQFin q'}}> R)
      | some (q', b, false) => some (L <{{rawQFin q'}} (bFin b >> R)) := by
  cases q <;> cases a <;> rfl

private def symStepB (dirR : Bool) (q : RawQ) (l r : List Bool) :
    Option (Bool × RawQ × List Bool × List Bool) :=
  match dirR with
  | true =>
      match r with
      | [] => none
      | a :: r' =>
          match tmTableB q a with
          | none => none
          | some (q', b, true)  => some (true, q', pushBlankB b l, r')
          | some (q', b, false) => some (false, q', l, b :: r')
  | false =>
      let p : Bool × List Bool := match l with | [] => (false, []) | a :: l' => (a, l')
      match tmTableB q p.1 with
      | none => none
      | some (q', b, true)  => some (true, q', pushBlankB b p.2, r)
      | some (q', b, false) => some (false, q', p.2, b :: r)

private lemma symStepB_sound {dirR dirR' : Bool} {q q' : RawQ} {l r l' r' : List Bool}
    (h : symStepB dirR q l r = some (dirR', q', l', r')) (R : ListBlank (Fin 2)) :
    step target_tm (symCfgB dirR q l r R) = some (symCfgB dirR' q' l' r' R) := by
  cases dirR with
  | true =>
      cases r with
      | nil => nomatch h
      | cons a r_tail =>
          dsimp only [symStepB] at h
          change step target_tm (appendB l default {{rawQFin q}}> (bFin a >> appendB r_tail R)) = _
          rw [headRight_cons, step_tm_cfgB]
          rcases htm : tmTableB q a with _ | ⟨q₂, b, _ | _⟩
          · rw [htm] at h; nomatch h
          · rw [htm] at h; cases h; rfl
          · rw [htm] at h; cases h; dsimp only [symCfgB]; rw [pushBlankB_eq]
  | false =>
      cases l with
      | nil =>
          dsimp only [symStepB] at h
          change step target_tm (default <{{rawQFin q}} appendB r R) = _
          conv_lhs => rw [← zero_cons_default]
          change step target_tm ((bFin false >> appendB [] default) <{{rawQFin q}} appendB r R) = _
          rw [headLeft_cons, step_tm_cfgB]
          rcases htm : tmTableB q false with _ | ⟨q₂, b, _ | _⟩
          · rw [htm] at h; nomatch h
          · rw [htm] at h; cases h; rfl
          · rw [htm] at h; cases h; dsimp only [symCfgB]; rw [pushBlankB_eq]
      | cons a l_tail =>
          dsimp only [symStepB] at h
          change step target_tm ((bFin a >> appendB l_tail default) <{{rawQFin q}} appendB r R) = _
          rw [headLeft_cons, step_tm_cfgB]
          rcases htm : tmTableB q a with _ | ⟨q₂, b, _ | _⟩
          · rw [htm] at h; nomatch h
          · rw [htm] at h; cases h; rfl
          · rw [htm] at h; cases h; dsimp only [symCfgB]; rw [pushBlankB_eq]

private def symRunB : ℕ → Bool → RawQ → List Bool → List Bool →
    Option (Bool × RawQ × List Bool × List Bool)
  | 0, dirR, q, l, r => some (dirR, q, l, r)
  | n + 1, dirR, q, l, r =>
      match symStepB dirR q l r with
      | none => none
      | some (d', q', l', r') => symRunB n d' q' l' r'

private lemma symRunB_sound (n : ℕ) {dirR dirR' : Bool} {q q' : RawQ}
    {l r l' r' : List Bool}
    (h : symRunB n dirR q l r = some (dirR', q', l', r')) (R : ListBlank (Fin 2)) :
    (symCfgB dirR q l r R) [target_tm]⊢^{n} (symCfgB dirR' q' l' r' R) := by
  induction n generalizing dirR q l r with
  | zero => cases h; exact mstep_0 _
  | succ n ih =>
      unfold symRunB at h
      rcases hs : symStepB dirR q l r with _ | ⟨d₁, qₐ, l₁, r₁⟩
      · rw [hs] at h; nomatch h
      · rw [hs] at h
        exact mstep_cons (symStepB_sound hs R) (ih h)

private def symEqB (x y : Bool × RawQ × List Bool × List Bool) : Bool :=
  x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 && x.2.2.2 == y.2.2.2

private lemma symRunB_eq {n : ℕ} {dirR : Bool} {q : RawQ} {l r : List Bool}
    {target : Bool × RawQ × List Bool × List Bool}
    (h : (match symRunB n dirR q l r with | some res => symEqB res target | none => false) = true) :
    symRunB n dirR q l r = some target := by
  cases hr : symRunB n dirR q l r with
  | none => simp [hr] at h
  | some res =>
      simp only [hr] at h
      rcases res with ⟨d1, qa, l1, r1⟩
      rcases target with ⟨d2, qb, l2, r2⟩
      simp only [symEqB, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      rfl

private def specialInitLB : List Bool := [false, true, true, false, true, true, false, true, true, false, true, true]
private def specialInitRB : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false]
private def specialMidLB  : List Bool := [true, false, true, true, false, true, true]
private def specialMidRB  : List Bool := [false, false, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false]
private def specialExpRB  : List Bool := [false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true]

private lemma symRun_special_a :
    symRunB 233 false .q5 specialInitLB specialInitRB =
      some (false, .q0, specialMidLB, specialMidRB) :=
  symRunB_eq rfl

private lemma symRun_special_b :
    symRunB 233 false .q0 specialMidLB specialMidRB =
      some (false, .q4, [], specialExpRB) :=
  symRunB_eq rfl

private lemma tm_mAL_L011_3_special (R : ListBlank (Fin 2)) :
    ((appendB specialInitLB (default : ListBlank (Fin 2)) <{{5}} appendB specialInitRB R)
      [target_tm]⊢^{467}
      ((default : ListBlank (Fin 2)) {{1}}> appendB specialExpRB R)) ∧
    GSFinalStepDir target_tm
      (appendB specialInitLB (default : ListBlank (Fin 2)) <{{5}} appendB specialInitRB R)
      467 Dir.right := by
  have ha : (appendB specialInitLB default <{{5}} appendB specialInitRB R) [target_tm]⊢^{233}
      (appendB specialMidLB default <{{0}} appendB specialMidRB R) :=
    symRunB_sound 233 symRun_special_a R
  have hb : (appendB specialMidLB default <{{0}} appendB specialMidRB R) [target_tm]⊢^{233}
      ((default : ListBlank (Fin 2)) <{{4}} appendB specialExpRB R) :=
    symRunB_sound 233 symRun_special_b R
  have h466 := mstep_add ha hb
  have hlast_raw : step target_tm ((default : ListBlank (Fin 2)) <{{4}} appendB specialExpRB R) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> appendB specialExpRB R) := raw_E0 _ _
  have hlast : step target_tm ((default : ListBlank (Fin 2)) <{{4}} appendB specialExpRB R) =
      some ((default : ListBlank (Fin 2)) {{1}}> appendB specialExpRB R) := by
    rw [zero_cons_default] at hlast_raw; exact hlast_raw
  have h467 := mstep_add h466 (mstep_cons hlast (mstep_0 _))
  have hn1 : (233 + 233) + (0 + 1) = 467 := by omega
  have hn2 : 233 + 233 = 467 - 1 := by omega
  rw [hn1] at h467
  rw [hn2] at h466
  exact ⟨h467, (default : ListBlank (Fin 2)) <{{4}} appendB specialExpRB R, h466, rfl⟩

private lemma halt_mCR_001 (L R : ListBlank (Fin 2)) :
    ∃ cfg_h, ((L {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{2} cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : step target_tm (L {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R)) := step_headR (raw_C0 _ _)
  refine ⟨(((1 : Fin 2) >> (1 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R)),
    mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ?_⟩
  rw [headRight_cons, raw_D1]; rfl

private lemma halt_mCR_0_111 (L R : ListBlank (Fin 2)) :
    ∃ cfg_h, ((((0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) [target_tm]⊢^{6} cfg_h) ∧
      (step target_tm cfg_h).isNone := by
  have h1 : step target_tm (((0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  rcases halt_mCR_001 ((1 : Fin 2) >> L) R with ⟨cfg_h, hm2, hnone⟩
  have s2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> R)) := step_headR (raw_A1 _ _)
  have s3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  have s4 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) =
      some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A0 _ _)
  exact ⟨cfg_h, mstep_cons h1 (mstep_cons s2 (mstep_cons s3 (mstep_cons s4 hm2))), hnone⟩


-- ============================================================================
-- Section 8: `jblu_LR`, `one_sided_word_stack_halt_sound`, & `one_sided_word_stack_step_sound`
-- ============================================================================

private lemma jblu_LR (m₁ m₂ : StackMode)
    (L₁ L₂ : List (TokL × ℕ)) (R₁ R₂ : List (TokR × ℕ)) (n : ℕ)
    (hn : 1 ≤ n)
    (rdL wrL rdR wrR : ℕ) (pL pR : Bool)
    (huL : HalfUpdate specL L₁ L₂ rdL wrL pL)
    (huR : HalfUpdate specR R₁ R₂ rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16)
    (hwr : wrL + wrR ≤ n + 16)
    (hboth : ¬ ((pL = true ∧ ¬ guardedStackBitLen specL L₁ < guardedStackBitLen specL L₂) ∧
                (pR = true ∧ ¬ guardedStackBitLen specR R₁ < guardedStackBitLen specR R₂)))
    (hsame : modeIsRight m₁ = modeIsRight m₂ →
      if modeIsRight m₁ = true then
        (L₂ = [] ∨ guardedStackBitLen specL L₁ ≤ guardedStackBitLen specL L₂) ∧ pR = false
      else
        (R₂ = [] ∨ guardedStackBitLen specR R₁ ≤ guardedStackBitLen specR R₂) ∧ pL = false)
    (hpL : pL = true → guardedStackBitLen specL L₁ < guardedStackBitLen specL L₂ ∨
      (modeIsRight m₁ = false ∧ modeIsRight m₂ = true ∧
        guardedStackBitLen specL L₁ + guardedStackBitLen specR R₁ ≤
          guardedStackBitLen specL L₂ + guardedStackBitLen specR R₂))
    (hpR : pR = true → guardedStackBitLen specR R₁ < guardedStackBitLen specR R₂ ∨
      (modeIsRight m₁ = true ∧ modeIsRight m₂ = false ∧
        guardedStackBitLen specL L₁ + guardedStackBitLen specR R₁ ≤
          guardedStackBitLen specL L₂ + guardedStackBitLen specR R₂)) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) L₁) (gsEffCushionLen specR (modePfxR m₁) R₁)
      (gsEffCushionLen specL (modePfxL m₂) L₂) (gsEffCushionLen specR (modePfxR m₂) R₂)
      L₁ L₂ R₁ R₂ n := by
  have hc1 : gsEffCushionLen specL (modePfxL m₁) L₁ = 0 := rfl
  have hc2 : gsEffCushionLen specR (modePfxR m₁) R₁ = 0 := rfl
  have hc3 : gsEffCushionLen specL (modePfxL m₂) L₂ = 0 := rfl
  have hc4 : gsEffCushionLen specR (modePfxR m₂) R₂ = 0 := rfl
  rw [hc1, hc2, hc3, hc4]
  refine ⟨hn, rdL, wrL, rdR, wrR, pL, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.zero_add]; exact hboth
  · intro hm
    have hs := hsame hm
    cases hmr : modeIsRight m₁ with
    | true =>
        simp only [hmr, ↓reduceIte, Nat.zero_add] at hs ⊢
        exact hs
    | false =>
        simp only [hmr, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hs ⊢
        exact hs
  · intro hp
    rcases hpL hp with hlt | ⟨h1, h2, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1, h2, by omega⟩
  · intro hp
    rcases hpR hp with hlt | ⟨h1, h2, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1, h2, by omega⟩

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

private def matchSpecialMAL (L : List (TokL × ℕ)) (f1 : TokR × ℕ) (rs2 : List (TokR × ℕ)) :
    Option (ℕ × List (TokR × ℕ)) :=
  match L, f1, rs2 with
  | [(.L011, 3)], (.R01, 8), (.R0, d2 + 11) :: rs => some (d2, rs)
  | _, _, _ => none

private lemma matchSpecialMAL_some {L f1 rs2 d2 rs}
    (h : matchSpecialMAL L f1 rs2 = some (d2, rs)) :
    L = [(.L011, 3)] ∧ f1 = (.R01, 8) ∧ rs2 = (.R0, d2 + 11) :: rs := by
  unfold matchSpecialMAL at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · nomatch h

private def rAfterMAL (f1 : TokR × ℕ) (rs2 : List (TokR × ℕ)) : Option (List (TokR × ℕ)) :=
  match f1 with
  | (.R01, d1) => some ((.R1, 0) :: decR01 d1 rs2)
  | (.R0, d1) => some (decR0 d1 rs2)
  | (.R1, _) => none

private def stepStackMALGen (L : List (TokL × ℕ)) (f1 : TokR × ℕ) (rs2 : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match rAfterMAL f1 rs2 with
  | none => none
  | some rAfter =>
      match L with
      | [] => some ⟨.mBL, [], pushR0Many 3 rAfter⟩
      | (.L1, d) :: ls =>
          if (d + 1) % 2 = 0 then
            some ⟨.mAL, ls, pushR10Many ((d + 1) / 2) ((.R1, 0) :: f1 :: rs2)⟩
          else
            some ⟨.mCR, ls, pushR0One (pushR10Many (d / 2) ((.R1, 0) :: f1 :: rs2))⟩
      | (.L01, 0) :: ls => some ⟨.mBL, pushL1 1 ls, pushR0Many 3 rAfter⟩
      | (.L01, d' + 1) :: ls => some ⟨.mCR, pushL1 2 (decL01 d' ls), pushR0Many 4 rAfter⟩
      | (.L011, 0) :: ls => some ⟨.mBL, pushL1 2 ls, pushR0Many 3 rAfter⟩
      | (.L011, d' + 1) :: ls => some ⟨.mCR, pushL1 3 (decL011 d' ls), pushR0Many 5 rAfter⟩

private lemma stepStack_mAL_of_not_special (L : List (TokL × ℕ)) (f1 : TokR × ℕ) (rs2 : List (TokR × ℕ))
    (hsp : matchSpecialMAL L f1 rs2 = none) :
    stepStack ⟨.mAL, L, (.R1, 0) :: f1 :: rs2⟩ = stepStackMALGen L f1 rs2 := by
  cases L with
  | nil => rfl
  | cons a ls =>
      rcases a with ⟨ta, da⟩
      cases ta with
      | L1 => rfl
      | L01 => rfl
      | L011 =>
          match da with
          | 0 => rfl | 1 => rfl | 2 => rfl | _ + 4 => rfl
          | 3 =>
              cases ls with
              | cons _ _ => rfl
              | nil =>
                  rcases f1 with ⟨tf1, df1⟩
                  cases tf1 with
                  | R0 => rfl
                  | R1 => rfl
                  | R01 =>
                      match df1 with
                      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
                      | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | _ + 9 => rfl
                      | 8 =>
                          cases rs2 with
                          | nil => rfl
                          | cons g _ =>
                              rcases g with ⟨tg, dg⟩
                              cases tg with
                              | R1 => rfl
                              | R01 => rfl
                              | R0 =>
                                  match dg with
                                  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
                                  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
                                  | 8 => rfl | 9 => rfl | 10 => rfl
                                  | _ + 11 => nomatch hsp

private lemma stepStackMALGen_ne_none (L : List (TokL × ℕ)) (f1 : TokR × ℕ) (rs2 : List (TokR × ℕ))
    (hvR : validR ((.R1, 0) :: f1 :: rs2) = true)
    (hn : stepStackMALGen L f1 rs2 = none) : False := by
  unfold stepStackMALGen rAfterMAL at hn
  rcases f1 with ⟨tf1, _⟩
  cases tf1 with
  | R1 => nomatch hvR
  | R01 =>
      dsimp only at hn
      cases L with
      | nil => nomatch hn
      | cons fl _ =>
          rcases fl with ⟨tl, dl⟩
          cases tl with
          | L1 => dsimp only at hn; split at hn <;> nomatch hn
          | L01 => cases dl <;> nomatch hn
          | L011 => cases dl <;> nomatch hn
  | R0 =>
      dsimp only at hn
      cases L with
      | nil => nomatch hn
      | cons fl _ =>
          rcases fl with ⟨tl, dl⟩
          cases tl with
          | L1 => dsimp only at hn; split at hn <;> nomatch hn
          | L01 => cases dl <;> nomatch hn
          | L011 => cases dl <;> nomatch hn

-- Halting soundness (`stepStack s = none` -> halts within `6 ≤ 64` raw steps)
theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  intro ⟨m, L, R⟩ hv hnone
  have ⟨hhd, hvL, hvR⟩ := (evalValid_iff ⟨m, L, R⟩).mp hv
  dsimp only at hhd hvL hvR
  cases m with
  | mBL =>
      cases L with
      | nil => nomatch hnone
      | cons f ls => rcases f with ⟨t, d⟩; cases t <;> nomatch hnone
  | mAL =>
      cases R with
      | nil => nomatch hhd
      | cons r0 rs1 =>
          rcases r0 with ⟨tr0, dr0⟩
          cases tr0 with
          | R0 => nomatch hhd
          | R01 => nomatch hhd
          | R1 =>
              cases dr0 with
              | succ _ => nomatch hhd
              | zero =>
                  cases rs1 with
                  | nil => nomatch hhd
                  | cons f1 rs2 =>
                      rcases hsp : matchSpecialMAL L f1 rs2 with _ | ⟨d2, rs⟩
                      · rw [stepStack_mAL_of_not_special L f1 rs2 hsp] at hnone
                        exact False.elim (stepStackMALGen_ne_none L f1 rs2 hvR hnone)
                      · obtain ⟨rfl, rfl, rfl⟩ := matchSpecialMAL_some hsp
                        nomatch hnone
  | mCR =>
      cases R with
      | nil => nomatch hnone
      | cons fR rs =>
          rcases fR with ⟨tR, dR⟩
          cases tR with
          | R01 =>
              cases rs with
              | nil => simp [stepStack] at hnone
              | cons g rs2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R01 => nomatch hvR
                  | R1 => cases dR <;> simp [stepStack] at hnone
                  | R0 =>
                      match dg with
                      | 0 => simp [stepStack] at hnone
                      | 1 => simp [stepStack] at hnone
                      | d2' + 2 =>
                          obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head (validR_tail hvR)
                          simp [stepStack] at hnone
          | R0 =>
              cases dR with
              | zero =>
                  obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hvR
                  rcases halt_mCR_001 (encGuardedHalf specL L) (encGuardedHalf specR (decR01 k rs3)) with ⟨cfg_h, hm, hst⟩
                  refine ⟨2, cfg_h, by decide, ?_, hst⟩
                  dsimp only [evalStackCfg]; rw [encR_cons_R0, encR_cons_R01_dec]; exact hm
              | succ z' =>
                  obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hvR
                  simp [stepStack] at hnone
          | R1 =>
              match dR with
              | 0 =>
                  cases rs with
                  | nil => simp [stepStack] at hnone
                  | cons g rs2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | R1 => nomatch hvR
                      | R01 => simp [stepStack] at hnone
                      | R0 =>
                          match dg with
                          | 0 => simp [stepStack] at hnone
                          | 1 => simp [stepStack] at hnone
                          | d2' + 2 =>
                              obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head (validR_tail hvR)
                              simp [stepStack] at hnone
              | 1 => simp [stepStack] at hnone
              | d' + 2 =>
                  cases L with
                  | nil => simp [stepStack] at hnone
                  | cons fL ls =>
                      rcases fL with ⟨tL, dL⟩
                      cases tL with
                      | L1 => simp [stepStack] at hnone
                      | L01 =>
                          rcases halt_mCR_0_111 ((1 : Fin 2) >> encGuardedHalf specL (decL01 dL ls))
                            ((([1] : List (Fin 2)) ^ d') +> encGuardedHalf specR rs) with ⟨cfg_h, hm, hst⟩
                          refine ⟨6, cfg_h, by decide, ?_, hst⟩
                          simpa [evalStackCfg, encL_cons_L01_dec, encR_cons_R1, lb_pow_1_succ] using hm
                      | L011 =>
                          rcases halt_mCR_0_111 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decL011 dL ls))
                            ((([1] : List (Fin 2)) ^ d') +> encGuardedHalf specR rs) with ⟨cfg_h, hm, hst⟩
                          refine ⟨6, cfg_h, by decide, ?_, hst⟩
                          simpa [evalStackCfg, encL_cons_L011_dec, encR_cons_R1, lb_pow_1_succ] using hm

-- Helpers for `step_sound`

private lemma pushR01_1_decR01 (d : ℕ) {rest : List (TokR × ℕ)}
    (hv : validR ((.R01, d) :: rest) = true) :
    pushR01 1 (decR01 d rest) = (.R01, d) :: rest := by
  cases d with
  | zero =>
      cases rest with
      | nil => rfl
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R01 => nomatch hv
          | R0 => rfl
          | R1 => rfl
  | succ d' => simp [decR01, pushR01]

private lemma pushR1_1_ne_nil (xs : List (TokR × ℕ)) : pushR1 1 xs ≠ [] := by
  cases xs with
  | nil => simp [pushR1]
  | cons f rest => rcases f with ⟨t, d⟩; cases t <;> simp [pushR1]

private lemma pushR0Many_ne_nil_of_ne_nil (n : ℕ) {xs : List (TokR × ℕ)} (hne : xs ≠ []) :
    pushR0Many n xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons f rest =>
      cases n with
      | zero => simp [pushR0Many]
      | succ n' =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => simp [pushR0Many]
          | R01 => simp [pushR0Many]
          | R1 =>
              cases n' with
              | zero =>
                  cases d with
                  | zero =>
                      simp only [pushR0Many]
                      cases rest with
                      | nil => simp [pushR01]
                      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> simp [pushR01]
                  | succ _ => simp [pushR0Many]
              | succ _ => cases d <;> simp [pushR0Many]

private lemma bounceAfterR0_valid_and_enc (L : List (TokL × ℕ)) (z k : ℕ) (rs3 : List (TokR × ℕ))
    (hvL : validL L = true) (hvk : validR ((.R01, k) :: rs3) = true) :
    evalOneSidedValid guardSpec (bounceAfterR0 L z k rs3) = true ∧
      evalStackCfg (bounceAfterR0 L z k rs3) =
        (encGuardedHalf specL L <{{5}}
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
            ((([0] : List (Fin 2)) ^ z) +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3))))) := by
  have hv_dec : validR (decR01 k rs3) = true := validR_decR01 k hvk
  have hv_t1 : validR (pushR1 1 (decR01 k rs3)) = true := validR_pushR1 1 hv_dec
  have hv_az : validR (pushR0Many z (pushR1 1 (decR01 k rs3))) = true := validR_pushR0Many z hv_t1
  have hv_p1 : validR (pushR1 1 (pushR0Many z (pushR1 1 (decR01 k rs3)))) = true := validR_pushR1 1 hv_az
  have hv_out : validR (pushR10Many 1 (pushR1 1 (pushR0Many z (pushR1 1 (decR01 k rs3))))) = true :=
    validR_pushR10Many 1 hv_p1
  have hne_p1 : pushR1 1 (pushR0Many z (pushR1 1 (decR01 k rs3))) ≠ [] := pushR1_1_ne_nil _
  have hhd_out : headR .mAL (pushR10Many 1 (pushR1 1 (pushR0Many z (pushR1 1 (decR01 k rs3))))) = true := by
    cases hp : pushR1 1 (pushR0Many z (pushR1 1 (decR01 k rs3))) with
    | nil => exact absurd hp hne_p1
    | cons g r =>
        rw [← hp]
        exact headR_mAL_pushR10Many_pos 0 (hp ▸ pushR01_pushR0One_ne_nil_of_cons 0 g r)
  refine ⟨(evalValid_iff _).mpr ⟨hhd_out, hvL, hv_out⟩, ?_⟩
  simp only [bounceAfterR0, evalStackCfg, encR_pushR10Many, encR_pushR1, encR_pushR0Many]
  rfl

private lemma bounceAfterR0_R_forms (L : List (TokL × ℕ)) (k : ℕ) (rs3 : List (TokR × ℕ))
    (hvk : validR ((.R01, k) :: rs3) = true) :
    (bounceAfterR0 L 0 k rs3).R = (.R1, 0) :: (.R01, 0) :: pushR1 1 (decR01 k rs3) ∧
    (bounceAfterR0 L 1 k rs3).R = (.R1, 0) :: (.R01, k + 1) :: rs3 ∧
    ∀ z'', (bounceAfterR0 L (z'' + 2) k rs3).R =
      (.R1, 0) :: (.R01, 0) :: (.R0, z'') :: (.R01, k) :: rs3 := by
  have hv_dec : validR (decR01 k rs3) = true := validR_decR01 k hvk
  refine ⟨?_, ?_, fun z'' => ?_⟩
  · apply encR_inj (validR_pushR10Many 1 (validR_pushR1 1 (validR_pushR0Many 0 (validR_pushR1 1 hv_dec))))
    · have hv1 : validR (pushR1 1 (decR01 k rs3)) = true := validR_pushR1 1 hv_dec
      have hhd1 : ∃ d1 r1, pushR1 1 (decR01 k rs3) = (.R1, d1) :: r1 := by
        cases decR01 k rs3 with
        | nil => exact ⟨0, [], rfl⟩
        | cons f r => rcases f with ⟨t, _⟩; cases t <;> exact ⟨_, _, rfl⟩
      obtain ⟨d1, r1, h⟩ := hhd1
      rw [h] at hv1 ⊢
      exact hv1
    · rw [encR_pushR10Many, encR_pushR1, encR_pushR0Many, encR_cons_R1, encR_cons_R01]
      rfl
  · apply encR_inj (validR_pushR10Many 1 (validR_pushR1 1 (validR_pushR0Many 1 (validR_pushR1 1 hv_dec))))
    · cases rs3 with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hvk
    · rw [encR_pushR10Many, encR_pushR1, encR_pushR0Many, encR_pushR1,
          encR_cons_R1, encR_cons_R01_dec]
      dsimp only [decR01]
      rw [encR_cons_R01_dec]
      rfl
  · apply encR_inj (validR_pushR10Many 1 (validR_pushR1 1 (validR_pushR0Many (z'' + 2) (validR_pushR1 1 hv_dec))))
    · exact hvk
    · rw [encR_pushR10Many, encR_pushR1, encR_pushR0Many, encR_pushR1,
          show z'' + 2 = 1 + (z'' + 1) by omega, list_pow_add ([0] : List (Fin 2)) 1 (z'' + 1),
          append_assoc_lb ([0] ^ 1),
          encR_cons_R1, encR_cons_R01, encR_cons_R0, encR_cons_R01_dec, pow0_cons_zero]
      rfl


private lemma huR_bounce_u (L : List (TokL × ℕ)) (u : List (TokR × ℕ)) (z k : ℕ)
    (rs3 : List (TokR × ℕ)) (hvk : validR ((.R01, k) :: rs3) = true) :
    ∃ rdR wrR pR,
      HalfUpdate specR (u ++ ((.R0, z + 1) :: (.R01, k) :: rs3)) (bounceAfterR0 L z k rs3).R rdR wrR pR ∧
      rdR ≤ guardedStackBitLen specR u + 4 ∧
      wrR ≤ 4 ∧
      guardedStackBitLen specR (u ++ ((.R0, z + 1) :: (.R01, k) :: rs3)) =
        guardedStackBitLen specR u + guardedStackBitLen specR (bounceAfterR0 L z k rs3).R := by
  have ⟨hf0, hf1, hf2⟩ := bounceAfterR0_R_forms L k rs3 hvk
  match z with
  | 0 =>
      rw [hf0]
      cases k with
      | zero =>
          have h := hu_prepend_out specR [(.R1, 0), (.R01, 0)]
            (hu_prepend specR (u ++ [(.R0, 1), (.R01, 0)]) (huR_pushR1 1 rs3))
          have hu_eq : (u ++ [(.R0, 1), (.R01, 0)]) ++ rs3 = u ++ ((.R0, 1) :: (.R01, 0) :: rs3) := by simp
          rw [hu_eq] at h
          refine ⟨guardedStackBitLen specR (u ++ [(.R0, 1), (.R01, 0)]) + 0,
            guardedStackBitLen specR [(.R1, 0), (.R01, 0)] + 1, false,
            by simpa [decR01] using h, ?_, ?_, ?_⟩
          · rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · rw [bitLen_append]; simp [decR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R01, blR_R1, blR_pushR1]; omega
      | succ k' =>
          have hdec : pushR1 1 (decR01 (k' + 1) rs3) = (.R1, 0) :: (.R01, k') :: rs3 := rfl
          rw [hdec]
          refine ⟨guardedStackBitLen specR (u ++ [(.R0, 1)]) + 2, 4, decide (2 ≤ k' + 1),
            Or.inr ⟨u ++ [(.R0, 1)], [(.R1, 0), (.R01, 0), (.R1, 0)], .R01, k' + 1, k', rs3,
              by simp, rfl, by decide, ?_, ?_, ?_⟩, ?_, by omega, ?_⟩
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
          · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
          · rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R01, blR_R1]; omega
  | 1 =>
      rw [hf1]
      refine ⟨guardedStackBitLen specR (u ++ [(.R0, 2)]) + 0, 3, false,
        Or.inr ⟨u ++ [(.R0, 2)], [(.R1, 0)], .R01, k, k + 1, rs3,
          by simp, rfl, by decide, ?_, ?_, ?_⟩, ?_, by omega, ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · exact (decide_eq_false (by omega)).symm
      · rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R01, blR_R1]; omega
  | z'' + 2 =>
      rw [hf2 z'']
      refine ⟨guardedStackBitLen specR u + 3, 3, decide (2 ≤ z'' + 3),
        Or.inr ⟨u, [(.R1, 0), (.R01, 0)], .R0, z'' + 3, z'', (.R01, k) :: rs3,
          rfl, rfl, by decide, ?_, ?_, ?_⟩, ?_, by omega, ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      · omega
      · rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R01, blR_R1]; omega

private lemma huR_mAL_rAfter (m : ℕ) (hm : 3 ≤ m) (f1 : TokR × ℕ) (rs2 : List (TokR × ℕ))
    (hvR : validR ((.R1, 0) :: f1 :: rs2) = true) :
    ∃ rAfter : List (TokR × ℕ),
      rAfterMAL f1 rs2 = some rAfter ∧
      validR (pushR0Many m rAfter) = true ∧
      encGuardedHalf specR ((.R1, 0) :: f1 :: rs2) =
        (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rAfter ∧
      ∃ rdR wrR,
        HalfUpdate specR ((.R1, 0) :: f1 :: rs2) (pushR0Many m rAfter) rdR wrR false ∧
        rdR ≤ 2 ∧ wrR ≤ m ∧
        guardedStackBitLen specR ((.R1, 0) :: f1 :: rs2) <
          guardedStackBitLen specR (pushR0Many m rAfter) := by
  have hvf1 : validR (f1 :: rs2) = true := validR_tail hvR
  obtain ⟨m'', rfl⟩ : ∃ m'', m = m'' + 3 := ⟨m - 3, by omega⟩
  rcases f1 with ⟨tf1, d1⟩
  cases tf1 with
  | R1 => nomatch hvR
  | R01 =>
      have hpm : pushR0Many (m'' + 3) ((.R1, 0) :: decR01 d1 rs2) =
          (.R0, m'' + 1) :: (.R01, d1) :: rs2 := by
        change (.R0, m'' + 1) :: pushR01 1 (decR01 d1 rs2) = _
        rw [pushR01_1_decR01 d1 hvf1]
      refine ⟨(.R1, 0) :: decR01 d1 rs2, rfl,
        by rw [hpm]; exact hvf1,
        by rw [encR_cons_R1, encR_cons_R01_dec, encR_cons_R1]; rfl,
        ?_⟩
      rw [hpm]
      refine ⟨1, m'' + 2, Or.inl ⟨[(.R1, 0)], [(.R0, m'' + 1)], (.R01, d1) :: rs2, rfl, rfl, rfl, ?_, rfl⟩,
        by omega, by omega, ?_⟩
      · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]; omega
  | R0 =>
      obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hvf1
      have hvk : validR ((.R01, k) :: rs3) = true := validR_tail hvf1
      refine ⟨decR0 d1 ((.R01, k) :: rs3), rfl,
        validR_pushR0Many (m'' + 3) (validR_decR0 d1 hvf1), ?_, ?_⟩
      · rw [encR_cons_R1, encR_cons_R0_dec]; rfl
      · cases d1 with
        | zero =>
            have hpm : pushR0Many (m'' + 3) (decR0 0 ((.R01, k) :: rs3)) =
                (.R0, m'' + 2) :: (.R01, k) :: rs3 := rfl
            rw [hpm]
            refine ⟨2, m'' + 3,
              Or.inl ⟨[(.R1, 0), (.R0, 0)], [(.R0, m'' + 2)], (.R01, k) :: rs3, rfl, rfl, rfl, ?_, rfl⟩,
              by omega, by omega, ?_⟩
            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
            · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]; omega
        | succ d1' =>
            have hpm : pushR0Many (m'' + 3) (decR0 (d1' + 1) ((.R01, k) :: rs3)) =
                (.R0, d1' + m'' + 3) :: (.R01, k) :: rs3 := rfl
            rw [hpm]
            refine ⟨1, m'' + 2,
              Or.inr ⟨[(.R1, 0)], [], .R0, d1' + 1, d1' + m'' + 3, (.R01, k) :: rs3, rfl, rfl, by decide, ?_, ?_, ?_⟩,
              by omega, by omega, ?_⟩
            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
            · exact (decide_eq_false (by omega)).symm
            · simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]; omega

-- `mBL` step soundness
private lemma step_sound_mBL (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepStack ⟨.mBL, L, R⟩ = some s') :
    StepSoundProp ⟨.mBL, L, R⟩ s' := by
  cases L with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have htm := tm_mBL_nil (encGuardedHalf specR R)
      refine ⟨(evalValid_iff _).mpr ⟨rfl, rfl, hvR⟩, 1, ?_, (fun hf _ => nomatch hf), (fun _ _ => ?_), ?_⟩
      · exact jblu_LR .mBL .mCR [] [(.L1, 0)] R R 1 (by omega) 0 1 0 0 false false
          (Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩) (hu_id specR R)
          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
          (fun hf => nomatch hf) (fun hf => nomatch hf)
      · simpa [evalStackCfg, encL_nil] using htm.2
      · dsimp only [evalStackCfg]; rw [encL_nil, encL_cons_L1]; exact htm.1
  | cons fL ls =>
      rcases fL with ⟨tL, d⟩
      cases tL with
      | L1 =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ := huR_pushR0Many (d + 1) R
          refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_tail hvL, validR_pushR0Many (d + 1) hvR⟩,
            d + 1, ?_, (fun hf _ => nomatch hf), (fun _ hf => nomatch hf), ?_⟩
          · refine jblu_LR .mBL .mBL ((.L1, d) :: ls) ls R (pushR0Many (d + 1) R) (d + 1) (by omega)
              (d + 1) 0 rdR wrR false pR
              (by simpa [blL_L1] using hu_pop_head specL (.L1, d) ls) huR
              (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
              (fun _ => ⟨blR_pushR0Many_nondec (d + 1) R, rfl⟩)
              (fun hf => nomatch hf) (fun hp => Or.inl (hpR hp))
          · simpa [evalStackCfg, encL_cons_L1, encR_pushR0Many] using
              walk_mBL_L1 (d + 1) (encGuardedHalf specL ls) (encGuardedHalf specR R)
      | L01 =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have ⟨rdL, wrL, pL, huL, hrdL, hwrL, hbleq⟩ := huL_L01_pushL1_2 d ls
          have htm := tm_mBL_0 ((1 : Fin 2) >> encGuardedHalf specL (decL01 d ls)) (encGuardedHalf specR R)
          refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 (validL_decL01 d hvL), hvR⟩,
            1, ?_, (fun hf _ => nomatch hf), (fun _ _ => ?_), ?_⟩
          · refine jblu_LR .mBL .mCR ((.L01, d) :: ls) (pushL1 2 (decL01 d ls)) R R 1 (by omega)
              rdL wrL 0 0 pL false huL (hu_id specR R)
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun hp => Or.inr ⟨rfl, rfl, by rw [hbleq hp]⟩) (fun hf => nomatch hf)
          · simpa [evalStackCfg, encL_cons_L01_dec] using htm.2
          · dsimp only [evalStackCfg]; rw [encL_cons_L01_dec, encL_pushL1]; exact htm.1
      | L011 =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have ⟨rdL, wrL, pL, huL, hrdL, hwrL, hbleq⟩ := huL_L011_pushL1_3 d ls
          have htm := tm_mBL_0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decL011 d ls)) (encGuardedHalf specR R)
          refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 3 (validL_decL011 d hvL), hvR⟩,
            1, ?_, (fun hf _ => nomatch hf), (fun _ _ => ?_), ?_⟩
          · refine jblu_LR .mBL .mCR ((.L011, d) :: ls) (pushL1 3 (decL011 d ls)) R R 1 (by omega)
              rdL wrL 0 0 pL false huL (hu_id specR R)
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun hp => Or.inr ⟨rfl, rfl, by rw [hbleq hp]⟩) (fun hf => nomatch hf)
          · simpa [evalStackCfg, encL_cons_L011_dec] using htm.2
          · dsimp only [evalStackCfg]; rw [encL_cons_L011_dec, encL_pushL1]; exact htm.1


private lemma pow1_2mul (k : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (2 * k)) +> t = (([1, 1] : List (Fin 2)) ^ k) +> t := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, list_pow_add, append_assoc_lb, ih,
        list_pow_succ_left, append_assoc_lb]
      rfl

private lemma pow1_2mul_succ (k : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (2 * k + 1)) +> t =
      (([1, 1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> t) := by
  rw [list_pow_add, append_assoc_lb, pow1_2mul]; rfl

private lemma one_cons_pow01 (k : ℕ) (t : ListBlank (Fin 2)) :
    (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ k) +> t) =
      (([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [lb_pow_01_succ, ih, lb_pow_10_succ]

-- Special 467-step `mAL` branch
private lemma step_sound_mAL_special (d2 : ℕ) (rs : List (TokR × ℕ))
    (hvR : validR ((.R1, 0) :: (.R01, 8) :: (.R0, d2 + 11) :: rs) = true) :
    let pfxFrames : List (TokR × ℕ) :=
      [(.R01, 2), (.R0, 0), (.R01, 2), (.R0, 0), (.R01, 4), (.R0, 0)]
    StepSoundProp
      ⟨.mAL, [(.L011, 3)], (.R1, 0) :: (.R01, 8) :: (.R0, d2 + 11) :: rs⟩
      ⟨.mCR, [], pfxFrames ++ pushR01 9 (pushR0Many d2 rs)⟩ := by
  intro pfxFrames
  have hvR0 : validR ((.R0, d2 + 11) :: rs) = true := validR_tail (validR_tail hvR)
  obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hvR0
  have hvk : validR ((.R01, k) :: rs3) = true := validR_tail hvR0
  have hv_tail : validR (pushR01 9 (pushR0Many d2 ((.R01, k) :: rs3))) = true :=
    validR_pushR01 9 (validR_pushR0Many d2 hvk)
  have hhd_R01 : ∃ a r2, pushR01 9 (pushR0Many d2 ((.R01, k) :: rs3)) = (.R01, a) :: r2 := by
    cases d2 with
    | zero => exact ⟨k + 9, rs3, rfl⟩
    | succ d2' => exact ⟨8, (.R0, d2') :: (.R01, k) :: rs3, rfl⟩
  have hv_outR : validR (pfxFrames ++ pushR01 9 (pushR0Many d2 ((.R01, k) :: rs3))) = true := by
    obtain ⟨a, r2, heq⟩ := hhd_R01
    rw [heq] at hv_tail ⊢
    exact hv_tail
  have htm := tm_mAL_L011_3_special ((([0] : List (Fin 2)) ^ d2) +> encGuardedHalf specR ((.R01, k) :: rs3))
  have henc_in : evalStackCfg ⟨.mAL, [(.L011, 3)], (.R1, 0) :: (.R01, 8) :: (.R0, d2 + 11) :: (.R01, k) :: rs3⟩ =
      (appendB specialInitLB (default : ListBlank (Fin 2)) <{{5}}
        appendB specialInitRB ((([0] : List (Fin 2)) ^ d2) +> encGuardedHalf specR ((.R01, k) :: rs3))) := by
    dsimp only [evalStackCfg]
    rw [encL_cons_L011, encL_nil, encR_cons_R1, encR_cons_R01, encR_cons_R0,
        show d2 + 11 + 1 = 12 + d2 by omega, list_pow_add ([0] : List (Fin 2)) 12 d2,
        append_assoc_lb ([0] ^ 12), ← append_assoc_lb, ← append_assoc_lb]
    have hL_eq : (([0, 1, 1] : List (Fin 2)) ^ 4) = specialInitLB.map bFin := rfl
    have hR_eq : (([1] : List (Fin 2)) ^ 1 ++ ([0, 1] : List (Fin 2)) ^ 9 ++ ([0] : List (Fin 2)) ^ 12) =
        specialInitRB.map bFin := rfl
    rw [hL_eq, hR_eq, map_bFin_append, map_bFin_append]
  have henc_out : evalStackCfg ⟨.mCR, [], pfxFrames ++ pushR01 9 (pushR0Many d2 ((.R01, k) :: rs3))⟩ =
      ((default : ListBlank (Fin 2)) {{1}}>
        appendB specialExpRB ((([0] : List (Fin 2)) ^ d2) +> encGuardedHalf specR ((.R01, k) :: rs3))) := by
    dsimp only [pfxFrames, List.cons_append, List.nil_append, evalStackCfg]
    rw [encL_nil, encR_cons_R01, encR_cons_R0, encR_cons_R01, encR_cons_R0, encR_cons_R01, encR_cons_R0,
        encR_pushR01, encR_pushR0Many,
        ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb,
        ← append_assoc_lb, ← append_assoc_lb, ← append_assoc_lb]
    have hExp_eq : (([0, 1] : List (Fin 2)) ^ 3 ++ ([0] : List (Fin 2)) ^ 1 ++
        ([0, 1] : List (Fin 2)) ^ 3 ++ ([0] : List (Fin 2)) ^ 1 ++
        ([0, 1] : List (Fin 2)) ^ 5 ++ ([0] : List (Fin 2)) ^ 1 ++
        ([0, 1] : List (Fin 2)) ^ 9) = specialExpRB.map bFin := rfl
    rw [hExp_eq, map_bFin_append]
  refine ⟨(evalValid_iff _).mpr ⟨rfl, rfl, hv_outR⟩, 467, ?_,
    (fun hf _ => nomatch hf), (fun _ _ => by rw [henc_in]; exact htm.2),
    by rw [henc_in, henc_out]; exact htm.1⟩
  have huL : HalfUpdate specL [(.L011, 3)] [] 12 0 false :=
    by simpa [blL_L011] using hu_pop_head specL (.L011, 3) []
  cases d2 with
  | zero =>
      have huR0 := hu_prepend_out specR pfxFrames
        (hu_prepend specR [(.R1, 0), (.R01, 8), (.R0, 11)] (huR_pushR01 9 ((.R01, k) :: rs3)))
      have hbl1 : guardedStackBitLen specR [(.R1, 0), (.R01, 8), (.R0, 11)] + 0 = 31 := rfl
      have hbl2 : guardedStackBitLen specR pfxFrames + 2 * 9 = 43 := rfl
      rw [hbl1, hbl2] at huR0
      exact jblu_LR .mAL .mCR [(.L011, 3)] [] _ _ 467 (by omega) 12 0 31 43 false false
        huL (by simpa [pushR0Many] using huR0)
        (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
        (fun hf => nomatch hf) (fun hf => nomatch hf)
  | succ d2' =>
      have huR1 : HalfUpdate specR ((.R1, 0) :: (.R01, 8) :: (.R0, d2' + 12) :: (.R01, k) :: rs3)
          (pfxFrames ++ pushR01 9 (pushR0Many (d2' + 1) ((.R01, k) :: rs3)))
          31 43 (decide (2 ≤ d2' + 12)) := by
        refine Or.inr ⟨[(.R1, 0), (.R01, 8)], pfxFrames ++ [(.R01, 8)], .R0, d2' + 12, d2',
          (.R01, k) :: rs3, rfl, by simp [pfxFrames, pushR0Many, pushR01], by decide, ?_, ?_, ?_⟩
        · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
        · dsimp [pfxFrames, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
        · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      have hltR : guardedStackBitLen specR ((.R1, 0) :: (.R01, 8) :: (.R0, d2' + 12) :: (.R01, k) :: rs3) <
          guardedStackBitLen specR (pfxFrames ++ pushR01 9 (pushR0Many (d2' + 1) ((.R01, k) :: rs3))) := by
        rw [bitLen_append, blR_pushR01, blR_pushR0Many_cons]
        have hpfx : guardedStackBitLen specR pfxFrames = 25 := rfl
        rw [hpfx]
        simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R01, blR_R0]; omega
      exact jblu_LR .mAL .mCR [(.L011, 3)] [] _ _ 467 (by omega) 12 0 31 43 false (decide (2 ≤ d2' + 12))
        huL huR1 (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
        (fun hf => nomatch hf) (fun _ => Or.inl hltR)

-- General `mAL` branch
private lemma step_sound_mAL_general (L : List (TokL × ℕ)) (f1 : TokR × ℕ) (rs2 : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L = true) (hvR : validR ((.R1, 0) :: f1 :: rs2) = true)
    (hs : stepStackMALGen L f1 rs2 = some s') :
    StepSoundProp ⟨.mAL, L, (.R1, 0) :: f1 :: rs2⟩ s' := by
  unfold stepStackMALGen at hs
  have ⟨rAfter0, hr0, _, _, _⟩ := huR_mAL_rAfter 3 (by omega) f1 rs2 hvR
  rw [hr0] at hs
  dsimp only at hs
  revert hs
  cases L with
  | nil =>
      intro hs; dsimp only at hs; cases Option.some.inj hs
      dsimp only [StepSoundProp]
      obtain ⟨rAfter, hr, hvR_out, hencR, rdR, wrR, huR, hrdR, hwrR, hltR⟩ :=
        huR_mAL_rAfter 3 (by omega) f1 rs2 hvR
      rw [hr0] at hr; cases Option.some.inj hr
      have htm := tm_mAL_nil (encGuardedHalf specR rAfter0)
      refine ⟨(evalValid_iff _).mpr ⟨rfl, rfl, hvR_out⟩, 3, ?_,
        (fun hf _ => nomatch hf), (fun _ hf => nomatch hf), ?_⟩
      · exact jblu_LR .mAL .mBL [] [] ((.R1, 0) :: f1 :: rs2) (pushR0Many 3 rAfter0) 3 (by omega) 0 0 rdR wrR false false
          (hu_id specL []) huR (by omega) (by omega)
          (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
          (fun hf => nomatch hf) (fun hf => nomatch hf)
      · dsimp only [evalStackCfg]; rw [encL_nil, hencR, encR_pushR0Many]; exact htm
  | cons fL ls =>
      rcases fL with ⟨tL, d⟩
      cases tL with
      | L1 =>
          intro hs; dsimp only at hs
          have hv_ls : validL ls = true := validL_tail hvL
          by_cases hev : (d + 1) % 2 = 0
          · rw [if_pos hev] at hs; cases Option.some.inj hs
            dsimp only [StepSoundProp]
            set k := (d + 1) / 2
            have hk1 : 1 ≤ k := by omega
            have hdk : d + 1 = 2 * k := by omega
            have ⟨rdR, wrR, pR, huR, hrdR, hwrR, hpR⟩ :=
              huR_pushR10Many_pos (k - 1) ((.R1, 0) :: f1 :: rs2)
            rw [show k - 1 + 1 = k by omega] at huR hwrR hpR
            have hhd_out : headR .mAL (pushR10Many k ((.R1, 0) :: f1 :: rs2)) = true := by
              rw [show k = (k - 1) + 1 by omega]
              exact headR_mAL_pushR10Many_pos (k - 1) (pushR01_pushR0One_ne_nil_of_cons (k - 1) (.R1, 0) (f1 :: rs2))
            refine ⟨(evalValid_iff _).mpr ⟨hhd_out, hv_ls, validR_pushR10Many k hvR⟩,
              2 * k, ?_, (fun hf _ => nomatch hf), (fun _ hf => nomatch hf), ?_⟩
            · refine jblu_LR .mAL .mAL ((.L1, d) :: ls) ls _ _ (2 * k) (by omega)
                (d + 1) 0 rdR wrR false pR
                (by simpa [blL_L1] using hu_pop_head specL (.L1, d) ls) huR
                (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                (fun _ => ⟨Or.inr (by rw [blR_pushR10Many_cons]; omega), rfl⟩)
                (fun hf => nomatch hf) (fun hp => Or.inl (hpR hp))
            · simp only [evalStackCfg, encL_cons_L1, hdk, pow1_2mul, encR_pushR10Many]
              exact walk_mAL_11 k (encGuardedHalf specL ls) (encGuardedHalf specR ((.R1, 0) :: f1 :: rs2))
          · rw [if_neg hev] at hs; cases Option.some.inj hs
            dsimp only [StepSoundProp]
            set k := d / 2
            have hdk : d + 1 = 2 * k + 1 := by omega
            have ⟨rdR, wrR, huR, hrdR, hwrR⟩ := huR_pushR0One_pushR10Many_R10 k f1 rs2
            have hv_outR : validR (pushR0One (pushR10Many k ((.R1, 0) :: f1 :: rs2))) = true :=
              validR_pushR0One (validR_pushR10Many k hvR)
            have hsw := walk_mAL_11 k ((1 : Fin 2) >> encGuardedHalf specL ls)
              (encGuardedHalf specR ((.R1, 0) :: f1 :: rs2))
            have hodd :
                ((((1 : Fin 2) >> encGuardedHalf specL ls) <{{5}}
                  ((([1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specR ((.R1, 0) :: f1 :: rs2)))
                  [target_tm]⊢^{2}
                  (encGuardedHalf specL ls {{1}}>
                    ((0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specR ((.R1, 0) :: f1 :: rs2))))) ∧
                GSFinalStepDir target_tm
                  (((1 : Fin 2) >> encGuardedHalf specL ls) <{{5}}
                    ((([1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specR ((.R1, 0) :: f1 :: rs2)))
                  2 Dir.right := by
              cases ls with
              | nil => exact tm_mAL_odd_nil _
              | cons g rls =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L1 => nomatch hvL
                  | L01 =>
                      simpa [encL_cons_L01_dec] using
                        tm_mAL_odd_0 ((1 : Fin 2) >> encGuardedHalf specL (decL01 dg rls))
                          ((([1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specR ((.R1, 0) :: f1 :: rs2))
                  | L011 =>
                      simpa [encL_cons_L011_dec] using
                        tm_mAL_odd_0 ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decL011 dg rls))
                          ((([1, 0] : List (Fin 2)) ^ k) +> encGuardedHalf specR ((.R1, 0) :: f1 :: rs2))
            refine ⟨(evalValid_iff _).mpr ⟨rfl, hv_ls, hv_outR⟩, 2 * k + 2, ?_,
              (fun hf _ => nomatch hf),
              (fun _ _ => by
                simp only [evalStackCfg, encL_cons_L1, hdk, pow1_2mul_succ]
                exact gsDir_add (by omega) hsw hodd.2),
              by
                simp only [evalStackCfg, encL_cons_L1, hdk, pow1_2mul_succ, encR_pushR0One, encR_pushR10Many]
                exact mstep_add hsw hodd.1⟩
            exact jblu_LR .mAL .mCR ((.L1, d) :: ls) ls _ _ (2 * k + 2) (by omega)
              (d + 1) 0 rdR wrR false false
              (by simpa [blL_L1] using hu_pop_head specL (.L1, d) ls) huR
              (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun hf => nomatch hf) (fun hf => nomatch hf)
      | L01 =>
          cases d with
          | zero =>
              intro hs; dsimp only at hs; cases Option.some.inj hs
              dsimp only [StepSoundProp]
              obtain ⟨rAfter, hr, hvR_out, hencR, rdR, wrR, huR, hrdR, hwrR, hltR⟩ :=
                huR_mAL_rAfter 3 (by omega) f1 rs2 hvR
              rw [hr0] at hr; cases Option.some.inj hr
              have huL : HalfUpdate specL ((.L01, 0) :: ls) (pushL1 1 ls) 2 1 false :=
                by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L01] using hu_prepend specL [(.L01, 0)] (huL_pushL1 1 ls)
              refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 (validL_tail hvL), hvR_out⟩,
                3, ?_, (fun hf _ => nomatch hf), (fun _ hf => nomatch hf), ?_⟩
              · exact jblu_LR .mAL .mBL ((.L01, 0) :: ls) (pushL1 1 ls) ((.R1, 0) :: f1 :: rs2) (pushR0Many 3 rAfter0) 3 (by omega)
                  2 1 rdR wrR false false huL huR (by omega) (by omega)
                  (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · dsimp only [evalStackCfg]; rw [encL_cons_L01, encL_pushL1, hencR, encR_pushR0Many]
                exact tm_mAL_L01_0 (encGuardedHalf specL ls) (encGuardedHalf specR rAfter0)
          | succ d' =>
              intro hs; dsimp only at hs; cases Option.some.inj hs
              dsimp only [StepSoundProp]
              obtain ⟨rAfter, hr, hvR_out, hencR, rdR, wrR, huR, hrdR, hwrR, _⟩ :=
                huR_mAL_rAfter 4 (by omega) f1 rs2 hvR
              rw [hr0] at hr; cases Option.some.inj hr
              have ⟨rdL, wrL, pL, huL, hrdL, hwrL, hbleq⟩ := huL_L01_succ_pushL1_2 d' ls
              have hblR_eq : guardedStackBitLen specR (pushR0Many 4 rAfter0) =
                  2 + guardedStackBitLen specR ((.R1, 0) :: f1 :: rs2) := by
                rcases f1 with ⟨tf1, d1⟩
                cases tf1 with
                | R1 => nomatch hvR
                | R01 =>
                    dsimp only [rAfterMAL] at hr0; cases Option.some.inj hr0
                    have hpm : pushR0Many 4 ((.R1, 0) :: decR01 d1 rs2) = (.R0, 2) :: (.R01, d1) :: rs2 := by
                      change (.R0, 2) :: pushR01 1 (decR01 d1 rs2) = _
                      rw [pushR01_1_decR01 d1 (validR_tail hvR)]
                    rw [hpm]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]; omega
                | R0 =>
                    obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head (validR_tail hvR)
                    dsimp only [rAfterMAL] at hr0; cases Option.some.inj hr0
                    cases d1 <;> (dsimp only [decR0]; rw [blR_pushR0Many_cons]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]; omega)
              have htm := tm_mAL_L01_succ (encGuardedHalf specL (decL01 d' ls)) (encGuardedHalf specR rAfter0)
              have hencL : encGuardedHalf specL ((.L01, d' + 1) :: ls) =
                  (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decL01 d' ls) := by
                rw [encL_cons_L01, lb_pow_01_succ, ← encL_cons_L01, encL_cons_L01_dec]
              refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 (validL_decL01 d' (by
                  cases ls with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hvL)), hvR_out⟩,
                5, ?_, (fun hf _ => nomatch hf),
                (fun _ _ => by dsimp only [evalStackCfg]; rw [hencL, hencR]; exact htm.2),
                by dsimp only [evalStackCfg]; rw [hencL, encL_pushL1, hencR, encR_pushR0Many]; exact htm.1⟩
              refine jblu_LR .mAL .mCR ((.L01, d' + 1) :: ls) (pushL1 2 (decL01 d' ls))
                ((.R1, 0) :: f1 :: rs2) (pushR0Many 4 rAfter0) 5 (by omega)
                rdL wrL rdR wrR pL false huL huR (by omega) (by omega)
                (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                (fun hp => Or.inr ⟨rfl, rfl, by rw [hbleq hp, hblR_eq]; omega⟩) (fun hf => nomatch hf)
      | L011 =>
          cases d with
          | zero =>
              intro hs; dsimp only at hs; cases Option.some.inj hs
              dsimp only [StepSoundProp]
              obtain ⟨rAfter, hr, hvR_out, hencR, rdR, wrR, huR, hrdR, hwrR, hltR⟩ :=
                huR_mAL_rAfter 3 (by omega) f1 rs2 hvR
              rw [hr0] at hr; cases Option.some.inj hr
              have huL : HalfUpdate specL ((.L011, 0) :: ls) (pushL1 2 ls) 3 2 false :=
                by simpa [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L011] using hu_prepend specL [(.L011, 0)] (huL_pushL1 2 ls)
              refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 (validL_tail hvL), hvR_out⟩,
                3, ?_, (fun hf _ => nomatch hf), (fun _ hf => nomatch hf), ?_⟩
              · exact jblu_LR .mAL .mBL ((.L011, 0) :: ls) (pushL1 2 ls) ((.R1, 0) :: f1 :: rs2) (pushR0Many 3 rAfter0) 3 (by omega)
                  3 2 rdR wrR false false huL huR (by omega) (by omega)
                  (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · dsimp only [evalStackCfg]; rw [encL_cons_L011, encL_pushL1, hencR, encR_pushR0Many]
                exact tm_mAL_L011_0 (encGuardedHalf specL ls) (encGuardedHalf specR rAfter0)
          | succ d' =>
              intro hs; dsimp only at hs; cases Option.some.inj hs
              dsimp only [StepSoundProp]
              obtain ⟨rAfter, hr, hvR_out, hencR, rdR, wrR, huR, hrdR, hwrR, _⟩ :=
                huR_mAL_rAfter 5 (by omega) f1 rs2 hvR
              rw [hr0] at hr; cases Option.some.inj hr
              have ⟨rdL, wrL, pL, huL, hrdL, hwrL, hbleq⟩ := huL_L011_succ_pushL1_3 d' ls
              have hblR_eq : guardedStackBitLen specR (pushR0Many 5 rAfter0) =
                  3 + guardedStackBitLen specR ((.R1, 0) :: f1 :: rs2) := by
                rcases f1 with ⟨tf1, d1⟩
                cases tf1 with
                | R1 => nomatch hvR
                | R01 =>
                    dsimp only [rAfterMAL] at hr0; cases Option.some.inj hr0
                    have hpm : pushR0Many 5 ((.R1, 0) :: decR01 d1 rs2) = (.R0, 3) :: (.R01, d1) :: rs2 := by
                      change (.R0, 3) :: pushR01 1 (decR01 d1 rs2) = _
                      rw [pushR01_1_decR01 d1 (validR_tail hvR)]
                    rw [hpm]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R0, blR_R1]; omega
                | R0 =>
                    obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head (validR_tail hvR)
                    dsimp only [rAfterMAL] at hr0; cases Option.some.inj hr0
                    cases d1 <;> (dsimp only [decR0]; rw [blR_pushR0Many_cons]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0]; omega)
              have htm := tm_mAL_L011_succ (encGuardedHalf specL (decL011 d' ls)) (encGuardedHalf specR rAfter0)
              have hencL : encGuardedHalf specL ((.L011, d' + 1) :: ls) =
                  (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    encGuardedHalf specL (decL011 d' ls) := by
                rw [encL_cons_L011, lb_pow_011_succ, ← encL_cons_L011, encL_cons_L011_dec]
              refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 3 (validL_decL011 d' (by
                  cases ls with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hvL)), hvR_out⟩,
                6, ?_, (fun hf _ => nomatch hf),
                (fun _ _ => by dsimp only [evalStackCfg]; rw [hencL, hencR]; exact htm.2),
                by dsimp only [evalStackCfg]; rw [hencL, encL_pushL1, hencR, encR_pushR0Many]; exact htm.1⟩
              refine jblu_LR .mAL .mCR ((.L011, d' + 1) :: ls) (pushL1 3 (decL011 d' ls))
                ((.R1, 0) :: f1 :: rs2) (pushR0Many 5 rAfter0) 6 (by omega)
                rdL wrL rdR wrR pL false huL huR (by omega) (by omega)
                (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                (fun hp => Or.inr ⟨rfl, rfl, by rw [hbleq hp, hblR_eq]; omega⟩) (fun hf => nomatch hf)


private def lOutR01 (d : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => pushL011 1 L
  | d' + 1 => (.L1, 2 * d' + 1) :: pushL011 1 L

private lemma validL_lOutR01 (d : ℕ) {L : List (TokL × ℕ)} (hvL : validL L = true) :
    validL (lOutR01 d L) = true := by
  cases d with
  | zero => exact validL_pushL011 1 hvL
  | succ d' => exact validL_L1_cons_pushL011 (2 * d' + 1) 0 hvL

private lemma blL_lOutR01 (d : ℕ) (L : List (TokL × ℕ)) :
    guardedStackBitLen specL (lOutR01 d L) = 2 * d + 3 + guardedStackBitLen specL L := by
  cases d with
  | zero => simp [lOutR01, blL_pushL011]
  | succ d' => simp [lOutR01, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1, blL_pushL011]; omega

private lemma huL_lOutR01 (d : ℕ) (L : List (TokL × ℕ)) :
    HalfUpdate specL L (lOutR01 d L) 0 (2 * d + 3) false := by
  cases d with
  | zero => exact huL_pushL011 1 L
  | succ d' =>
      have h := hu_prepend_out specL [(.L1, 2 * d' + 1)] (huL_pushL011 1 L)
      have hbl : guardedStackBitLen specL [(.L1, 2 * d' + 1)] + 3 * 1 = 2 * (d' + 1) + 3 := by
        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      rw [hbl] at h; exact h

private lemma tm_mCR_R01_prefix (d : ℕ) (L : List (TokL × ℕ)) (r2 : ListBlank (Fin 2)) :
    ((encGuardedHalf specL L {{1}}>
      ((([0, 1] : List (Fin 2)) ^ (d + 1)) +> ((0 : Fin 2) >> r2)))
      [target_tm]⊢^{2 * d + 3}
      (encGuardedHalf specL (lOutR01 d L) {{1}}> r2)) := by
  cases d with
  | zero =>
      dsimp only [lOutR01]; rw [encL_pushL011]; exact tm_mCR_010 (encGuardedHalf specL L) r2
  | succ d' =>
      have hin : ((([0, 1] : List (Fin 2)) ^ (d' + 2)) +> ((0 : Fin 2) >> r2)) =
          (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
            ((([1, 0] : List (Fin 2)) ^ d') +> ((1 : Fin 2) >> (0 : Fin 2) >> r2)) := by
        rw [lb_pow_01_succ, lb_pow_01_succ, one_cons_pow01]
      have s1 := tm_mCR_010 (encGuardedHalf specL L)
        ((([1, 0] : List (Fin 2)) ^ d') +> ((1 : Fin 2) >> (0 : Fin 2) >> r2))
      have s2 := walk_mCR_10 d'
        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
        ((1 : Fin 2) >> (0 : Fin 2) >> r2)
      have s3 := tm_mCR_10
        ((([1, 1] : List (Fin 2)) ^ d') +>
          ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)) r2
      have hcomp := mstep_add (mstep_add s1 s2) s3
      rw [hin, show 2 * (d' + 1) + 3 = (3 + 2 * d') + 2 by omega]
      have hout : encGuardedHalf specL (lOutR01 (d' + 1) L) =
          (1 : Fin 2) >> (1 : Fin 2) >>
            ((([1, 1] : List (Fin 2)) ^ d') +>
              ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)) := by
        simp only [lOutR01, encL_cons_L1, encL_pushL011]
        rw [show 2 * d' + 1 + 1 = 2 + 2 * d' by omega, list_pow_add, append_assoc_lb, pow1_2mul]
        rfl
      rw [hout]; exact hcomp

-- `mCR` step soundness
private lemma step_sound_mCR (L : List (TokL × ℕ)) (R : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvL : validL L = true) (hvR : validR R = true)
    (hs : stepStack ⟨.mCR, L, R⟩ = some s') :
    StepSoundProp ⟨.mCR, L, R⟩ s' := by
  cases R with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have htm := tm_mCR_nil (encGuardedHalf specL L)
      refine ⟨(evalValid_iff _).mpr ⟨rfl, hvL, rfl⟩, 7, ?_,
        (fun _ _ => by simpa [evalStackCfg, encR_nil] using htm.2),
        (fun hf _ => nomatch hf),
        by
          simp only [evalStackCfg, encR_nil, encR_cons_R1, encR_cons_R01]
          change (encGuardedHalf specL L {{1}}> default) [target_tm]⊢^{7}
            (encGuardedHalf specL L <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> default))
          exact htm.1⟩
      exact jblu_LR .mCR .mAL L L [] [(.R1, 0), (.R01, 0)] 7 (by omega)
        0 0 0 3 false false (hu_id specL L)
        (Or.inl ⟨[], [(.R1, 0), (.R01, 0)], [], rfl, rfl, rfl, rfl, rfl⟩)
        (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
        (fun hf => nomatch hf) (fun hf => nomatch hf)
  | cons fR rs =>
      rcases fR with ⟨tR, d⟩
      cases tR with
      | R01 =>
          have hv_rs : validR rs = true := validR_tail hvR
          cases rs with
          | nil =>
              simp only [stepStack] at hs
              change some ⟨StackMode.mCR, lOutR01 d L, []⟩ = some s' at hs
              cases Option.some.inj hs
              refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_lOutR01 d hvL, rfl⟩,
                2 * d + 3, ?_, (fun _ hf => nomatch hf), (fun hf _ => nomatch hf), ?_⟩
              · refine jblu_LR .mCR .mCR L (lOutR01 d L) [(.R01, d)] [] (2 * d + 3) (by omega)
                  0 (2 * d + 3) (2 * (d + 1)) 0 false false
                  (huL_lOutR01 d L) (by simpa [blR_R01] using hu_pop_head specR (.R01, d) [])
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                  (fun _ => ⟨Or.inr (by rw [blL_lOutR01]; omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · have htm := tm_mCR_R01_prefix d L default
                rw [zero_cons_default] at htm
                simpa [evalStackCfg, encR_cons_R01, encR_nil] using htm
          | cons g rs2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | R01 => nomatch hvR
              | R0 =>
                  match dg with
                  | 0 =>
                      simp only [stepStack] at hs
                      change some ⟨StackMode.mCR, lOutR01 d L, rs2⟩ = some s' at hs
                      cases Option.some.inj hs
                      have huR : HalfUpdate specR ((.R01, d) :: (.R0, 0) :: rs2) rs2 (2 * d + 3) 0 false := by
                        refine Or.inl ⟨[(.R01, d), (.R0, 0)], [], rs2, rfl, rfl, ?_, rfl, rfl⟩
                        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_lOutR01 d hvL, validR_tail hv_rs⟩,
                        2 * d + 3, ?_, (fun _ hf => nomatch hf), (fun hf _ => nomatch hf), ?_⟩
                      · refine jblu_LR .mCR .mCR L (lOutR01 d L) _ rs2 (2 * d + 3) (by omega)
                          0 (2 * d + 3) (2 * d + 3) 0 false false (huL_lOutR01 d L) huR
                          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                          (fun _ => ⟨Or.inr (by rw [blL_lOutR01]; omega), rfl⟩)
                          (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · dsimp only [evalStackCfg]; rw [encR_cons_R01, encR_cons_R0]; exact tm_mCR_R01_prefix d L (encGuardedHalf specR rs2)
                  | 1 =>
                      simp only [stepStack] at hs
                      change some ⟨StackMode.mCR, lOutR01 d L, (.R0, 0) :: rs2⟩ = some s' at hs
                      cases Option.some.inj hs
                      have hv_outR : validR ((.R0, 0) :: rs2) = true := by
                        obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hv_rs
                        exact hv_rs
                      have huR : HalfUpdate specR ((.R01, d) :: (.R0, 1) :: rs2) ((.R0, 0) :: rs2) (2 * d + 4) 1 false := by
                        refine Or.inl ⟨[(.R01, d), (.R0, 1)], [(.R0, 0)], rs2, rfl, rfl, ?_, rfl, rfl⟩
                        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_lOutR01 d hvL, hv_outR⟩,
                        2 * d + 3, ?_, (fun _ hf => nomatch hf), (fun hf _ => nomatch hf), ?_⟩
                      · refine jblu_LR .mCR .mCR L (lOutR01 d L) _ _ (2 * d + 3) (by omega)
                          0 (2 * d + 3) (2 * d + 4) 1 false false (huL_lOutR01 d L) huR
                          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                          (fun _ => ⟨Or.inr (by rw [blL_lOutR01]; omega), rfl⟩)
                          (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · dsimp only [evalStackCfg]; rw [encR_cons_R01, encR_cons_R0, encR_cons_R0]; exact tm_mCR_R01_prefix d L ((0 : Fin 2) >> encGuardedHalf specR rs2)
                  | d2' + 2 =>
                      obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hv_rs
                      have hvk : validR ((.R01, k) :: rs3) = true := validR_tail hv_rs
                      simp only [stepStack] at hs
                      change some (bounceAfterR0 (lOutR01 d L) d2' k rs3) = some s' at hs
                      cases Option.some.inj hs
                      have ⟨hv_b, henc_b⟩ := bounceAfterR0_valid_and_enc (lOutR01 d L) d2' k rs3 (validL_lOutR01 d hvL) hvk

                      -- Wait: `stepStack` line 251 calls `bounceAfterR0 lOut d2' k rs3`!
                      -- Let's check! In `(.R01, d) :: (.R0, d2' + 2) :: (.R01, k) :: rs3`:
                      -- `tm_mCR_R01_prefix` consumes ONE `0` from `(.R0, d2' + 2)` (`d2' + 3` zeros), leaving `d2' + 2` zeros = `(.R0, d2' + 1)`, which `bounceAfterR0 ... d2'` bounces!
                      -- So `huR_bounce_u` for `z = d2'` has input `u ++ ((.R0, d2' + 1) :: ...)` vs `((.R01, d) :: (.R0, d2' + 2) :: ...)`!
                      -- Let's write `huR` directly from `bounceAfterR0_R_forms (lOutR01 d L) k rs3 hvk`!
                      have ⟨hf0, hf1, hf2⟩ := bounceAfterR0_R_forms (lOutR01 d L) k rs3 hvk
                      have hpfx := tm_mCR_R01_prefix d L
                        ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                          ((([0] : List (Fin 2)) ^ d2') +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3))))
                      have hbnc := tm_bounce_000 (encGuardedHalf specL (lOutR01 d L))
                        ((([0] : List (Fin 2)) ^ d2') +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3)))
                      have henc_in : evalStackCfg ⟨.mCR, L, (.R01, d) :: (.R0, d2' + 2) :: (.R01, k) :: rs3⟩ =
                          (encGuardedHalf specL L {{1}}>
                            ((([0, 1] : List (Fin 2)) ^ (d + 1)) +>
                              ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                                ((([0] : List (Fin 2)) ^ d2') +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3)))))) := by
                        dsimp only [evalStackCfg]
                        rw [encR_cons_R01, encR_cons_R0, encR_cons_R01_dec,
                            show d2' + 2 + 1 = 3 + d2' by omega, list_pow_add ([0] : List (Fin 2)) 3 d2',
                            append_assoc_lb ([0] ^ 3), pow0_cons_zero]
                        rfl
                      refine ⟨hv_b, (2 * d + 3) + 7, ?_,
                        (fun _ _ => by rw [henc_in]; exact gsDir_add (by omega) hpfx hbnc.2),
                        (fun hf _ => nomatch hf),
                        by rw [henc_in, henc_b]; exact mstep_add hpfx hbnc.1⟩
                      match d2' with
                      | 0 =>
                          cases k with
                          | zero =>
                              have huR0 := hu_prepend_out specR [(.R1, 0), (.R01, 0)]
                                (hu_prepend specR [(.R01, d), (.R0, 2), (.R01, 0)] (huR_pushR1 1 rs3))
                              have hb1 : guardedStackBitLen specR [(.R01, d), (.R0, 2), (.R01, 0)] + 0 = 2 * d + 7 := by
                                dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                              have hb2 : guardedStackBitLen specR [(.R1, 0), (.R01, 0)] + 1 = 4 := rfl
                              rw [hb1, hb2] at huR0
                              exact jblu_LR .mCR .mAL L (lOutR01 d L) _ _ ((2 * d + 3) + 7) (by omega)
                                0 (2 * d + 3) (2 * d + 7) 4 false false (huL_lOutR01 d L)
                                (by rw [hf0]; dsimp only [decR01]; exact huR0)
                                (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                                (fun hf => nomatch hf) (fun hf => nomatch hf)
                          | succ k' =>
                              have huR1 : HalfUpdate specR ((.R01, d) :: (.R0, 2) :: (.R01, k' + 1) :: rs3)
                                  (bounceAfterR0 (lOutR01 d L) 0 (k' + 1) rs3).R (2 * d + 7) 4 (decide (2 ≤ k' + 1)) := by
                                rw [hf0]
                                refine Or.inr ⟨[(.R01, d), (.R0, 2)], [(.R1, 0), (.R01, 0), (.R1, 0)], .R01, k' + 1, k', rs3,
                                  rfl, rfl, by decide, ?_, ?_, ?_⟩
                                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                              exact jblu_LR .mCR .mAL L (lOutR01 d L) _ _ ((2 * d + 3) + 7) (by omega)
                                0 (2 * d + 3) (2 * d + 7) 4 false (decide (2 ≤ k' + 1)) (huL_lOutR01 d L) huR1
                                (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                                (fun hf => nomatch hf)
                                (fun _ => Or.inr ⟨rfl, rfl, by
                                  rw [blL_lOutR01, hf0]; simp [decR01, pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01, blR_R0, blR_R1]; omega⟩)
                      | 1 =>
                          have huR1 : HalfUpdate specR ((.R01, d) :: (.R0, 3) :: (.R01, k) :: rs3)
                              (bounceAfterR0 (lOutR01 d L) 1 k rs3).R (2 * d + 6) 3 false := by
                            rw [hf1]
                            refine Or.inr ⟨[(.R01, d), (.R0, 3)], [(.R1, 0)], .R01, k, k + 1, rs3,
                              rfl, rfl, by decide, ?_, ?_, ?_⟩
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            · exact (decide_eq_false (by omega)).symm
                          exact jblu_LR .mCR .mAL L (lOutR01 d L) _ _ ((2 * d + 3) + 7) (by omega)
                            0 (2 * d + 3) (2 * d + 6) 3 false false (huL_lOutR01 d L) huR1
                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                      | z'' + 2 =>
                          have huR2 : HalfUpdate specR ((.R01, d) :: (.R0, z'' + 4) :: (.R01, k) :: rs3)
                              (bounceAfterR0 (lOutR01 d L) (z'' + 2) k rs3).R (2 * d + 6) 3 (decide (2 ≤ z'' + 4)) := by
                            rw [hf2 z'']
                            refine Or.inr ⟨[(.R01, d)], [(.R1, 0), (.R01, 0)], .R0, z'' + 4, z'', (.R01, k) :: rs3,
                              rfl, rfl, by decide, ?_, ?_, ?_⟩
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                          exact jblu_LR .mCR .mAL L (lOutR01 d L) _ _ ((2 * d + 3) + 7) (by omega)
                            0 (2 * d + 3) (2 * d + 6) 3 false (decide (2 ≤ z'' + 4)) (huL_lOutR01 d L) huR2
                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                            (fun hf => nomatch hf)
                            (fun _ => Or.inr ⟨rfl, rfl, by
                              rw [blL_lOutR01, hf2 z'']; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01, blR_R0, blR_R1]; omega⟩)
              | R1 =>
                  cases d with
                  | zero =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have hne : pushR01 0 (pushR0One (pushR1 (dg + 1) rs2)) ≠ [] := by
                        cases hp : pushR1 (dg + 1) rs2 with
                        | nil =>
                            simp only [pushR1] at hp
                            cases rs2 with | nil => nomatch hp | cons f _ => rcases f with ⟨t, _⟩; cases t <;> nomatch hp
                        | cons g r => exact hp ▸ pushR01_pushR0One_ne_nil_of_cons 0 g r
                      have hv_outR : validR (pushR10Many 1 (pushR1 (dg + 1) rs2)) = true :=
                        validR_pushR10Many 1 (validR_pushR1 (dg + 1) (validR_tail hv_rs))
                      have hhd_out : headR .mAL (pushR10Many 1 (pushR1 (dg + 1) rs2)) = true :=
                        headR_mAL_pushR10Many_pos 0 hne
                      have hp1_eq : pushR1 (dg + 1) rs2 = (.R1, dg) :: rs2 := by
                        cases rs2 with
                        | nil => rfl
                        | cons g r => rcases g with ⟨tg, _⟩; cases tg with | R1 => nomatch hv_rs | R0 => rfl | R01 => rfl
                      have htm := tm_mCR_011 (encGuardedHalf specL L)
                        ((([1] : List (Fin 2)) ^ dg) +> encGuardedHalf specR rs2)
                      refine ⟨(evalValid_iff _).mpr ⟨hhd_out, hvL, hv_outR⟩, 5, ?_,
                        (fun _ _ => by dsimp only [evalStackCfg]; rw [encR_cons_R01, encR_cons_R1, lb_pow_1_succ]; exact htm.2),
                        (fun hf _ => nomatch hf),
                        by dsimp only [evalStackCfg]; rw [encR_cons_R01, encR_cons_R1, encR_pushR10Many, encR_pushR1, lb_pow_1_succ]; exact htm.1⟩
                      rw [hp1_eq]
                      cases dg with
                      | zero =>
                          have huR0 := hu_prepend_out specR [(.R1, 0)]
                            (hu_prepend specR [(.R01, 0), (.R1, 0)] (huR_pushR01 1 rs2))
                          have hb1 : guardedStackBitLen specR [(.R01, 0), (.R1, 0)] + 0 = 3 := rfl
                          have hb2 : guardedStackBitLen specR [(.R1, 0)] + 2 * 1 = 3 := rfl
                          rw [hb1, hb2] at huR0
                          have hp10_eq : pushR10Many 1 ((.R1, 0) :: rs2) = (.R1, 0) :: pushR01 1 rs2 := by
                            cases rs2 with
                            | nil => rfl
                            | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl
                          exact jblu_LR .mCR .mAL L L _ _ 5 (by omega) 0 0 3 3 false false
                            (hu_id specL L) (by rw [hp10_eq]; exact huR0)
                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                      | succ dg' =>
                          have huR1 : HalfUpdate specR ((.R01, 0) :: (.R1, dg' + 1) :: rs2)
                              (pushR10Many 1 ((.R1, dg' + 1) :: rs2)) 3 3 (decide (2 ≤ dg' + 1)) := by
                            refine Or.inr ⟨[(.R01, 0)], [(.R1, 0), (.R01, 0)], .R1, dg' + 1, dg', rs2,
                              rfl, rfl, by decide, ?_, ?_, ?_⟩
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                          exact jblu_LR .mCR .mAL L L _ _ 5 (by omega) 0 0 3 3 false (decide (2 ≤ dg' + 1))
                            (hu_id specL L) huR1 (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                            (fun hf => nomatch hf)
                            (fun _ => Or.inr ⟨rfl, rfl, by
                              change guardedStackBitLen specL L + guardedStackBitLen specR ((.R01, 0) :: (.R1, dg' + 1) :: rs2) ≤
                                guardedStackBitLen specL L + guardedStackBitLen specR ((.R1, 0) :: (.R01, 0) :: (.R1, dg') :: rs2)
                              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R01, blR_R1]; omega⟩)
                  | succ d' =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have hv_outL : validL ((.L1, 2 * d') :: pushL011 1 L) = true :=
                        validL_L1_cons_pushL011 (2 * d') 0 hvL
                      have hv_outR : validR (pushR0One (decR1 dg rs2)) = true :=
                        validR_pushR0One (validR_decR1 dg hv_rs)
                      have huL : HalfUpdate specL L ((.L1, 2 * d') :: pushL011 1 L) 0 (2 * d' + 4) false := by
                        have h := hu_prepend_out specL [(.L1, 2 * d')] (huL_pushL011 1 L)
                        have hb : guardedStackBitLen specL [(.L1, 2 * d')] + 3 * 1 = 2 * d' + 4 := by
                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                        rw [hb] at h; exact h
                      have hin : evalStackCfg ⟨.mCR, L, (.R01, d' + 1) :: (.R1, dg) :: rs2⟩ =
                          (encGuardedHalf specL L {{1}}>
                            ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                              ((([1, 0] : List (Fin 2)) ^ d') +>
                                ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decR1 dg rs2))))) := by
                        simp only [evalStackCfg, encR_cons_R01, encR_cons_R1_dec]
                        rw [lb_pow_01_succ, lb_pow_01_succ, one_cons_pow01]
                      have s1 := tm_mCR_010 (encGuardedHalf specL L)
                        ((([1, 0] : List (Fin 2)) ^ d') +> ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decR1 dg rs2)))
                      have s2 := walk_mCR_10 d'
                        ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
                        ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decR1 dg rs2))
                      have s3 := tm_mCR_11_exit_succ
                        ((([1, 1] : List (Fin 2)) ^ d') +>
                          ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L))
                        (encGuardedHalf specR (decR1 dg rs2))
                      have hout : evalStackCfg ⟨.mBL, (.L1, 2 * d') :: pushL011 1 L, pushR0One (decR1 dg rs2)⟩ =
                          ((((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ d') +>
                            ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L))) <{{0}}
                            ((0 : Fin 2) >> encGuardedHalf specR (decR1 dg rs2)))) := by
                        dsimp only [evalStackCfg]
                        rw [encL_cons_L1, encL_pushL011, encR_pushR0One, lb_pow_1_succ, pow1_2mul]
                        rfl
                      refine ⟨(evalValid_iff _).mpr ⟨rfl, hv_outL, hv_outR⟩, (3 + 2 * d') + 2, ?_,
                        (fun _ _ => by rw [hin]; exact gsDir_add (by omega) (mstep_add s1 s2) s3.2),
                        (fun hf _ => nomatch hf),
                        by rw [hin, hout]; exact mstep_add (mstep_add s1 s2) s3.1⟩
                      match dg with
                      | 0 =>
                          have ⟨rd0, wr0, p0, hu0, hrd0, hwr0, hlt0⟩ := huR_pushR0One rs2
                          have huR0 := hu_prepend specR [(.R01, d' + 1), (.R1, 0)] hu0
                          have hb : guardedStackBitLen specR [(.R01, d' + 1), (.R1, 0)] = 2 * d' + 5 := by
                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          rw [hb] at huR0
                          refine jblu_LR .mCR .mBL L _ _ _ ((3 + 2 * d') + 2) (by omega)
                            0 (2 * d' + 4) (2 * d' + 5 + rd0) wr0 false p0 huL
                            (by simpa [decR1] using huR0)
                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                            (fun hf => nomatch hf)
                            (fun hp => Or.inr ⟨rfl, rfl, by
                              have hlt := hlt0 hp
                              simp [decR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1, blL_pushL011, blR_R01, blR_R1]; omega⟩)
                      | 1 =>
                          have huR1 := hu_prepend specR [(.R01, d' + 1), (.R1, 1)] (huR_pushR01 1 rs2)
                          have hb : guardedStackBitLen specR [(.R01, d' + 1), (.R1, 1)] + 0 = 2 * d' + 6 := by
                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                          rw [hb] at huR1
                          exact jblu_LR .mCR .mBL L _ _ _ ((3 + 2 * d') + 2) (by omega)
                            0 (2 * d' + 4) (2 * d' + 6) 2 false false huL
                            (by simpa [decR1, pushR0One] using huR1)
                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                      | dg'' + 2 =>
                          have huR2 : HalfUpdate specR ((.R01, d' + 1) :: (.R1, dg'' + 2) :: rs2)
                              (pushR0One (decR1 (dg'' + 2) rs2)) (2 * d' + 6) 2 (decide (2 ≤ dg'' + 2)) := by
                            refine Or.inr ⟨[(.R01, d' + 1)], [(.R01, 0)], .R1, dg'' + 2, dg'', rs2,
                              rfl, rfl, by decide, ?_, ?_, ?_⟩
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                          exact jblu_LR .mCR .mBL L _ _ _ ((3 + 2 * d') + 2) (by omega)
                            0 (2 * d' + 4) (2 * d' + 6) 2 false (decide (2 ≤ dg'' + 2)) huL huR2
                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                            (fun hf => nomatch hf)
                            (fun _ => Or.inr ⟨rfl, rfl, by
                              change guardedStackBitLen specL L + guardedStackBitLen specR ((.R01, d' + 1) :: (.R1, dg'' + 2) :: rs2) ≤
                                guardedStackBitLen specL ((.L1, 2 * d') :: pushL011 1 L) + guardedStackBitLen specR ((.R01, 0) :: (.R1, dg'') :: rs2)
                              simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_L1, blL_pushL011, blR_R01, blR_R1]; omega⟩)
      | R0 =>
          obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hvR
          have hvk : validR ((.R01, k) :: rs3) = true := validR_tail hvR
          cases d with
          | zero => simp [stepStack] at hs
          | succ z' =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have ⟨hv_b, henc_b⟩ := bounceAfterR0_valid_and_enc L z' k rs3 hvL hvk
              have ⟨rdR, wrR, pR, huR, hrdR, hwrR, hblR_eq⟩ := huR_bounce_u L [] z' k rs3 hvk
              rw [List.nil_append] at huR hblR_eq
              have hbl_nil : guardedStackBitLen specR [] = 0 := rfl
              rw [hbl_nil, Nat.zero_add] at hrdR hblR_eq
              have hbnc := tm_bounce_000 (encGuardedHalf specL L)
                ((([0] : List (Fin 2)) ^ z') +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3)))
              have hin : evalStackCfg ⟨.mCR, L, (.R0, z' + 1) :: (.R01, k) :: rs3⟩ =
                  (encGuardedHalf specL L {{1}}>
                    ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                      ((([0] : List (Fin 2)) ^ z') +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3))))) := by
                simp only [evalStackCfg, encR_cons_R0, encR_cons_R01_dec]
                rw [show z' + 1 + 1 = 2 + z' by omega, list_pow_add, append_assoc_lb, pow0_cons_zero]
                rfl
              refine ⟨hv_b, 7, ?_,
                (fun _ _ => by rw [hin]; exact hbnc.2),
                (fun hf _ => nomatch hf),
                by rw [hin, henc_b]; exact hbnc.1⟩
              exact jblu_LR .mCR .mAL L L _ _ 7 (by omega) 0 0 rdR wrR false pR
                (hu_id specL L) huR (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                (fun hm => nomatch hm) (fun hf => nomatch hf)
                (fun _ => Or.inr ⟨rfl, rfl, by dsimp only; rw [hblR_eq]⟩)
      | R1 =>
          have hv_rs : validR rs = true := validR_tail hvR
          match d with
          | 0 =>
              cases rs with
              | nil =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 hvL, rfl⟩, 2, ?_,
                    (fun _ hf => nomatch hf), (fun hf _ => nomatch hf), ?_⟩
                  · refine jblu_LR .mCR .mCR L (pushL1 2 L) [(.R1, 0)] [] 2 (by omega)
                      0 2 1 0 false false (huL_pushL1 2 L)
                      (by simpa [blR_R1] using hu_pop_head specR (.R1, 0) [])
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by rw [blL_pushL1]; omega), rfl⟩)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · dsimp only [evalStackCfg]; rw [encR_cons_R1, encR_nil, encL_pushL1]; exact tm_mCR_1_nil (encGuardedHalf specL L)
              | cons g rs2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R1 => nomatch hvR
                  | R0 =>
                      match dg with
                      | 0 =>
                          simp only [stepStack] at hs; cases Option.some.inj hs
                          have huR : HalfUpdate specR ((.R1, 0) :: (.R0, 0) :: rs2) rs2 2 0 false :=
                            Or.inl ⟨[(.R1, 0), (.R0, 0)], [], rs2, rfl, rfl, rfl, rfl, rfl⟩
                          refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 hvL, validR_tail hv_rs⟩, 2, ?_,
                            (fun _ hf => nomatch hf), (fun hf _ => nomatch hf), ?_⟩
                          · refine jblu_LR .mCR .mCR L (pushL1 2 L) _ rs2 2 (by omega)
                              0 2 2 0 false false (huL_pushL1 2 L) huR
                              (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                              (fun _ => ⟨Or.inr (by rw [blL_pushL1]; omega), rfl⟩)
                              (fun hf => nomatch hf) (fun hf => nomatch hf)
                          · dsimp only [evalStackCfg]; rw [encR_cons_R1, encR_cons_R0, encL_pushL1]; exact tm_mCR_10 (encGuardedHalf specL L) (encGuardedHalf specR rs2)
                      | 1 =>
                          simp only [stepStack] at hs; cases Option.some.inj hs
                          have hv_outR : validR ((.R0, 0) :: rs2) = true := by
                            obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hv_rs; exact hv_rs
                          have huR : HalfUpdate specR ((.R1, 0) :: (.R0, 1) :: rs2) ((.R0, 0) :: rs2) 3 1 false :=
                            Or.inl ⟨[(.R1, 0), (.R0, 1)], [(.R0, 0)], rs2, rfl, rfl, rfl, rfl, rfl⟩
                          refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 hvL, hv_outR⟩, 2, ?_,
                            (fun _ hf => nomatch hf), (fun hf _ => nomatch hf), ?_⟩
                          · refine jblu_LR .mCR .mCR L (pushL1 2 L) _ _ 2 (by omega)
                              0 2 3 1 false false (huL_pushL1 2 L) huR
                              (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                              (fun _ => ⟨Or.inr (by rw [blL_pushL1]; omega), rfl⟩)
                              (fun hf => nomatch hf) (fun hf => nomatch hf)
                          · dsimp only [evalStackCfg]; rw [encR_cons_R1, encR_cons_R0, encL_pushL1, encR_cons_R0]; exact tm_mCR_10 (encGuardedHalf specL L) ((0 : Fin 2) >> encGuardedHalf specR rs2)
                      | d2' + 2 =>
                          obtain ⟨k, rs3, rfl⟩ := validR_cons_R0_head hv_rs
                          have hvk : validR ((.R01, k) :: rs3) = true := validR_tail hv_rs
                          simp only [stepStack] at hs; cases Option.some.inj hs
                          have ⟨hv_b, henc_b⟩ := bounceAfterR0_valid_and_enc (pushL1 2 L) d2' k rs3 (validL_pushL1 2 hvL) hvk
                          have ⟨hf0, hf1, hf2⟩ := bounceAfterR0_R_forms (pushL1 2 L) k rs3 hvk
                          have s1 := tm_mCR_10 (encGuardedHalf specL L)
                            ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                              ((([0] : List (Fin 2)) ^ d2') +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3))))
                          have s2 := tm_bounce_000
                            ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L)
                            ((([0] : List (Fin 2)) ^ d2') +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3)))
                          have hin : evalStackCfg ⟨.mCR, L, (.R1, 0) :: (.R0, d2' + 2) :: (.R01, k) :: rs3⟩ =
                              (encGuardedHalf specL L {{1}}>
                                ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >>
                                  ((([0] : List (Fin 2)) ^ d2') +> ((1 : Fin 2) >> encGuardedHalf specR (decR01 k rs3))))) := by
                            dsimp only [evalStackCfg]
                            rw [encR_cons_R1, encR_cons_R0, encR_cons_R01_dec,
                                show d2' + 2 + 1 = 3 + d2' by omega, list_pow_add ([0] : List (Fin 2)) 3 d2',
                                append_assoc_lb ([0] ^ 3), pow0_cons_zero]
                            rfl
                          have houtL : encGuardedHalf specL (pushL1 2 L) =
                              (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L := by
                            rw [encL_pushL1]; rfl
                          refine ⟨hv_b, 2 + 7, ?_,
                            (fun _ _ => by rw [hin]; exact gsDir_add (by omega) s1 s2.2),
                            (fun hf _ => nomatch hf),
                            by rw [hin, henc_b, houtL]; exact mstep_add s1 s2.1⟩
                          match d2' with
                          | 0 =>
                              cases k with
                              | zero =>
                                  have huR0 := hu_prepend_out specR [(.R1, 0), (.R01, 0)]
                                    (hu_prepend specR [(.R1, 0), (.R0, 2), (.R01, 0)] (huR_pushR1 1 rs3))
                                  have hb1 : guardedStackBitLen specR [(.R1, 0), (.R0, 2), (.R01, 0)] + 0 = 6 := rfl
                                  have hb2 : guardedStackBitLen specR [(.R1, 0), (.R01, 0)] + 1 = 4 := rfl
                                  rw [hb1, hb2] at huR0
                                  exact jblu_LR .mCR .mAL L (pushL1 2 L) _ _ 9 (by omega)
                                    0 2 6 4 false false (huL_pushL1 2 L)
                                    (by rw [hf0]; dsimp only [decR01]; exact huR0)
                                    (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                                    (fun hf => nomatch hf) (fun hf => nomatch hf)
                              | succ k' =>
                                  have huR1 : HalfUpdate specR ((.R1, 0) :: (.R0, 2) :: (.R01, k' + 1) :: rs3)
                                      (bounceAfterR0 (pushL1 2 L) 0 (k' + 1) rs3).R 6 4 (decide (2 ≤ k' + 1)) := by
                                    rw [hf0]
                                    refine Or.inr ⟨[(.R1, 0), (.R0, 2)], [(.R1, 0), (.R01, 0), (.R1, 0)], .R01, k' + 1, k', rs3,
                                      rfl, rfl, by decide, ?_, ?_, ?_⟩
                                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                    · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                                  exact jblu_LR .mCR .mAL L (pushL1 2 L) _ _ 9 (by omega)
                                    0 2 6 4 false (decide (2 ≤ k' + 1)) (huL_pushL1 2 L) huR1
                                    (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                                    (fun hf => nomatch hf)
                                    (fun _ => Or.inr ⟨rfl, rfl, by
                                      rw [blL_pushL1, hf0]; simp [decR01, pushR1, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0, blR_R01]; omega⟩)
                          | 1 =>
                              have huR1 : HalfUpdate specR ((.R1, 0) :: (.R0, 3) :: (.R01, k) :: rs3)
                                  (bounceAfterR0 (pushL1 2 L) 1 k rs3).R 5 3 false := by
                                rw [hf1]
                                refine Or.inr ⟨[(.R1, 0), (.R0, 3)], [(.R1, 0)], .R01, k, k + 1, rs3,
                                  rfl, rfl, by decide, ?_, ?_, ?_⟩
                                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                · exact (decide_eq_false (by omega)).symm
                              exact jblu_LR .mCR .mAL L (pushL1 2 L) _ _ 9 (by omega)
                                0 2 5 3 false false (huL_pushL1 2 L) huR1
                                (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                                (fun hf => nomatch hf) (fun hf => nomatch hf)
                          | z'' + 2 =>
                              have huR2 : HalfUpdate specR ((.R1, 0) :: (.R0, z'' + 4) :: (.R01, k) :: rs3)
                                  (bounceAfterR0 (pushL1 2 L) (z'' + 2) k rs3).R 5 3 (decide (2 ≤ z'' + 4)) := by
                                rw [hf2 z'']
                                refine Or.inr ⟨[(.R1, 0)], [(.R1, 0), (.R01, 0)], .R0, z'' + 4, z'', (.R01, k) :: rs3,
                                  rfl, rfl, by decide, ?_, ?_, ?_⟩
                                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                              exact jblu_LR .mCR .mAL L (pushL1 2 L) _ _ 9 (by omega)
                                0 2 5 3 false (decide (2 ≤ z'' + 4)) (huL_pushL1 2 L) huR2
                                (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                                (fun hf => nomatch hf)
                                (fun _ => Or.inr ⟨rfl, rfl, by
                                  rw [blL_pushL1, hf2 z'']; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0, blR_R01]; omega⟩)
                  | R01 =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have huR := hu_prepend specR [(.R1, 0), (.R01, dg)] (huR_pushR1 1 rs2)
                      have hb : guardedStackBitLen specR [(.R1, 0), (.R01, dg)] + 0 = 2 * dg + 3 := by
                        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                      rw [hb] at huR
                      refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_pushL1 (2 * (dg + 1)) hvL, validR_pushR1 1 (validR_tail hv_rs)⟩,
                        2 * (dg + 1), ?_, (fun _ hf => nomatch hf), (fun hf _ => nomatch hf), ?_⟩
                      · refine jblu_LR .mCR .mCR L (pushL1 (2 * (dg + 1)) L) _ _ (2 * (dg + 1)) (by omega)
                          0 (2 * (dg + 1)) (2 * dg + 3) 1 false false (huL_pushL1 (2 * (dg + 1)) L) huR
                          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                          (fun _ => ⟨Or.inr (by rw [blL_pushL1]; omega), rfl⟩)
                          (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · simp only [evalStackCfg, encR_cons_R1, encR_cons_R01, encL_pushL1, encR_pushR1]
                        change (encGuardedHalf specL L {{1}}>
                            ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (dg + 1)) +> encGuardedHalf specR rs2)))
                          [target_tm]⊢^{2 * (dg + 1)}
                          ((((([1] : List (Fin 2)) ^ (2 * (dg + 1))) +> encGuardedHalf specL L) {{1}}>
                            ((1 : Fin 2) >> encGuardedHalf specR rs2)))
                        rw [one_cons_pow01, pow1_2mul]
                        exact walk_mCR_10 (dg + 1) (encGuardedHalf specL L) ((1 : Fin 2) >> encGuardedHalf specR rs2)
          | 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have ⟨rd0, wr0, p0, hu0, hrd0, hwr0, hlt0⟩ := huR_pushR0Many 2 rs
              have huR := hu_prepend specR [(.R1, 1)] hu0
              have hb : guardedStackBitLen specR [(.R1, 1)] = 2 := rfl
              rw [hb] at huR
              have htm := tm_mCR_11 (encGuardedHalf specL L) (encGuardedHalf specR rs)
              refine ⟨(evalValid_iff _).mpr ⟨rfl, hvL, validR_pushR0Many 2 hv_rs⟩, 3, ?_,
                (fun _ _ => by dsimp only [evalStackCfg]; rw [encR_cons_R1]; exact htm.2),
                (fun hf _ => nomatch hf),
                by dsimp only [evalStackCfg]; rw [encR_cons_R1, encR_pushR0Many]; exact htm.1⟩
              exact jblu_LR .mCR .mBL L L _ _ 3 (by omega) 0 0 (2 + rd0) wr0 false p0
                (hu_id specL L) huR (by omega) (by omega)
                (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm) (fun hf => nomatch hf)
                (fun hp => Or.inr ⟨rfl, rfl, by
                  have hlt := hlt0 hp
                  cases rs with
                  | nil => simp [pushR0Many] at hlt
                  | cons g r => dsimp only; rw [blR_pushR0Many_cons]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1]; omega⟩)
          | d' + 2 =>
              have hok : L = [] ∨ ∃ dL ls, L = (.L1, dL) :: ls := by
                cases L with
                | nil => exact Or.inl rfl
                | cons fL ls =>
                    rcases fL with ⟨tL, dL⟩
                    cases tL with
                    | L1 => exact Or.inr ⟨dL, ls, rfl⟩
                    | L01 => simp [stepStack] at hs
                    | L011 => simp [stepStack] at hs
              have hstep_eq : s' = ⟨.mBL, L, pushR0Many 2 ((.R1, d') :: rs)⟩ := by
                rcases hok with rfl | ⟨dL, ls, rfl⟩ <;> (simp only [stepStack] at hs; exact (Option.some.inj hs).symm)
              subst hstep_eq
              have hv_mid : validR ((.R1, d') :: rs) = true := by
                cases rs with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hvR
              have htm := tm_mCR_11 (encGuardedHalf specL L) ((([1] : List (Fin 2)) ^ (d' + 1)) +> encGuardedHalf specR rs)
              refine ⟨(evalValid_iff _).mpr ⟨rfl, hvL, validR_pushR0Many 2 hv_mid⟩, 3, ?_,
                (fun _ _ => by dsimp only [evalStackCfg]; rw [encR_cons_R1, lb_pow_1_succ]; exact htm.2),
                (fun hf _ => nomatch hf),
                by dsimp only [evalStackCfg]; rw [encR_cons_R1, lb_pow_1_succ, lb_pow_1_succ, encR_pushR0Many, encR_cons_R1]; exact htm.1⟩
              cases d' with
              | zero =>
                  have huR0 := hu_prepend_out specR [(.R0, 0)]
                    (hu_prepend specR [(.R1, 2)] (huR_pushR01 1 rs))
                  have hb1 : guardedStackBitLen specR [(.R1, 2)] + 0 = 3 := rfl
                  have hb2 : guardedStackBitLen specR [(.R0, 0)] + 2 * 1 = 3 := rfl
                  rw [hb1, hb2] at huR0
                  exact jblu_LR .mCR .mBL L L _ _ 3 (by omega) 0 0 3 3 false false
                    (hu_id specL L) (by dsimp only [pushR0Many]; exact huR0)
                    (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                    (fun hf => nomatch hf) (fun hf => nomatch hf)
              | succ d'' =>
                  have huR1 : HalfUpdate specR ((.R1, d'' + 3) :: rs)
                      (pushR0Many 2 ((.R1, d'' + 1) :: rs)) 3 3 (decide (2 ≤ d'' + 3)) := by
                    refine Or.inr ⟨[], [(.R0, 0), (.R01, 0)], .R1, d'' + 3, d'', rs,
                      rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                    · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                  exact jblu_LR .mCR .mBL L L _ _ 3 (by omega) 0 0 3 3 false (decide (2 ≤ d'' + 3))
                    (hu_id specL L) huR1 (by omega) (by omega)
                    (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm) (fun hf => nomatch hf)
                    (fun _ => Or.inr ⟨rfl, rfl, by
                      change guardedStackBitLen specL L + guardedStackBitLen specR ((.R1, d'' + 3) :: rs) ≤
                        guardedStackBitLen specL L + guardedStackBitLen specR ((.R0, 0) :: (.R01, 0) :: (.R1, d'') :: rs)
                      simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_R1, blR_R0, blR_R01]; omega⟩)

-- Master `one_sided_word_stack_step_sound`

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
  intro ⟨m, L, R⟩ s' hv hs
  have ⟨hhd, hvL, hvR⟩ := (evalValid_iff ⟨m, L, R⟩).mp hv
  dsimp only at hhd hvL hvR ⊢
  cases m with
  | mBL => exact step_sound_mBL L R s' hvL hvR hs
  | mCR => exact step_sound_mCR L R s' hvL hvR hs
  | mAL =>
      cases R with
      | nil => nomatch hhd
      | cons r0 rs1 =>
          rcases r0 with ⟨tr0, dr0⟩
          cases tr0 with
          | R0 => nomatch hhd
          | R01 => nomatch hhd
          | R1 =>
              cases dr0 with
              | succ _ => nomatch hhd
              | zero =>
                  cases rs1 with
                  | nil => nomatch hhd
                  | cons f1 rs2 =>
                      rcases hsp : matchSpecialMAL L f1 rs2 with _ | ⟨d2, rs⟩
                      · rw [stepStack_mAL_of_not_special L f1 rs2 hsp] at hs
                        exact step_sound_mAL_general L f1 rs2 s' hvL hvR hs
                      · obtain ⟨rfl, rfl, rfl⟩ := matchSpecialMAL_some hsp
                        simp only [stepStack] at hs
                        cases Option.some.inj hs
                        exact step_sound_mAL_special d2 rs hvR


-- ============================================================================
-- Section 9: Structural Audits, Unbounded Witnesses, & Orbit Certificates
-- ============================================================================

private lemma specL_word_inj : Function.Injective specL.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | nomatch h

private lemma specR_word_inj : Function.Injective specR.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | nomatch h

private lemma audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mCR, .mAL, .mBL], by decide, by decide, by decide, ?_⟩
  intro m; cases m <;> decide

private lemma audit_toks :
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
  refine ⟨[.L1, .L01, .L011], [.R0, .R1, .R01],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L01 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
    | L011 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
  · intro t
    cases t with
    | R0 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R01 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩

private lemma audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mCR => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mAL => exact ⟨5, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mBL => exact ⟨0, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private lemma audit_frame_hygiene :
    ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hv
  have ⟨_, hvL, hvR⟩ := (evalValid_iff s).mp hv
  exact ⟨merged_L hvL, merged_R hvR, noAdjStride0_L s.L, noAdjStride0_R s.R,
    noTripleCommute_L hvL, noTripleCommute_R hvR, noAdjNonPrim_L hvL, noAdjNonPrim_R hvR,
    no3Distinct_L s.L, no3Distinct_R s.R, anchored_L s.L, anchored_R hvR⟩

private lemma audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨2, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mCR => change some (1 : Fin 6) ≠ some 2; decide
  | mAL => change some (5 : Fin 6) ≠ some 2; decide
  | mBL => change some (0 : Fin 6) ≠ some 2; decide

private def depthLPair : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L1, 0) :: (.L011, 0) :: depthLPair k

private lemma validL_depthLPair : ∀ k : ℕ, validL (depthLPair k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => validL_depthLPair (k + 1)

private lemma length_depthLPair : ∀ k : ℕ, (depthLPair k).length = 2 * k
  | 0 => rfl
  | k + 1 => by change (depthLPair k).length + 2 = 2 * (k + 1); rw [length_depthLPair k]; omega

private lemma audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mBL, depthLPair D, []⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, validL_depthLPair D, rfl⟩, ?_⟩
  change D ≤ (depthLPair D).length + 0
  rw [length_depthLPair D]; omega

private lemma audit_unbounded_sweep :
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
  refine ⟨fun D => ⟨.mBL, [(.L1, D)], []⟩, fun D => ?_⟩
  dsimp only
  have hv0 : evalOneSidedValid guardSpec ⟨.mBL, [(.L1, D)], []⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, rfl, rfl⟩
  have hsw := walk_mBL_L1 (D + 1) default default
  rw [pow0_default] at hsw
  refine ⟨hv0, ⟨.mBL, [], []⟩, D + 1, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine jblu_LR .mBL .mBL [(.L1, D)] [] [] [] (D + 1) (by omega)
      (D + 1) 0 0 0 false false
      (by simpa [blL_L1] using hu_pop_head specL (.L1, D) [])
      (hu_id specR [])
      (by omega) (by omega)
      (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
      (fun _ => ⟨Or.inl rfl, rfl⟩)
      (fun hf => nomatch hf) (fun hf => nomatch hf)
  · intro hf _; nomatch hf
  · intro _ hf; nomatch hf
  · simp only [evalStackCfg, encL_cons_L1, encL_nil, encR_nil]; exact hsw
  · left
    refine ⟨[(.L1, D)], [], [], rfl, rfl, ?_⟩
    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma iterStack_add (a b : ℕ) (s s₁ s₂ : GuardedStackState StackMode TokL TokR)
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
      | none => simp [hs] at h1
      | some s' => simp [hs] at h1; exact ih s' h1

private lemma iterStack_trans_eq (a b c : ℕ) (s s₁ s₂ : GuardedStackState StackMode TokL TokR)
    (hab : a + b = c)
    (h1 : iterGuardedStack stepStack a s = some s₁)
    (h2 : iterGuardedStack stepStack b s₁ = some s₂) :
    iterGuardedStack stepStack c s = some s₂ := by
  rw [← hab]; exact iterStack_add a b s s₁ s₂ h1 h2

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 0)], []⟩
private def s_1 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 0)], [(.R1, 0), (.R01, 0)]⟩
private def s_6 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBL, [(.L1, 1)], [(.R0, 1), (.R01, 1)]⟩
private def s_20 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 3), (.L011, 0)], [(.R1, 0), (.R01, 0), (.R1, 0), (.R01, 0)]⟩
private def s_33 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 5), (.L011, 1)], [(.R01, 0)]⟩
private def s_50 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBL, [(.L011, 0)], [(.R0, 7), (.R01, 2), (.R1, 0)]⟩
private def s_67 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 0), (.L1, 1), (.L011, 0)], [(.R01, 4)]⟩
private def s_89 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 3), (.L011, 0), (.L1, 3), (.L011, 0)], [(.R1, 0), (.R01, 0), (.R1, 0), (.R01, 3)]⟩
private def s_111 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 5), (.L011, 0), (.L1, 7), (.L011, 1), (.L1, 1), (.L011, 0)], []⟩
private def s_135 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2)], [(.R1, 0), (.R01, 0), (.R0, 0), (.R01, 2), (.R0, 2), (.R01, 2), (.R0, 0), (.R01, 3)]⟩
private def s_160 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 1), (.L011, 0), (.L1, 7), (.L011, 1), (.L1, 1), (.L011, 0)], [(.R01, 3)]⟩
private def s_185 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 3), (.L011, 1), (.L1, 1), (.L011, 0)], [(.R01, 4), (.R0, 4), (.R01, 2)]⟩
private def s_210 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L011, 1), (.L1, 5), (.L011, 1)], [(.R1, 0), (.R01, 4), (.R0, 4), (.R01, 2)]⟩
private def s_235 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 3), (.L011, 1)], [(.R1, 0), (.R01, 0), (.R0, 0), (.R01, 2), (.R0, 2), (.R01, 4), (.R0, 0), (.R01, 2)]⟩
private def s_260 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 0), (.L1, 3), (.L011, 0)], [(.R01, 6), (.R0, 0), (.R01, 3), (.R0, 0), (.R01, 2)]⟩
private def s_285 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L011, 1), (.L1, 3), (.L011, 0)], [(.R1, 0), (.R01, 2), (.R0, 0), (.R01, 8), (.R1, 0), (.R01, 1)]⟩
private def s_310 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L011, 2)], [(.R1, 0), (.R01, 2), (.R0, 8), (.R01, 4), (.R0, 4), (.R01, 1)]⟩
private def s_335 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 0)], [(.R01, 4), (.R0, 4), (.R01, 2), (.R0, 0), (.R01, 4), (.R0, 4), (.R01, 1)]⟩
private def s_360 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 1), (.L011, 0), (.L1, 7), (.L011, 0), (.L1, 11), (.L011, 0), (.L1, 7), (.L011, 1)], [(.R1, 0), (.R01, 0)]⟩
private def s_385 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 3), (.L011, 1)], [(.R01, 2), (.R0, 8), (.R01, 8), (.R0, 0), (.R01, 1)]⟩
private def s_410 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2)], [(.R1, 0), (.R01, 0), (.R0, 0), (.R01, 4), (.R0, 0), (.R01, 2), (.R0, 0), (.R01, 8), (.R0, 0), (.R01, 1)]⟩
private def s_435 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L011, 0), (.L1, 3), (.L011, 0)], [(.R1, 0), (.R01, 0), (.R0, 12), (.R01, 4), (.R0, 8), (.R01, 1)]⟩
private def s_460 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2)], [(.R0, 7), (.R01, 2), (.R0, 0), (.R01, 2), (.R0, 4), (.R01, 4), (.R0, 8), (.R01, 1)]⟩
private def s_485 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 5), (.L011, 1)], [(.R01, 4), (.R0, 0), (.R01, 2), (.R0, 0), (.R01, 4), (.R0, 8), (.R01, 1)]⟩
private def s_510 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L011, 3)], [(.R1, 0), (.R01, 7), (.R0, 8), (.R01, 4), (.R0, 0), (.R01, 1)]⟩
private def s_535 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L011, 1)], [(.R01, 4), (.R0, 4), (.R01, 7), (.R0, 0), (.R01, 4), (.R0, 0), (.R01, 1)]⟩
private def s_560 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L011, 0), (.L1, 11), (.L011, 1), (.L1, 3), (.L011, 1)], [(.R1, 0), (.R01, 9), (.R0, 0), (.R01, 1)]⟩
private def s_585 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 3), (.L011, 0), (.L1, 3), (.L011, 1)], [(.R1, 0), (.R01, 0), (.R0, 0), (.R01, 2), (.R0, 4), (.R01, 9), (.R0, 0), (.R01, 1)]⟩
private def s_610 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 6), (.L011, 0)], [(.R1, 0), (.R01, 0), (.R0, 0), (.R01, 4), (.R0, 0), (.R01, 2), (.R0, 0), (.R01, 9), (.R0, 0), (.R01, 1)]⟩
private def s_635 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L011, 0), (.L1, 7), (.L011, 1)], [(.R1, 0), (.R01, 0), (.R0, 12), (.R01, 4), (.R0, 10), (.R01, 1)]⟩
private def s_660 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L011, 0)], [(.R0, 7), (.R01, 2), (.R0, 4), (.R01, 2), (.R0, 4), (.R01, 4), (.R0, 10), (.R01, 1)]⟩
private def s_685 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 3), (.L011, 0), (.L1, 3), (.L011, 0), (.L1, 7), (.L011, 0), (.L1, 3), (.L011, 0)], [(.R1, 0), (.R01, 0), (.R0, 0), (.R01, 4), (.R0, 10), (.R01, 1)]⟩
private def s_710 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 10), (.L011, 1)], [(.R1, 0), (.R01, 0), (.R0, 0), (.R01, 8), (.R0, 0), (.R01, 4), (.R0, 6), (.R01, 1)]⟩
private def s_722 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L011, 3)], [(.R1, 0), (.R01, 8), (.R0, 12), (.R01, 4), (.R0, 2), (.R01, 1)]⟩
private def s_68 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 7), (.L011, 1), (.L1, 1), (.L011, 0)], []⟩
private def s_723 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [], [(.R01, 2), (.R0, 0), (.R01, 2), (.R0, 0), (.R01, 4), (.R0, 0), (.R01, 8), (.R0, 0), (.R01, 4), (.R0, 2), (.R01, 1)]⟩

private def stEq (a b : GuardedStackState StackMode TokL TokR) : Bool :=
  a.mode == b.mode && a.L == b.L && a.R == b.R

private lemma stEq_eq {a b : GuardedStackState StackMode TokL TokR} (h : stEq a b = true) : a = b := by
  rcases a with ⟨ma, La, Ra⟩; rcases b with ⟨mb, Lb, Rb⟩
  simp only [stEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

private lemma iter_step_eq (n : ℕ) (s target : GuardedStackState StackMode TokL TokR)
    (h : (match iterGuardedStack stepStack n s with | some s' => stEq s' target | none => false) = true) :
    iterGuardedStack stepStack n s = some target := by
  cases hi : iterGuardedStack stepStack n s with
  | none => simp [hi] at h
  | some s' => simp [hi] at h; exact congrArg some (stEq_eq h)

private lemma one_step_eq (s target : GuardedStackState StackMode TokL TokR)
    (h : (match stepStack s with | some s' => stEq s' target | none => false) = true) :
    stepStack s = some target := by
  cases hi : stepStack s with
  | none => simp [hi] at h
  | some s' => simp [hi] at h; exact congrArg some (stEq_eq h)

private lemma hop_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := iter_step_eq 1 s₀ s_1 rfl
private lemma hop_1_6 : iterGuardedStack stepStack 5 s_1 = some s_6 := iter_step_eq 5 s_1 s_6 rfl
private lemma hop_6_20 : iterGuardedStack stepStack 14 s_6 = some s_20 := iter_step_eq 14 s_6 s_20 rfl
private lemma hop_20_33 : iterGuardedStack stepStack 13 s_20 = some s_33 := iter_step_eq 13 s_20 s_33 rfl
private lemma hop_33_50 : iterGuardedStack stepStack 17 s_33 = some s_50 := iter_step_eq 17 s_33 s_50 rfl
private lemma hop_50_67 : iterGuardedStack stepStack 17 s_50 = some s_67 := iter_step_eq 17 s_50 s_67 rfl
private lemma hop_67_89 : iterGuardedStack stepStack 22 s_67 = some s_89 := iter_step_eq 22 s_67 s_89 rfl
private lemma hop_89_111 : iterGuardedStack stepStack 22 s_89 = some s_111 := iter_step_eq 22 s_89 s_111 rfl
private lemma hop_111_135 : iterGuardedStack stepStack 24 s_111 = some s_135 := iter_step_eq 24 s_111 s_135 rfl
private lemma hop_135_160 : iterGuardedStack stepStack 25 s_135 = some s_160 := iter_step_eq 25 s_135 s_160 rfl
private lemma hop_160_185 : iterGuardedStack stepStack 25 s_160 = some s_185 := iter_step_eq 25 s_160 s_185 rfl
private lemma hop_185_210 : iterGuardedStack stepStack 25 s_185 = some s_210 := iter_step_eq 25 s_185 s_210 rfl
private lemma hop_210_235 : iterGuardedStack stepStack 25 s_210 = some s_235 := iter_step_eq 25 s_210 s_235 rfl
private lemma hop_235_260 : iterGuardedStack stepStack 25 s_235 = some s_260 := iter_step_eq 25 s_235 s_260 rfl
private lemma hop_260_285 : iterGuardedStack stepStack 25 s_260 = some s_285 := iter_step_eq 25 s_260 s_285 rfl
private lemma hop_285_310 : iterGuardedStack stepStack 25 s_285 = some s_310 := iter_step_eq 25 s_285 s_310 rfl
private lemma hop_310_335 : iterGuardedStack stepStack 25 s_310 = some s_335 := iter_step_eq 25 s_310 s_335 rfl
private lemma hop_335_360 : iterGuardedStack stepStack 25 s_335 = some s_360 := iter_step_eq 25 s_335 s_360 rfl
private lemma hop_360_385 : iterGuardedStack stepStack 25 s_360 = some s_385 := iter_step_eq 25 s_360 s_385 rfl
private lemma hop_385_410 : iterGuardedStack stepStack 25 s_385 = some s_410 := iter_step_eq 25 s_385 s_410 rfl
private lemma hop_410_435 : iterGuardedStack stepStack 25 s_410 = some s_435 := iter_step_eq 25 s_410 s_435 rfl
private lemma hop_435_460 : iterGuardedStack stepStack 25 s_435 = some s_460 := iter_step_eq 25 s_435 s_460 rfl
private lemma hop_460_485 : iterGuardedStack stepStack 25 s_460 = some s_485 := iter_step_eq 25 s_460 s_485 rfl
private lemma hop_485_510 : iterGuardedStack stepStack 25 s_485 = some s_510 := iter_step_eq 25 s_485 s_510 rfl
private lemma hop_510_535 : iterGuardedStack stepStack 25 s_510 = some s_535 := iter_step_eq 25 s_510 s_535 rfl
private lemma hop_535_560 : iterGuardedStack stepStack 25 s_535 = some s_560 := iter_step_eq 25 s_535 s_560 rfl
private lemma hop_560_585 : iterGuardedStack stepStack 25 s_560 = some s_585 := iter_step_eq 25 s_560 s_585 rfl
private lemma hop_585_610 : iterGuardedStack stepStack 25 s_585 = some s_610 := iter_step_eq 25 s_585 s_610 rfl
private lemma hop_610_635 : iterGuardedStack stepStack 25 s_610 = some s_635 := iter_step_eq 25 s_610 s_635 rfl
private lemma hop_635_660 : iterGuardedStack stepStack 25 s_635 = some s_660 := iter_step_eq 25 s_635 s_660 rfl
private lemma hop_660_685 : iterGuardedStack stepStack 25 s_660 = some s_685 := iter_step_eq 25 s_660 s_685 rfl
private lemma hop_685_710 : iterGuardedStack stepStack 25 s_685 = some s_710 := iter_step_eq 25 s_685 s_710 rfl
private lemma hop_710_722 : iterGuardedStack stepStack 12 s_710 = some s_722 := iter_step_eq 12 s_710 s_722 rfl

private lemma orb_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := hop_0_1
private lemma orb_6 : iterGuardedStack stepStack 6 s₀ = some s_6 :=
  iterStack_trans_eq 1 5 6 s₀ s_1 s_6 rfl orb_1 hop_1_6
private lemma orb_20 : iterGuardedStack stepStack 20 s₀ = some s_20 :=
  iterStack_trans_eq 6 14 20 s₀ s_6 s_20 rfl orb_6 hop_6_20
private lemma orb_33 : iterGuardedStack stepStack 33 s₀ = some s_33 :=
  iterStack_trans_eq 20 13 33 s₀ s_20 s_33 rfl orb_20 hop_20_33
private lemma orb_50 : iterGuardedStack stepStack 50 s₀ = some s_50 :=
  iterStack_trans_eq 33 17 50 s₀ s_33 s_50 rfl orb_33 hop_33_50
private lemma orb_67 : iterGuardedStack stepStack 67 s₀ = some s_67 :=
  iterStack_trans_eq 50 17 67 s₀ s_50 s_67 rfl orb_50 hop_50_67
private lemma orb_89 : iterGuardedStack stepStack 89 s₀ = some s_89 :=
  iterStack_trans_eq 67 22 89 s₀ s_67 s_89 rfl orb_67 hop_67_89
private lemma orb_111 : iterGuardedStack stepStack 111 s₀ = some s_111 :=
  iterStack_trans_eq 89 22 111 s₀ s_89 s_111 rfl orb_89 hop_89_111
private lemma orb_135 : iterGuardedStack stepStack 135 s₀ = some s_135 :=
  iterStack_trans_eq 111 24 135 s₀ s_111 s_135 rfl orb_111 hop_111_135
private lemma orb_160 : iterGuardedStack stepStack 160 s₀ = some s_160 :=
  iterStack_trans_eq 135 25 160 s₀ s_135 s_160 rfl orb_135 hop_135_160
private lemma orb_185 : iterGuardedStack stepStack 185 s₀ = some s_185 :=
  iterStack_trans_eq 160 25 185 s₀ s_160 s_185 rfl orb_160 hop_160_185
private lemma orb_210 : iterGuardedStack stepStack 210 s₀ = some s_210 :=
  iterStack_trans_eq 185 25 210 s₀ s_185 s_210 rfl orb_185 hop_185_210
private lemma orb_235 : iterGuardedStack stepStack 235 s₀ = some s_235 :=
  iterStack_trans_eq 210 25 235 s₀ s_210 s_235 rfl orb_210 hop_210_235
private lemma orb_260 : iterGuardedStack stepStack 260 s₀ = some s_260 :=
  iterStack_trans_eq 235 25 260 s₀ s_235 s_260 rfl orb_235 hop_235_260
private lemma orb_285 : iterGuardedStack stepStack 285 s₀ = some s_285 :=
  iterStack_trans_eq 260 25 285 s₀ s_260 s_285 rfl orb_260 hop_260_285
private lemma orb_310 : iterGuardedStack stepStack 310 s₀ = some s_310 :=
  iterStack_trans_eq 285 25 310 s₀ s_285 s_310 rfl orb_285 hop_285_310
private lemma orb_335 : iterGuardedStack stepStack 335 s₀ = some s_335 :=
  iterStack_trans_eq 310 25 335 s₀ s_310 s_335 rfl orb_310 hop_310_335
private lemma orb_360 : iterGuardedStack stepStack 360 s₀ = some s_360 :=
  iterStack_trans_eq 335 25 360 s₀ s_335 s_360 rfl orb_335 hop_335_360
private lemma orb_385 : iterGuardedStack stepStack 385 s₀ = some s_385 :=
  iterStack_trans_eq 360 25 385 s₀ s_360 s_385 rfl orb_360 hop_360_385
private lemma orb_410 : iterGuardedStack stepStack 410 s₀ = some s_410 :=
  iterStack_trans_eq 385 25 410 s₀ s_385 s_410 rfl orb_385 hop_385_410
private lemma orb_435 : iterGuardedStack stepStack 435 s₀ = some s_435 :=
  iterStack_trans_eq 410 25 435 s₀ s_410 s_435 rfl orb_410 hop_410_435
private lemma orb_460 : iterGuardedStack stepStack 460 s₀ = some s_460 :=
  iterStack_trans_eq 435 25 460 s₀ s_435 s_460 rfl orb_435 hop_435_460
private lemma orb_485 : iterGuardedStack stepStack 485 s₀ = some s_485 :=
  iterStack_trans_eq 460 25 485 s₀ s_460 s_485 rfl orb_460 hop_460_485
private lemma orb_510 : iterGuardedStack stepStack 510 s₀ = some s_510 :=
  iterStack_trans_eq 485 25 510 s₀ s_485 s_510 rfl orb_485 hop_485_510
private lemma orb_535 : iterGuardedStack stepStack 535 s₀ = some s_535 :=
  iterStack_trans_eq 510 25 535 s₀ s_510 s_535 rfl orb_510 hop_510_535
private lemma orb_560 : iterGuardedStack stepStack 560 s₀ = some s_560 :=
  iterStack_trans_eq 535 25 560 s₀ s_535 s_560 rfl orb_535 hop_535_560
private lemma orb_585 : iterGuardedStack stepStack 585 s₀ = some s_585 :=
  iterStack_trans_eq 560 25 585 s₀ s_560 s_585 rfl orb_560 hop_560_585
private lemma orb_610 : iterGuardedStack stepStack 610 s₀ = some s_610 :=
  iterStack_trans_eq 585 25 610 s₀ s_585 s_610 rfl orb_585 hop_585_610
private lemma orb_635 : iterGuardedStack stepStack 635 s₀ = some s_635 :=
  iterStack_trans_eq 610 25 635 s₀ s_610 s_635 rfl orb_610 hop_610_635
private lemma orb_660 : iterGuardedStack stepStack 660 s₀ = some s_660 :=
  iterStack_trans_eq 635 25 660 s₀ s_635 s_660 rfl orb_635 hop_635_660
private lemma orb_685 : iterGuardedStack stepStack 685 s₀ = some s_685 :=
  iterStack_trans_eq 660 25 685 s₀ s_660 s_685 rfl orb_660 hop_660_685
private lemma orb_710 : iterGuardedStack stepStack 710 s₀ = some s_710 :=
  iterStack_trans_eq 685 25 710 s₀ s_685 s_710 rfl orb_685 hop_685_710
private lemma orb_722 : iterGuardedStack stepStack 722 s₀ = some s_722 :=
  iterStack_trans_eq 710 12 722 s₀ s_710 s_722 rfl orb_710 hop_710_722


theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨1, by decide, ?_⟩
  have h1 : step target_tm (init []) = some (evalStackCfg s₀) := by
    have hr := raw_A0 default default
    rw [evalStackCfg, s₀, encL_cons_L1, encL_nil, encR_nil]; exact hr
  exact mstep_cons h1 (mstep_0 _)

private lemma orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨33, 111, s_33, s_111, by decide, by decide, by decide, orb_33, orb_111,
    by decide, by decide, by decide⟩

private lemma orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.L.length ∧
       12 ≤ guardedStackBitLen specL s_nd1.L ∧
       guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L) :=
  ⟨33, 111, s_33, s_111, by decide, by decide, by decide, orb_33, orb_111,
    by decide, by decide, by decide⟩

private lemma orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L011, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨722, s_722, s_723, by decide, orb_722, one_step_eq s_722 s_723 rfl,
    3, [], rfl, by decide, ⟨(.L011, 3), rfl⟩⟩

private lemma orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R01, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨67, s_67, s_68, by decide, orb_67, one_step_eq s_67 s_68 rfl,
    4, [], rfl, by decide, ⟨(.R01, 4), rfl⟩⟩

private lemma orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mCR => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mAL => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mBL => exact ⟨6, s_6, by decide, orb_6, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L011, .R01,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    nd_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_L ((evalValid_iff s).mp hv).2.1⟩,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_R ((evalValid_iff s).mp hv).2.2⟩,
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


/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE` admits a verified `HasOneSidedWordStackReduction`. -/
theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target :=
  target_eq_target_tm ▸ has_one_sided_word_stack_reduction_tm

end BusyBeaver.M_1RB0LA_1RC1RA_1RD1RE_1LCHHH_0RB1LF_1RA0LE
