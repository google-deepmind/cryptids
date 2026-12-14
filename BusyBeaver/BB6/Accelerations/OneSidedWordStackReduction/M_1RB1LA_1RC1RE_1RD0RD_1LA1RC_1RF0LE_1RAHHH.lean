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
# Busy Beaver Machine `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RAHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 3, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 1 Dir.right)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.left)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- ============================================================================

inductive StackMode
  | mAL
  | mEL
  | mCR
  | mBR
  | mFR
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  | LW
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | RW
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | .mCR, (.L1, _) :: _ => true
  | .mCR, _ => false
  | .mBR, (.L1, _) :: _ => true
  | .mBR, _ => false
  | .mFR, (.L1, _) :: _ => true
  | .mFR, _ => false
  | _, _ => true

def headOkR (_ : StackMode) (_ : List (TokR × WordStackCountTag)) : Bool := true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (t₁, tg₁), (t₂, tg₂), _ =>
      (t₁ != t₂) &&
      (!(t₁ == .L0) || tg₁.1.val == 0) &&
      (!(t₂ == .L0) || tg₂.1.val == 0) &&
      !(t₁ == .L0 && t₂ == .LW)

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.L0, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (t₁, _), (t₂, tg₂), _ =>
      (t₁ != t₂) &&
      !(t₁ == .R0 && t₂ == .R1 && decide (4 ≤ tg₂.1.val))

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.R0, _) => false
  | _ => true

def dfaStepL (q : Fin 5) (f : TokL × WordStackCountTag) : Fin 5 :=
  if q.val == 4 then ⟨4, by decide⟩
  else
    match f.1 with
    | .L0 =>
        if q.val == 3 then ⟨4, by decide⟩
        else if q.val == 1 then ⟨2, by decide⟩
        else ⟨0, by decide⟩
    | .L1 =>
        if f.2.1.val == 0 && q.val == 2 then ⟨3, by decide⟩
        else if decide (2 ≤ f.2.1.val) then ⟨1, by decide⟩
        else ⟨0, by decide⟩
    | .LW => ⟨0, by decide⟩

def dfaL : OneSidedWordStackDfa StackMode TokL TokR 4 where
  topDown := false
  seed := fun _ _ _ => ⟨0, by decide⟩
  step := dfaStepL
  acc := fun _ qTop => qTop.val != 4

def guardSpec : OneSidedWordStackGuard StackMode TokL TokR 4 where
  headOkL := headOkL
  headOkR := headOkR
  winOkL := winOkL
  winOkR := winOkR
  tailOkL := tailOkL
  tailOkR := tailOkR
  dfa := .leftSide dfaL

-- ----- Isolated `stepStack` subtree (ZERO reference to `guardSpec` helpers) -----

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | k + 1, xs => (.L1, k) :: xs

def pushLW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, (.LW, d) :: rest => (.LW, d + k + 1) :: rest
  | k + 1, xs => (.LW, k) :: xs

def pushL0OnL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, (.L0, 0) :: (.L1, d + 2) :: rest =>
      match d with
      | 0 => pushLW 1 rest
      | d' + 1 => (.LW, 0) :: (.L1, d') :: rest
  | c, rest => (.L0, 0) :: (.L1, c) :: rest

def pushL0One : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L1, c) :: rest => pushL0OnL1 c rest
  | xs => xs

def pushL10One : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L1, c) :: rest => (.L1, 0) :: pushL0OnL1 c rest
  | xs => pushL1 1 xs

def pushL10s : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | q + 1, xs => pushL10One (pushL10s q xs)

def pushRWToL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, (.L1, 0) :: rest => (.L1, 0) :: pushLW (k + 1) rest
  | k + 1, (.L1, c + 1) :: rest => (.L1, 0) :: (.LW, k) :: (.L1, c) :: rest
  | k + 1, xs => (.L1, 0) :: pushLW (k + 1) xs

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | k + 1, xs => (.R1, k) :: xs

def pushRW : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, (.RW, d) :: rest => (.RW, d + k + 1) :: rest
  | k + 1, xs => (.RW, k) :: xs

def pushR0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, (.R0, d) :: rest => (.R0, d + k + 1) :: rest
  | k + 1, (.RW, d) :: rest => (.R0, k) :: (.RW, d) :: rest
  | k + 1, (.R1, 0) :: rest => (.R0, k) :: (.R1, 0) :: rest
  | k + 1, (.R1, 1) :: rest => (.R0, k) :: (.R1, 1) :: rest
  | k + 1, (.R1, 2) :: rest => (.R0, k) :: (.R1, 2) :: rest
  | k + 1, (.R1, 3) :: rest => (.R0, k) :: (.R1, 3) :: rest
  | k + 1, (.R1, rem1 + 4) :: rest =>
      let mid :=
        match rem1 with
        | 0 => pushRW 1 rest
        | r' + 1 => (.RW, 0) :: (.R1, r') :: rest
      match k with
      | 0 => mid
      | k' + 1 => (.R0, k') :: mid

def dropZeroPushR1One : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, 0)]
  | (.R0, 0) :: r2 => pushR1 1 r2
  | (.R0, d + 1) :: r2 => (.R1, 0) :: (.R0, d) :: r2
  | (.RW, 0) :: r2 => pushR1 6 r2
  | (.RW, d + 1) :: r2 => (.R1, 5) :: (.RW, d) :: r2
  | (.R1, _) :: _ => [(.R1, 0)]

def finishOdd (lMid : List (TokL × ℕ)) (restR : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, pushL0One lMid, dropZeroPushR1One restR⟩

def sweepR1 (ones : ℕ) (L : List (TokL × ℕ)) (restR : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  let q := ones / 2
  let lMid := pushL10s q L
  if ones % 2 == 0 then ⟨.mCR, lMid, restR⟩
  else finishOdd lMid restR

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], s.R⟩
      | (.L0, _) :: restL => some ⟨.mBR, pushL1 1 restL, s.R⟩
      | (.LW, 0) :: restL => some ⟨.mBR, (.L1, 1) :: (.L0, 0) :: pushL1 3 restL, s.R⟩
      | (.LW, d + 1) :: restL => some ⟨.mBR, (.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d) :: restL, s.R⟩
      | (.L1, d) :: restL => some ⟨.mAL, restL, pushR1 (d + 1) s.R⟩
  | .mEL =>
      match s.L with
      | [] => some ⟨.mFR, [(.L1, 0)], s.R⟩
      | (.L0, _) :: restL => some ⟨.mFR, pushL1 1 restL, s.R⟩
      | (.L1, d) :: restL => some ⟨.mEL, restL, pushR0 (d + 1) s.R⟩
      | (.LW, d) :: restL =>
          match s.R with
          | (.R0, 4) :: restR =>
              some ⟨.mEL, restL, (.R0, 4) :: pushRW (d + 1) restR⟩
          | (.R0, z + 5) :: restR =>
              some ⟨.mEL, restL, (.R0, 4) :: (.RW, d) :: (.R0, z) :: restR⟩
          | _ =>
              match d with
              | 0 => some ⟨.mFR, (.L1, 1) :: (.L0, 0) :: pushL1 3 restL, s.R⟩
              | d' + 1 => some ⟨.mFR, (.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d') :: restL, s.R⟩
  | .mFR =>
      match s.R with
      | [] => some ⟨.mBR, pushL1 2 s.L, []⟩
      | (.R1, _) :: _ => none
      | (.RW, 0) :: restR => some ⟨.mAL, pushL1 1 s.L, pushR1 5 restR⟩
      | (.RW, d + 1) :: restR => some ⟨.mAL, pushL1 1 s.L, (.R1, 4) :: (.RW, d) :: restR⟩
      | (.R0, 0) :: (.R1, c) :: r2 => some ⟨.mAL, pushL1 1 s.L, (.R1, c) :: r2⟩
      | (.R0, 0) :: (.RW, 0) :: r2 => some ⟨.mEL, pushL1 3 s.L, pushR0 1 (pushR1 3 r2)⟩
      | (.R0, 0) :: (.RW, w + 1) :: r2 => some ⟨.mEL, pushL1 3 s.L, (.R0, 0) :: (.R1, 2) :: (.RW, w) :: r2⟩
      | (.R0, 0) :: _ => none
      | (.R0, 1) :: restR => some ⟨.mBR, pushL1 2 s.L, restR⟩
      | (.R0, 2) :: restR => some ⟨.mBR, pushL1 2 s.L, (.R0, 0) :: restR⟩
      | (.R0, 3) :: restR => some ⟨.mBR, pushL1 2 s.L, (.R0, 1) :: restR⟩
      | (.R0, 4) :: restR => some ⟨.mAL, pushL1 4 s.L, pushR1 1 restR⟩
      | (.R0, d + 5) :: restR => some ⟨.mAL, pushL1 4 s.L, (.R1, 0) :: (.R0, d) :: restR⟩
  | .mCR =>
      match s.R with
      | [] => some ⟨.mAL, pushL1 1 s.L, [(.R1, 0)]⟩
      | (.RW, d) :: restR => some ⟨.mCR, pushRWToL (d + 1) s.L, restR⟩
      | (.R1, d) :: restR => some (sweepR1 (d + 1) s.L restR)
      | (.R0, 0) :: (.R1, b) :: r2 => some (sweepR1 b (pushL1 2 s.L) r2)
      | (.R0, 0) :: (.RW, 0) :: r2 => some ⟨.mAL, pushL1 1 s.L, pushR1 6 r2⟩
      | (.R0, 0) :: (.RW, w + 1) :: r2 => some ⟨.mAL, pushL1 1 s.L, (.R1, 5) :: (.RW, w) :: r2⟩
      | (.R0, 0) :: _ => none
      | (.R0, 1) :: restR => some ⟨.mAL, pushL1 1 s.L, pushR1 1 restR⟩
      | (.R0, d + 2) :: restR => some ⟨.mAL, pushL1 1 s.L, (.R1, 0) :: (.R0, d) :: restR⟩
  | .mBR =>
      match s.R with
      | [] => some ⟨.mCR, pushL1 1 s.L, []⟩
      | (.RW, 0) :: restR => some ⟨.mCR, pushL1 1 s.L, pushR1 5 restR⟩
      | (.RW, d + 1) :: restR => some (sweepR1 5 (pushL1 1 s.L) ((.RW, d) :: restR))
      | (.R0, 0) :: restR => some ⟨.mCR, pushL1 1 s.L, restR⟩
      | (.R0, 1) :: (.R1, b) :: r2 => some (sweepR1 b (pushL1 3 s.L) r2)
      | (.R0, 1) :: (.RW, 0) :: r2 => some ⟨.mAL, pushL1 2 s.L, pushR1 6 r2⟩
      | (.R0, 1) :: (.RW, w + 1) :: r2 => some ⟨.mAL, pushL1 2 s.L, (.R1, 5) :: (.RW, w) :: r2⟩
      | (.R0, 1) :: _ => none
      | (.R0, 2) :: restR => some ⟨.mAL, pushL1 2 s.L, pushR1 1 restR⟩
      | (.R0, d + 3) :: restR => some ⟨.mAL, pushL1 2 s.L, (.R1, 0) :: (.R0, d) :: restR⟩
      | (.R1, 0) :: [] => some ⟨.mFR, pushL1 2 s.L, []⟩
      | (.R1, 0) :: (.RW, _) :: _ => none
      | (.R1, 0) :: (.R0, 0) :: r2 => some ⟨.mFR, pushL1 2 s.L, r2⟩
      | (.R1, 0) :: (.R0, 1) :: r2 => some ⟨.mFR, pushL1 2 s.L, (.R0, 0) :: r2⟩
      | (.R1, 0) :: (.R0, 2) :: r2 => some ⟨.mFR, pushL1 2 s.L, (.R0, 1) :: r2⟩
      | (.R1, 0) :: (.R0, 3) :: r2 => some ⟨.mFR, pushL1 2 s.L, (.R0, 2) :: r2⟩
      | (.R1, 0) :: (.R0, 4) :: r2 => some ⟨.mFR, pushL1 2 s.L, (.R0, 3) :: r2⟩
      | (.R1, 0) :: (.R0, 5) :: r2 => some ⟨.mAL, pushL1 6 s.L, pushR1 1 r2⟩
      | (.R1, 0) :: (.R0, rd + 6) :: r2 => some ⟨.mAL, pushL1 6 s.L, (.R1, 0) :: (.R0, rd) :: r2⟩
      | (.R1, 0) :: (.R1, _) :: _ => none
      | (.R1, 1) :: restR => some ⟨.mEL, pushL1 1 s.L, pushR0 1 restR⟩
      | (.R1, d + 2) :: restR => some ⟨.mEL, pushL1 1 s.L, pushR0 1 ((.R1, d) :: restR)⟩

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .LW => [0, 1, 0, 1, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0 => [0]
    | .R1 => [1]
    | .RW => [0, 1, 1, 1, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAL | .mEL => false
  | .mCR | .mBR | .mFR => true

def modePfxL (_ : StackMode) : List (Fin 2) := []
def modePfxR (_ : StackMode) : List (Fin 2) := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mAL => l <{{0}} r
  | .mEL => l <{{4}} r
  | .mCR => l {{2}}> r
  | .mBR => l {{1}}> r
  | .mFR => l {{5}}> r

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Structural Validity Mirrors & `evalValid_iff`
-- ============================================================================

private def headL : StackMode → List (TokL × ℕ) → Bool
  | .mCR, (.L1, _) :: _ => true
  | .mCR, _ => false
  | .mBR, (.L1, _) :: _ => true
  | .mBR, _ => false
  | .mFR, (.L1, _) :: _ => true
  | .mFR, _ => false
  | _, _ => true

private def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, _)] => true
  | [(.RW, _)] => true
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.RW, _) :: (.RW, _) :: _ => false
  | (.R0, _) :: (.R1, c) :: rest =>
      if 4 ≤ c then false else validR ((.R1, c) :: rest)
  | _ :: f :: rest => validR (f :: rest)

private def validLWT : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.LW, _)] => true
  | (.L0, 0) :: (.L1, c) :: rest => validLWT ((.L1, c) :: rest)
  | (.L0, _) :: _ :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L1, _) :: (.L0, 0) :: rest => validLWT ((.L0, 0) :: rest)
  | (.L1, _) :: (.L0, _ + 1) :: _ => false
  | (.L1, _) :: (.LW, w) :: rest => validLWT ((.LW, w) :: rest)
  | (.LW, _) :: (.LW, _) :: _ => false
  | (.LW, _) :: (.L0, 0) :: rest => validLWT ((.L0, 0) :: rest)
  | (.LW, _) :: (.L0, _ + 1) :: _ => false
  | (.LW, _) :: (.L1, c) :: rest => validLWT ((.L1, c) :: rest)

private def dfaStL : List (TokL × ℕ) → Fin 5
  | [] => ⟨0, by decide⟩
  | f :: rest => dfaStepL (dfaStL rest) (f.1, tagWordStackCount f.2)

private def validL (xs : List (TokL × ℕ)) : Bool :=
  validLWT xs && (dfaStL xs).val != 4

private lemma tagWordStackCount_val (c : ℕ) :
    (tagWordStackCount c).1.val = min c 4 := rfl

private lemma tag_ge4_eq (c : ℕ) :
    decide (4 ≤ (tagWordStackCount c).1.val) = decide (4 ≤ c) := by
  rw [tagWordStackCount_val]
  rcases c with _ | _ | _ | _ | c
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [Nat.min_eq_right (by omega), decide_eq_true (by omega), decide_eq_true (by omega)]

private lemma tag_eq0_eq (c : ℕ) :
    ((tagWordStackCount c).1.val == 0) = (c == 0) := by
  rw [tagWordStackCount_val]
  rcases c with _ | _ | _ | _ | c
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [Nat.min_eq_right (by omega)]; rfl

private lemma tag_ge2_eq (c : ℕ) :
    decide (2 ≤ (tagWordStackCount c).1.val) = decide (2 ≤ c) := by
  rw [tagWordStackCount_val]
  rcases c with _ | _ | c
  · rfl
  · rfl
  · rw [decide_eq_true (by omega), decide_eq_true (by omega)]

private lemma winOkR_pair (t₁ : TokR) (d₁ : ℕ) (t₂ : TokR) (d₂ : ℕ)
    (o : Option (TokR × WordStackCountTag)) :
    winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) o =
      ((t₁ != t₂) && !(t₁ == .R0 && t₂ == .R1 && decide (4 ≤ d₂))) := by
  dsimp only [winOkR]
  rw [tag_ge4_eq]

private lemma winOkL_pair (t₁ : TokL) (d₁ : ℕ) (t₂ : TokL) (d₂ : ℕ)
    (o : Option (TokL × WordStackCountTag)) :
    winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) o =
      ((t₁ != t₂) && (!(t₁ == .L0) || d₁ == 0) && (!(t₂ == .L0) || d₂ == 0) &&
        !(t₁ == .L0 && t₂ == .LW)) := by
  dsimp only [winOkL]
  rw [tag_eq0_eq, tag_eq0_eq]

private lemma checkWinTailR_eq : ∀ xs : List (TokR × ℕ),
    (checkWordStackWindows winOkR xs && checkWordStackTail tailOkR xs) = validR xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      change (winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
        tailOkR (t₂, tagWordStackCount d₂)) = validR [(t₁, d₁), (t₂, d₂)]
      rw [winOkR_pair]
      cases t₁ <;> cases t₂ <;> simp [tailOkR, validR]
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkR_pair]
      cases t₁ <;> cases t₂
      · rfl
      · by_cases h4 : 4 ≤ d₂ <;> simp [validR, h4]
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl

private lemma checkWinTailL_eq : ∀ xs : List (TokL × ℕ),
    (checkWordStackWindows winOkL xs && checkWordStackTail tailOkL xs) = validLWT xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      change (winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
        tailOkL (t₂, tagWordStackCount d₂)) = validLWT [(t₁, d₁), (t₂, d₂)]
      rw [winOkL_pair]
      cases t₁ <;> cases t₂ <;> cases d₁ <;> cases d₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailL_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkL_pair]
      cases t₁ <;> cases t₂ <;> cases d₁ <;> cases d₂ <;> rfl

private lemma foldr_dfaL_eq : ∀ xs : List (TokL × ℕ),
    xs.foldr (fun f q => dfaStepL q (f.1, tagWordStackCount f.2)) 0 = dfaStL xs
  | [] => rfl
  | f :: rest => by
      change dfaStepL (rest.foldr (fun f q => dfaStepL q (f.1, tagWordStackCount f.2)) 0)
        (f.1, tagWordStackCount f.2) = dfaStepL (dfaStL rest) (f.1, tagWordStackCount f.2)
      rw [foldr_dfaL_eq rest]

private lemma evalDfaL_eq (m : StackMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    evalOneSidedDfa dfaL m L R = ((dfaStL L).val != 4) := by
  unfold evalOneSidedDfa dfaL
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [foldr_dfaL_eq L]

private lemma evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = (headL s.mode s.L && validL s.L && validR s.R) := by
  have hL := checkWinTailL_eq s.L
  have hR := checkWinTailR_eq s.R
  have hdfa := evalDfaL_eq s.mode s.L s.R
  have hhdL : headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) =
      headL s.mode s.L := by
    cases s.mode <;> (cases s.L with | nil => rfl | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl)
  change (headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) &&
    true &&
    checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R &&
    checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R &&
    evalOneSidedDfa dfaL s.mode s.L s.R) = (headL s.mode s.L && validL s.L && validR s.R)
  rw [hhdL, hdfa]
  unfold validL
  rw [← hL, ← hR]
  cases headL s.mode s.L <;> cases checkWordStackWindows winOkL s.L <;>
    cases checkWordStackTail tailOkL s.L <;>
    cases checkWordStackWindows winOkR s.R <;> cases checkWordStackTail tailOkR s.R <;>
    cases ((dfaStL s.L).val != 4) <;> rfl

private lemma evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      headL s.mode s.L = true ∧ validL s.L = true ∧ validR s.R = true := by
  rw [evalOneSidedValid_eq, Bool.and_eq_true, Bool.and_eq_true, and_assoc]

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
  ⟨.mBR, [(.L1, 0)], []⟩
private def s_1 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 1)], []⟩
private def s_2 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2)], [(.R1, 0)]⟩
private def s_5 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 1)], [(.R0, 0), (.R1, 1)]⟩
private def s_7 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0)], [(.R0, 2), (.R1, 1)]⟩
private def s_46 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], []⟩
private def s_130 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 3), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], []⟩
private def s_200 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 0), (.LW, 0), (.L1, 3), (.LW, 0), (.L1, 12)], [(.R1, 1), (.R0, 1), (.RW, 0), (.R1, 1)]⟩
private def s_300 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 9)], [(.R0, 16), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_400 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 1), (.L0, 0), (.L1, 2), (.LW, 0), (.L1, 12)], [(.R0, 3), (.R1, 0), (.R0, 0), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_500 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 1), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R1, 7), (.RW, 0), (.R1, 12), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_600 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.LW, 0), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 6), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R0, 3), (.R1, 0)]⟩
private def s_700 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.LW, 0), (.L1, 12)], []⟩
private def s_800 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 2), (.LW, 0), (.L1, 18)], [(.R0, 0), (.R1, 0), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 3), (.RW, 1), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_900 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 1), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R1, 2), (.R0, 4), (.RW, 0), (.R1, 1), (.RW, 0), (.R1, 5), (.R0, 3), (.RW, 1), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_1000 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [], [(.R0, 1), (.RW, 0), (.R1, 2), (.R0, 3), (.RW, 0), (.R1, 1), (.R0, 0), (.RW, 1), (.R1, 8), (.RW, 0), (.R1, 5), (.R0, 3), (.RW, 1), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_1100 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 6), (.L0, 0), (.L1, 8), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], []⟩
private def s_1200 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 1), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R1, 6), (.R0, 3), (.RW, 0), (.R1, 1), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_1300 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 6), (.L0, 0), (.L1, 0), (.LW, 2), (.L1, 5), (.L0, 0), (.L1, 2), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 2), (.LW, 0), (.L1, 12)], [(.R0, 3), (.RW, 0), (.R1, 1)]⟩
private def s_1400 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.LW, 0), (.L1, 12)], [(.R0, 1), (.R1, 0), (.R0, 3), (.RW, 0), (.R1, 1), (.R0, 1), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_1500 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 2), (.L0, 0), (.L1, 12), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.LW, 0), (.L1, 12)], [(.R0, 0), (.R1, 0), (.R0, 1), (.RW, 0), (.R1, 7), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_1600 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 3)], [(.R1, 7), (.R0, 3), (.RW, 0), (.R1, 1), (.R0, 6), (.RW, 0), (.R1, 1), (.RW, 0), (.R1, 13), (.RW, 0), (.R1, 7), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_1700 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.LW, 0), (.L1, 0)], [(.R0, 2), (.RW, 0), (.R1, 1), (.R0, 4), (.RW, 1), (.R1, 8), (.RW, 0), (.R1, 13), (.RW, 0), (.R1, 7), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_1800 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 2), (.L1, 5), (.L0, 0), (.L1, 6), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R1, 2), (.R0, 3), (.RW, 0), (.R1, 1)]⟩
private def s_1900 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 1), (.L0, 0), (.L1, 2), (.LW, 1), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 8), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R0, 2), (.RW, 0), (.R1, 1), (.R0, 1), (.RW, 0), (.R1, 1)]⟩
private def s_2000 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 1), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 8), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R1, 2), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_2100 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R0, 3), (.R1, 0), (.R0, 1), (.RW, 0), (.R1, 7), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_2200 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.LW, 1), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 8), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R0, 10), (.RW, 0), (.R1, 1)]⟩
private def s_2300 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 1), (.L0, 0), (.L1, 2), (.LW, 1), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 8), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 1), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R0, 2), (.RW, 0), (.R1, 1), (.R0, 1), (.RW, 0), (.R1, 1)]⟩
private def s_2400 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 2), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 1), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 9), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R0, 0), (.R1, 0), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_2500 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 1), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 2), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 9), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R1, 0), (.R0, 3), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_2600 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L0, 0), (.L1, 8), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.LW, 1), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 8), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 2), (.L1, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 9), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 2), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 6)], [(.R1, 8)]⟩
private def s_2700 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 1), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 9)], [(.R1, 0), (.R0, 1), (.RW, 0), (.R1, 13), (.R0, 5), (.RW, 0), (.R1, 7), (.RW, 2), (.R1, 7), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_2800 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 4), (.L0, 0), (.L1, 8), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 2), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.RW, 0), (.R1, 1), (.R0, 1), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_2900 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 4), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.RW, 3), (.R1, 7), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_3000 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 2), (.LW, 3), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.RW, 0), (.R0, 5), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_3100 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 3), (.L0, 0), (.L1, 8), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R0, 0), (.RW, 0), (.R1, 1), (.R0, 1), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_3200 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R0, 0), (.RW, 4), (.R1, 7), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_3300 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 1), (.LW, 4), (.L1, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R0, 5), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_3319 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.LW, 3), (.L1, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R0, 4), (.RW, 0), (.R1, 7), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_2901 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 0), (.LW, 3), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 6), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 7), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩
private def s_3320 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 3), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 5), (.L0, 0), (.L1, 0), (.LW, 0), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 3), (.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R0, 4), (.RW, 4), (.R1, 7), (.R0, 1), (.RW, 0), (.R1, 5), (.R0, 5), (.RW, 2), (.R1, 5), (.R0, 5), (.RW, 0), (.R1, 1)]⟩

private lemma hop_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := rfl
private lemma hop_1_2 : iterGuardedStack stepStack 1 s_1 = some s_2 := rfl
private lemma hop_2_5 : iterGuardedStack stepStack 3 s_2 = some s_5 := rfl
private lemma hop_5_7 : iterGuardedStack stepStack 2 s_5 = some s_7 := rfl
private lemma hop_7_46 : iterGuardedStack stepStack 39 s_7 = some s_46 := rfl
private lemma hop_46_130 : iterGuardedStack stepStack 84 s_46 = some s_130 := rfl
private lemma hop_130_200 : iterGuardedStack stepStack 70 s_130 = some s_200 := rfl
private lemma hop_200_300 : iterGuardedStack stepStack 100 s_200 = some s_300 := rfl
private lemma hop_300_400 : iterGuardedStack stepStack 100 s_300 = some s_400 := rfl
private lemma hop_400_500 : iterGuardedStack stepStack 100 s_400 = some s_500 := rfl
private lemma hop_500_600 : iterGuardedStack stepStack 100 s_500 = some s_600 := rfl
private lemma hop_600_700 : iterGuardedStack stepStack 100 s_600 = some s_700 := rfl
private lemma hop_700_800 : iterGuardedStack stepStack 100 s_700 = some s_800 := rfl
private lemma hop_800_900 : iterGuardedStack stepStack 100 s_800 = some s_900 := rfl
private lemma hop_900_1000 : iterGuardedStack stepStack 100 s_900 = some s_1000 := rfl
private lemma hop_1000_1100 : iterGuardedStack stepStack 100 s_1000 = some s_1100 := rfl
private lemma hop_1100_1200 : iterGuardedStack stepStack 100 s_1100 = some s_1200 := rfl
private lemma hop_1200_1300 : iterGuardedStack stepStack 100 s_1200 = some s_1300 := rfl
private lemma hop_1300_1400 : iterGuardedStack stepStack 100 s_1300 = some s_1400 := rfl
private lemma hop_1400_1500 : iterGuardedStack stepStack 100 s_1400 = some s_1500 := rfl
private lemma hop_1500_1600 : iterGuardedStack stepStack 100 s_1500 = some s_1600 := rfl
private lemma hop_1600_1700 : iterGuardedStack stepStack 100 s_1600 = some s_1700 := rfl
private lemma hop_1700_1800 : iterGuardedStack stepStack 100 s_1700 = some s_1800 := rfl
private lemma hop_1800_1900 : iterGuardedStack stepStack 100 s_1800 = some s_1900 := rfl
private lemma hop_1900_2000 : iterGuardedStack stepStack 100 s_1900 = some s_2000 := rfl
private lemma hop_2000_2100 : iterGuardedStack stepStack 100 s_2000 = some s_2100 := rfl
private lemma hop_2100_2200 : iterGuardedStack stepStack 100 s_2100 = some s_2200 := rfl
private lemma hop_2200_2300 : iterGuardedStack stepStack 100 s_2200 = some s_2300 := rfl
private lemma hop_2300_2400 : iterGuardedStack stepStack 100 s_2300 = some s_2400 := rfl
private lemma hop_2400_2500 : iterGuardedStack stepStack 100 s_2400 = some s_2500 := rfl
private lemma hop_2500_2600 : iterGuardedStack stepStack 100 s_2500 = some s_2600 := rfl
private lemma hop_2600_2700 : iterGuardedStack stepStack 100 s_2600 = some s_2700 := rfl
private lemma hop_2700_2800 : iterGuardedStack stepStack 100 s_2700 = some s_2800 := rfl
private lemma hop_2800_2900 : iterGuardedStack stepStack 100 s_2800 = some s_2900 := rfl
private lemma hop_2900_3000 : iterGuardedStack stepStack 100 s_2900 = some s_3000 := rfl
private lemma hop_3000_3100 : iterGuardedStack stepStack 100 s_3000 = some s_3100 := rfl
private lemma hop_3100_3200 : iterGuardedStack stepStack 100 s_3100 = some s_3200 := rfl
private lemma hop_3200_3300 : iterGuardedStack stepStack 100 s_3200 = some s_3300 := rfl
private lemma hop_3300_3319 : iterGuardedStack stepStack 19 s_3300 = some s_3319 := rfl

private lemma orb_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := hop_0_1
private lemma orb_2 : iterGuardedStack stepStack 2 s₀ = some s_2 :=
  iterStack_trans_eq 1 1 2 s₀ s_1 s_2 rfl orb_1 hop_1_2
private lemma orb_5 : iterGuardedStack stepStack 5 s₀ = some s_5 :=
  iterStack_trans_eq 2 3 5 s₀ s_2 s_5 rfl orb_2 hop_2_5
private lemma orb_7 : iterGuardedStack stepStack 7 s₀ = some s_7 :=
  iterStack_trans_eq 5 2 7 s₀ s_5 s_7 rfl orb_5 hop_5_7
private lemma orb_46 : iterGuardedStack stepStack 46 s₀ = some s_46 :=
  iterStack_trans_eq 7 39 46 s₀ s_7 s_46 rfl orb_7 hop_7_46
private lemma orb_130 : iterGuardedStack stepStack 130 s₀ = some s_130 :=
  iterStack_trans_eq 46 84 130 s₀ s_46 s_130 rfl orb_46 hop_46_130
private lemma orb_200 : iterGuardedStack stepStack 200 s₀ = some s_200 :=
  iterStack_trans_eq 130 70 200 s₀ s_130 s_200 rfl orb_130 hop_130_200
private lemma orb_300 : iterGuardedStack stepStack 300 s₀ = some s_300 :=
  iterStack_trans_eq 200 100 300 s₀ s_200 s_300 rfl orb_200 hop_200_300
private lemma orb_400 : iterGuardedStack stepStack 400 s₀ = some s_400 :=
  iterStack_trans_eq 300 100 400 s₀ s_300 s_400 rfl orb_300 hop_300_400
private lemma orb_500 : iterGuardedStack stepStack 500 s₀ = some s_500 :=
  iterStack_trans_eq 400 100 500 s₀ s_400 s_500 rfl orb_400 hop_400_500
private lemma orb_600 : iterGuardedStack stepStack 600 s₀ = some s_600 :=
  iterStack_trans_eq 500 100 600 s₀ s_500 s_600 rfl orb_500 hop_500_600
private lemma orb_700 : iterGuardedStack stepStack 700 s₀ = some s_700 :=
  iterStack_trans_eq 600 100 700 s₀ s_600 s_700 rfl orb_600 hop_600_700
private lemma orb_800 : iterGuardedStack stepStack 800 s₀ = some s_800 :=
  iterStack_trans_eq 700 100 800 s₀ s_700 s_800 rfl orb_700 hop_700_800
private lemma orb_900 : iterGuardedStack stepStack 900 s₀ = some s_900 :=
  iterStack_trans_eq 800 100 900 s₀ s_800 s_900 rfl orb_800 hop_800_900
private lemma orb_1000 : iterGuardedStack stepStack 1000 s₀ = some s_1000 :=
  iterStack_trans_eq 900 100 1000 s₀ s_900 s_1000 rfl orb_900 hop_900_1000
private lemma orb_1100 : iterGuardedStack stepStack 1100 s₀ = some s_1100 :=
  iterStack_trans_eq 1000 100 1100 s₀ s_1000 s_1100 rfl orb_1000 hop_1000_1100
private lemma orb_1200 : iterGuardedStack stepStack 1200 s₀ = some s_1200 :=
  iterStack_trans_eq 1100 100 1200 s₀ s_1100 s_1200 rfl orb_1100 hop_1100_1200
private lemma orb_1300 : iterGuardedStack stepStack 1300 s₀ = some s_1300 :=
  iterStack_trans_eq 1200 100 1300 s₀ s_1200 s_1300 rfl orb_1200 hop_1200_1300
private lemma orb_1400 : iterGuardedStack stepStack 1400 s₀ = some s_1400 :=
  iterStack_trans_eq 1300 100 1400 s₀ s_1300 s_1400 rfl orb_1300 hop_1300_1400
private lemma orb_1500 : iterGuardedStack stepStack 1500 s₀ = some s_1500 :=
  iterStack_trans_eq 1400 100 1500 s₀ s_1400 s_1500 rfl orb_1400 hop_1400_1500
private lemma orb_1600 : iterGuardedStack stepStack 1600 s₀ = some s_1600 :=
  iterStack_trans_eq 1500 100 1600 s₀ s_1500 s_1600 rfl orb_1500 hop_1500_1600
private lemma orb_1700 : iterGuardedStack stepStack 1700 s₀ = some s_1700 :=
  iterStack_trans_eq 1600 100 1700 s₀ s_1600 s_1700 rfl orb_1600 hop_1600_1700
private lemma orb_1800 : iterGuardedStack stepStack 1800 s₀ = some s_1800 :=
  iterStack_trans_eq 1700 100 1800 s₀ s_1700 s_1800 rfl orb_1700 hop_1700_1800
private lemma orb_1900 : iterGuardedStack stepStack 1900 s₀ = some s_1900 :=
  iterStack_trans_eq 1800 100 1900 s₀ s_1800 s_1900 rfl orb_1800 hop_1800_1900
private lemma orb_2000 : iterGuardedStack stepStack 2000 s₀ = some s_2000 :=
  iterStack_trans_eq 1900 100 2000 s₀ s_1900 s_2000 rfl orb_1900 hop_1900_2000
private lemma orb_2100 : iterGuardedStack stepStack 2100 s₀ = some s_2100 :=
  iterStack_trans_eq 2000 100 2100 s₀ s_2000 s_2100 rfl orb_2000 hop_2000_2100
private lemma orb_2200 : iterGuardedStack stepStack 2200 s₀ = some s_2200 :=
  iterStack_trans_eq 2100 100 2200 s₀ s_2100 s_2200 rfl orb_2100 hop_2100_2200
private lemma orb_2300 : iterGuardedStack stepStack 2300 s₀ = some s_2300 :=
  iterStack_trans_eq 2200 100 2300 s₀ s_2200 s_2300 rfl orb_2200 hop_2200_2300
private lemma orb_2400 : iterGuardedStack stepStack 2400 s₀ = some s_2400 :=
  iterStack_trans_eq 2300 100 2400 s₀ s_2300 s_2400 rfl orb_2300 hop_2300_2400
private lemma orb_2500 : iterGuardedStack stepStack 2500 s₀ = some s_2500 :=
  iterStack_trans_eq 2400 100 2500 s₀ s_2400 s_2500 rfl orb_2400 hop_2400_2500
private lemma orb_2600 : iterGuardedStack stepStack 2600 s₀ = some s_2600 :=
  iterStack_trans_eq 2500 100 2600 s₀ s_2500 s_2600 rfl orb_2500 hop_2500_2600
private lemma orb_2700 : iterGuardedStack stepStack 2700 s₀ = some s_2700 :=
  iterStack_trans_eq 2600 100 2700 s₀ s_2600 s_2700 rfl orb_2600 hop_2600_2700
private lemma orb_2800 : iterGuardedStack stepStack 2800 s₀ = some s_2800 :=
  iterStack_trans_eq 2700 100 2800 s₀ s_2700 s_2800 rfl orb_2700 hop_2700_2800
private lemma orb_2900 : iterGuardedStack stepStack 2900 s₀ = some s_2900 :=
  iterStack_trans_eq 2800 100 2900 s₀ s_2800 s_2900 rfl orb_2800 hop_2800_2900
private lemma orb_3000 : iterGuardedStack stepStack 3000 s₀ = some s_3000 :=
  iterStack_trans_eq 2900 100 3000 s₀ s_2900 s_3000 rfl orb_2900 hop_2900_3000
private lemma orb_3100 : iterGuardedStack stepStack 3100 s₀ = some s_3100 :=
  iterStack_trans_eq 3000 100 3100 s₀ s_3000 s_3100 rfl orb_3000 hop_3000_3100
private lemma orb_3200 : iterGuardedStack stepStack 3200 s₀ = some s_3200 :=
  iterStack_trans_eq 3100 100 3200 s₀ s_3100 s_3200 rfl orb_3100 hop_3100_3200
private lemma orb_3300 : iterGuardedStack stepStack 3300 s₀ = some s_3300 :=
  iterStack_trans_eq 3200 100 3300 s₀ s_3200 s_3300 rfl orb_3200 hop_3200_3300
private lemma orb_3319 : iterGuardedStack stepStack 3319 s₀ = some s_3319 :=
  iterStack_trans_eq 3300 19 3319 s₀ s_3300 s_3319 rfl orb_3300 hop_3300_3319

private lemma specL_word_inj : Function.Injective specL.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

private lemma specR_word_inj : Function.Injective specR.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

private lemma audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mAL, .mEL, .mCR, .mBR, .mFR], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.L0, .L1, .LW], [.R0, .R1, .RW],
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
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩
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
          fun _ => rfl, fun _ => by decide, fun _ => ⟨0, by decide, 1, by decide, by decide⟩⟩

private lemma audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mAL => exact ⟨0, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mEL => exact ⟨4, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mCR => exact ⟨2, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBR => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mFR => exact ⟨5, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩

private lemma audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨3, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mAL => change some (0 : Fin 6) ≠ some 3; decide
  | mEL => change some (4 : Fin 6) ≠ some 3; decide
  | mCR => change some (2 : Fin 6) ≠ some 3; decide
  | mBR => change some (1 : Fin 6) ≠ some 3; decide
  | mFR => change some (5 : Fin 6) ≠ some 3; decide

private def depthRPair : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.R1, 0) :: (.RW, 0) :: depthRPair k

private lemma validR_depthRPair : ∀ k : ℕ, validR (depthRPair k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => validR_depthRPair (k + 1)

private lemma length_depthRPair : ∀ k : ℕ, (depthRPair k).length = 2 * k
  | 0 => rfl
  | k + 1 => by change (depthRPair k).length + 2 = 2 * (k + 1); rw [length_depthRPair k]; omega

private lemma audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mAL, [], depthRPair D⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, rfl, validR_depthRPair D⟩, ?_⟩
  change D ≤ 0 + (depthRPair D).length
  rw [length_depthRPair D]; omega

private lemma orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨46, 130, s_46, s_130, by decide, by decide, by decide, orb_46, orb_130,
    by decide, by decide, by decide⟩

private lemma orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.L.length ∧
       12 ≤ guardedStackBitLen specL s_nd1.L ∧
       guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L) :=
  ⟨46, 130, s_46, s_130, by decide, by decide, by decide, orb_46, orb_130,
    by decide, by decide, by decide⟩

private lemma orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.LW, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨3319, s_3319, s_3320, by decide, orb_3319, rfl,
    3, s_3320.L, rfl, by decide, ⟨(.LW, 3), rfl⟩⟩

private lemma orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.RW, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨2900, s_2900, s_2901, by decide, orb_2900, rfl,
    3, s_2901.R, rfl, by decide, ⟨(.RW, 3), rfl⟩⟩

private lemma orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mBR => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mCR => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mAL => exact ⟨2, s_2, by decide, orb_2, rfl⟩
  | mEL => exact ⟨5, s_5, by decide, orb_5, rfl⟩
  | mFR => exact ⟨7, s_7, by decide, orb_7, rfl⟩


-- ============================================================================
-- Section 3b: Basic `ListBlank` / `^` Algebra & `validL`/`validR` Tail Helpers
-- ============================================================================

private lemma head_default : (default : ListBlank (Fin 2)).head = 0 := rfl
private lemma tail_default : (default : ListBlank (Fin 2)).tail = default := rfl

private lemma default_nth : ∀ n : ℕ, (default : ListBlank (Fin 2)).nth n = 0
  | 0 => rfl
  | n + 1 => by rw [ListBlank.nth_succ, tail_default, default_nth n]

private lemma zero_cons_default : (0 : Fin 2) >> (default : ListBlank (Fin 2)) = default := by
  apply ListBlank.ext; intro i
  cases i with
  | zero => rfl
  | succ i => rw [ListBlank.nth_succ, ListBlank.tail_cons, default_nth, default_nth]

private lemma lb_cons_inj {a b : Fin 2} {s t : ListBlank (Fin 2)} (h : a >> s = b >> t) :
    a = b ∧ s = t := by
  have hh := congrArg ListBlank.head h
  have ht := congrArg ListBlank.tail h
  rw [ListBlank.head_cons, ListBlank.head_cons] at hh
  rw [ListBlank.tail_cons, ListBlank.tail_cons] at ht
  exact ⟨hh, ht⟩

private lemma listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private lemma list_pow_zero_eq (w : List (Fin 2)) : (w ^ 0 : List (Fin 2)) = [] := rfl
private lemma list_pow_succ_left (w : List (Fin 2)) (n : ℕ) :
    (w ^ (n + 1) : List (Fin 2)) = w ++ (w ^ n : List (Fin 2)) := rfl

private lemma list_pow_add (w : List (Fin 2)) (a b : ℕ) :
    (w ^ (a + b) : List (Fin 2)) = (w ^ a : List (Fin 2)) ++ (w ^ b : List (Fin 2)) := by
  induction a with
  | zero => rw [Nat.zero_add, list_pow_zero_eq, List.nil_append]
  | succ a ih =>
      rw [Nat.succ_add, list_pow_succ_left, list_pow_succ_left, ih, List.append_assoc]

private lemma list_pow_length (w : List (Fin 2)) (n : ℕ) :
    (w ^ n : List (Fin 2)).length = n * w.length := by
  induction n with
  | zero => simp [list_pow_zero_eq]
  | succ n ih => rw [list_pow_succ_left, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma append_assoc_lb (a b : List (Fin 2)) (t : ListBlank (Fin 2)) :
    (a ++ b) +> t = a +> (b +> t) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ListBlank.append, ih]

private lemma encL_nil : encGuardedHalf specL [] = default := rfl
private lemma encR_nil : encGuardedHalf specR [] = default := rfl

private lemma encL_cons_L0 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: xs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _
  rw [Nat.one_mul]

private lemma encL_cons_L1 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _
  rw [Nat.one_mul]

private lemma encL_cons_LW (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, d) :: xs) =
      (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _
  rw [Nat.one_mul]

private lemma encR_cons_R0 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: xs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _
  rw [Nat.one_mul]

private lemma encR_cons_R1 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _
  rw [Nat.one_mul]

private lemma encR_cons_RW (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RW, d) :: xs) =
      (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _
  rw [Nat.one_mul]

private lemma lb_pow_0_succ (n : ℕ) (t : ListBlank (Fin 2)) :
    (([0] : List (Fin 2)) ^ (n + 1)) +> t = (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ n) +> t) := rfl

private lemma lb_pow_1_succ (n : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (n + 1)) +> t = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ n) +> t) := rfl

private lemma lb_pow_LW_succ (n : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (n + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ n) +> t) := rfl

private lemma lb_pow_RW_succ (n : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (n + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ n) +> t) := rfl

private lemma validR_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validR (f :: rest) = true → validR rest = true
  | _, [], _ => rfl
  | (.R0, _), (.R0, _) :: _, hv => by nomatch hv
  | (.R0, _), (.RW, _) :: _, hv => hv
  | (.R0, _), (.R1, c) :: rest, hv => by
      change (if 4 ≤ c then false else validR ((.R1, c) :: rest)) = true at hv
      by_cases h4 : 4 ≤ c
      · rw [if_pos h4] at hv; nomatch hv
      · rw [if_neg h4] at hv; exact hv
  | (.R1, _), (.R1, _) :: _, hv => by nomatch hv
  | (.R1, _), (.R0, _) :: _, hv => hv
  | (.R1, _), (.RW, _) :: _, hv => hv
  | (.RW, _), (.RW, _) :: _, hv => by nomatch hv
  | (.RW, _), (.R0, _) :: _, hv => hv
  | (.RW, _), (.R1, _) :: _, hv => hv

private lemma validR_R0_R1_lt4 {z c : ℕ} {rest : List (TokR × ℕ)}
    (hv : validR ((.R0, z) :: (.R1, c) :: rest) = true) : c < 4 := by
  change (if 4 ≤ c then false else validR ((.R1, c) :: rest)) = true at hv
  by_cases h4 : 4 ≤ c
  · rw [if_pos h4] at hv; nomatch hv
  · omega

private lemma validLWT_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validLWT (f :: rest) = true → validLWT rest = true
  | _, [], _ => rfl
  | (t₁, d₁), (t₂, d₂) :: rest, hv => by
      cases t₁ <;> cases t₂ <;> cases d₁ <;> cases d₂ <;> first | exact hv | nomatch hv

private lemma dfaStL_cons (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) :
    dfaStL ((t, d) :: rest) =
      if (dfaStL rest).val == 4 then ⟨4, by decide⟩
      else match t with
        | .L0 =>
            if (dfaStL rest).val == 3 then ⟨4, by decide⟩
            else if (dfaStL rest).val == 1 then ⟨2, by decide⟩
            else ⟨0, by decide⟩
        | .L1 =>
            if (d == 0) && (dfaStL rest).val == 2 then ⟨3, by decide⟩
            else if decide (2 ≤ d) then ⟨1, by decide⟩
            else ⟨0, by decide⟩
        | .LW => ⟨0, by decide⟩ := by
  change dfaStepL (dfaStL rest) (t, tagWordStackCount d) = _
  unfold dfaStepL
  dsimp only
  rw [tag_eq0_eq, tag_ge2_eq]
  rfl

private lemma dfaStL_ne4_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (h : ((dfaStL (f :: rest)).val != 4) = true) :
    ((dfaStL rest).val != 4) = true := by
  rcases f with ⟨t, d⟩
  rw [dfaStL_cons] at h
  by_cases h4 : (dfaStL rest).val == 4
  · rw [if_pos h4] at h; nomatch h
  · cases heq : (dfaStL rest).val == 4
    · simpa [bne] using heq
    · exact absurd heq h4

private lemma validL_tail {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (hv : validL (f :: rest) = true) : validL rest = true := by
  unfold validL at hv ⊢
  rw [Bool.and_eq_true] at hv ⊢
  exact ⟨validLWT_tail hv.1, dfaStL_ne4_tail hv.2⟩

private lemma validL_ban_010_ge2 {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L0, 0) :: (.L1, 0) :: (.L0, 0) :: (.L1, d) :: rest) = true) :
    d < 2 := by
  have hv4 := validL_tail (validL_tail (validL_tail (validL_tail hv)))
  have hne4 : ¬ ((dfaStL rest).val == 4) = true := by
    intro h4
    have h := (Bool.and_eq_true _ _ |>.mp hv4).2
    rw [bne, h4] at h; nomatch h
  by_cases hd : 2 ≤ d
  · have hs1 : dfaStL ((.L1, d) :: rest) = ⟨1, by decide⟩ := by
      rw [dfaStL_cons, if_neg hne4]
      dsimp only
      have hd0 : (d == 0) = false := by cases d with | zero => omega | succ _ => rfl
      rw [hd0, Bool.false_and, if_neg (by decide), if_pos (decide_eq_true hd)]
    have hs2 : dfaStL ((.L0, 0) :: (.L1, d) :: rest) = ⟨2, by decide⟩ := by
      rw [dfaStL_cons, hs1]; rfl
    have hs3 : dfaStL ((.L1, 0) :: (.L0, 0) :: (.L1, d) :: rest) = ⟨3, by decide⟩ := by
      rw [dfaStL_cons, hs2]; rfl
    have hs4 : dfaStL ((.L0, 0) :: (.L1, 0) :: (.L0, 0) :: (.L1, d) :: rest) = ⟨4, by decide⟩ := by
      rw [dfaStL_cons, hs3]; rfl
    have htop := (Bool.and_eq_true _ _ |>.mp hv).2
    rw [hs4] at htop; nomatch htop
  · omega

-- ============================================================================
-- Section 4: Frame Hygiene, `NoAdjNonPrimRawNonComm`, & `GuardedCoalescedWord`
-- ============================================================================

private lemma merged_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → GuardedMergedFrames specR xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_R (validR_tail hv)⟩
      intro _ heq; subst heq
      cases t₁ <;> nomatch hv

private lemma merged_L : ∀ {xs : List (TokL × ℕ)}, validLWT xs = true → GuardedMergedFrames specL xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, d₁) :: (t₂, d₂) :: rest, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_L (validLWT_tail hv)⟩
      intro _ heq; subst heq
      cases t₁ <;> cases d₁ <;> cases d₂ <;> nomatch hv

private lemma noAdjStride0_L : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | (_, _) :: (t₂, d₂) :: rest => ⟨(fun h => nomatch h), noAdjStride0_L ((t₂, d₂) :: rest)⟩

private lemma noAdjStride0_R : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | (_, _) :: (t₂, d₂) :: rest => ⟨(fun h => nomatch h), noAdjStride0_R ((t₂, d₂) :: rest)⟩

private lemma noTripleCommute_L : ∀ {xs : List (TokL × ℕ)}, validLWT xs = true → NoTripleCommute specL xs
  | [] , _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: f₃ :: rest, hv => by
      refine ⟨fun ⟨hc, _⟩ => ?_, noTripleCommute_L (validLWT_tail hv)⟩
      have hne : t₁ ≠ t₂ := (merged_L hv).2.1 (by cases t₁ <;> simp [specL])
      cases t₁ <;> cases t₂ <;> first | exact hne rfl | revert hc; decide

private lemma noTripleCommute_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → NoTripleCommute specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, d₁) :: (t₂, d₂) :: f₃ :: rest, hv => by
      refine ⟨fun ⟨hc, _⟩ => ?_, noTripleCommute_R (validR_tail hv)⟩
      have hne : t₁ ≠ t₂ := (merged_R hv).2.1 (by cases t₁ <;> simp [specR])
      cases t₁ <;> cases t₂ <;> first | exact hne rfl | revert hc; decide

private lemma no3Distinct_L : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: f₃ :: rest => by
      refine ⟨fun ⟨hl1, hl2, _, h12, _, _, _⟩ => ?_, no3Distinct_L ((t₂, d₂) :: f₃ :: rest)⟩
      cases t₁ <;> cases t₂ <;> first | exact h12 rfl | revert hl1; decide | revert hl2; decide

private lemma no3Distinct_R : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | (t₁, _) :: (t₂, d₂) :: f₃ :: rest => by
      refine ⟨fun ⟨hl1, hl2, _, h12, _, _, _⟩ => ?_, no3Distinct_R ((t₂, d₂) :: f₃ :: rest)⟩
      cases t₁ <;> cases t₂ <;> first | exact h12 rfl | revert hl1; decide | revert hl2; decide

private lemma anchored_L : ∀ {xs : List (TokL × ℕ)}, validLWT xs = true → GuardedAnchoredFrames specL xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | L0 => nomatch hv
      | L1 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | LW => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | (_, _) :: (t₂, d₂) :: rest, hv =>
      show GuardedAnchoredFrames specL ((t₂, d₂) :: rest) from anchored_L (validLWT_tail hv)

private lemma anchored_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → GuardedAnchoredFrames specR xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | R0 => nomatch hv
      | R1 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | RW => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | (_, _) :: (t₂, d₂) :: rest, hv =>
      show GuardedAnchoredFrames specR ((t₂, d₂) :: rest) from anchored_R (validR_tail hv)

-- Master Proper-Power Killer (`not_pp_unique_one_run` + cyclic rotation + bitflip)

private lemma getElem_pow_bit (b : Fin 2) (n i : ℕ) (hi : i < n) :
    (([b] : List (Fin 2)) ^ n)[i]? = some b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by omega)

private lemma getElem_pow_word6 (w : List (Fin 2)) (hw : w.length = 6)
    (n i : ℕ) (hi : i < 6 * n) :
    (w ^ n)[i]? = w[i % 6]? := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [list_pow_succ_left]
      by_cases hlt : i < 6
      · rw [List.getElem?_append_left (by omega), Nat.mod_eq_of_lt hlt]
      · rw [List.getElem?_append_right (by omega), hw, ih (i - 6) (by omega),
          show i % 6 = (i - 6) % 6 by
            conv_lhs => rw [show i = (i - 6) + 6 by omega]
            rw [Nat.add_mod_right]]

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

private lemma not_pp_unique_one_run (a K : ℕ) (hK : 1 ≤ K) (rest : List (Fin 2))
    (hrest_len : 1 ≤ rest.length)
    (h0 : rest[0]? = some 0)
    (hlast : rest[rest.length - 1]? = some 0)
    (hwin : ∀ j : ℕ, j < rest.length →
      ∃ r : ℕ, r < K ∧ (j + r < rest.length → rest[j + r]? = some 0)) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + K) ++ rest) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set v := ([1] : List (Fin 2)) ^ (a + K) ++ rest
  have honelen : (([1] : List (Fin 2)) ^ (a + K)).length = a + K := by
    rw [list_pow_length]; change (a + K) * 1 = a + K; omega
  have hvlen : v.length = a + K + rest.length := by
    rw [List.length_append, honelen]
  have hp : p < v.length := by omega
  have hv_one : ∀ i : ℕ, i < a + K → v[i]? = some 1 := by
    intro i hi
    rw [List.getElem?_append_left (by omega), getElem_pow_bit 1 (a + K) i hi]
  have hv_rest : ∀ j : ℕ, j < rest.length → v[a + K + j]? = rest[j]? := by
    intro j _
    rw [List.getElem?_append_right (by omega), honelen, show a + K + j - (a + K) = j by omega]
  by_cases hpa : p ≤ a
  · have hend := rot_getElem hp (i := v.length - 1) (by omega) hrot
    have hv_end : v[v.length - 1]? = some 0 := by
      rw [show v.length - 1 = a + K + (rest.length - 1) by omega,
        hv_rest (rest.length - 1) (by omega), hlast]
    have hidx : (v.length - 1 + p) % v.length = p - 1 := by
      rw [show v.length - 1 + p = (p - 1) + v.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hv_end, hidx, hv_one (p - 1) (by omega)] at hend
    nomatch hend
  · by_cases hpK : p < a + K
    · set m := a + K - p
      have hm_lt : m < a + K := by omega
      have hrot_m := rot_getElem hp (i := m) (by omega) hrot
      have hmp : (m + p) % v.length = a + K + 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hv_one m hm_lt, hmp, hv_rest 0 hrest_len, h0] at hrot_m
      nomatch hrot_m
    · set j := p - (a + K)
      have hj : j < rest.length := by omega
      rcases hwin j hj with ⟨r, hrK, hr0⟩
      by_cases hjr : j + r < rest.length
      · have hrot_r := rot_getElem hp (i := r) (by omega) hrot
        have hrp : (r + p) % v.length = a + K + (j + r) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hv_one r (by omega), hrp, hv_rest (j + r) hjr, hr0 hjr] at hrot_r
        nomatch hrot_r
      · set r' := rest.length - 1 - j
        have hr'K : r' < K := by omega
        have hrot_r' := rot_getElem hp (i := r') (by omega) hrot
        have hr'p : (r' + p) % v.length = a + K + (rest.length - 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hv_one r' (by omega), hr'p, hv_rest (rest.length - 1) (by omega), hlast] at hrot_r'
        nomatch hrot_r'

-- Instantiations of `not_pp_unique_one_run` for all valid `TokL` / `TokR` pairs!

private lemma not_pp_1_0 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False := by
  have hlen : (([0] : List (Fin 2)) ^ (b + 1)).length = b + 1 := by
    rw [list_pow_length]; change (b + 1) * 1 = b + 1; omega
  refine not_pp_unique_one_run a 1 (by decide) (([0] : List (Fin 2)) ^ (b + 1)) (by omega)
    (getElem_pow_bit 0 (b + 1) 0 (by omega))
    (by rw [hlen]; exact getElem_pow_bit 0 (b + 1) b (by omega)) ?_
  intro j hj
  exact ⟨0, by decide, fun _ => by rw [Nat.add_zero]; exact getElem_pow_bit 0 (b + 1) j (by omega)⟩

private lemma not_pp_0_1 (a b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_1_0 b a)

private lemma pow_shift_word (x : List (Fin 2)) (y : List (Fin 2)) (b : ℕ) :
    ((x ++ y) ^ (b + 1)) = x ++ ((y ++ x) ^ b) ++ y := by
  induction b with
  | zero => simp [list_pow_succ_left, list_pow_zero_eq]
  | succ b ih =>
      rw [list_pow_succ_left (x ++ y) (b + 1), ih, list_pow_succ_left (y ++ x) b]
      simp [List.append_assoc]

-- Pair: `[0]^(a+1) ++ [0,1,1,1,1,1]^(b+1)` and swap
private lemma not_pp_0_RW (a b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_bitflip ?_
  rw [List.map_append, map_bitflip_pow, map_bitflip_pow]
  change gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0, 0, 0, 0, 0] : List (Fin 2)) ^ (b + 1)) = true → False
  have hsh := pow_shift_word ([1] : List (Fin 2)) ([0, 0, 0, 0, 0] : List (Fin 2)) b
  change ([1, 0, 0, 0, 0, 0] : List (Fin 2)) ^ (b + 1) =
    [1] ++ (([0, 0, 0, 0, 0, 1] : List (Fin 2)) ^ b) ++ [0, 0, 0, 0, 0] at hsh
  have heq : (([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0, 0, 0, 0, 0] : List (Fin 2)) ^ (b + 1)) =
      (([1] : List (Fin 2)) ^ (a + 2)) ++ ((([0, 0, 0, 0, 0, 1] : List (Fin 2)) ^ b) ++ [0, 0, 0, 0, 0]) := by
    rw [hsh, show ([1] : List (Fin 2)) ^ (a + 2) = ([1] : List (Fin 2)) ^ (a + 1) ++ [1] by
      rw [show a + 2 = (a + 1) + 1 by omega, list_pow_add]; rfl]
    simp [List.append_assoc]
  rw [heq]
  set rest := (([0, 0, 0, 0, 0, 1] : List (Fin 2)) ^ b) ++ ([0, 0, 0, 0, 0] : List (Fin 2))
  have hp6 : (([0, 0, 0, 0, 0, 1] : List (Fin 2)) ^ b).length = 6 * b := by
    rw [list_pow_length]; change b * 6 = 6 * b; omega
  have hrlen : rest.length = 6 * b + 5 := by simp [rest, hp6]
  refine not_pp_unique_one_run a 2 (by decide) rest (by omega) ?_ ?_ ?_
  · cases b with
    | zero => rfl
    | succ b' =>
        rw [List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl (b' + 1) 0 (by omega)]; rfl
  · rw [hrlen, List.getElem?_append_right (by omega), hp6, show 6 * b + 5 - 1 - 6 * b = 4 by omega]; rfl
  · intro j hj
    by_cases hlt : j < 6 * b
    · by_cases hm5 : j % 6 = 5
      · refine ⟨1, by decide, fun _ => ?_⟩
        by_cases hlt1 : j + 1 < 6 * b
        · rw [List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl b (j + 1) hlt1,
            show (j + 1) % 6 = 0 by omega]; rfl
        · rw [List.getElem?_append_right (by omega), hp6, show j + 1 - 6 * b = 0 by omega]; rfl
      · refine ⟨0, by decide, fun _ => ?_⟩
        rw [Nat.add_zero, List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl b j hlt]
        have hlt6 : j % 6 < 6 := Nat.mod_lt j (by decide)
        match hmod : j % 6 with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
        | 5 => exact absurd hmod hm5
        | _ + 6 => omega
    · refine ⟨0, by decide, fun _ => ?_⟩
      rw [Nat.add_zero, List.getElem?_append_right (by omega), hp6]
      have hd : j - 6 * b < 5 := by omega
      match hm : j - 6 * b with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      | _ + 5 => omega

private lemma not_pp_RW_0 (a b : ℕ) :
    gsIsProperPower (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_0_RW b a)

-- Pair: `[1]^(a+1) ++ [0,1,1,1,1,1]^(b+1)` and swap
private lemma not_pp_RW_1 (b a : ℕ) :
    gsIsProperPower (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1) ++ ([1] : List (Fin 2)) ^ (a + 1)) = true → False := by
  have hsh := pow_shift_word ([0] : List (Fin 2)) ([1, 1, 1, 1, 1] : List (Fin 2)) b
  change ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1) =
    [0] ++ (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ b) ++ [1, 1, 1, 1, 1] at hsh
  set pre := ([0] : List (Fin 2)) ++ (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ b)
  have hsplit : (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1) ++ ([1] : List (Fin 2)) ^ (a + 1)) =
      pre ++ (([1] : List (Fin 2)) ^ (a + 6)) := by
    rw [hsh, show ([1] : List (Fin 2)) ^ (a + 6) = [1, 1, 1, 1, 1] ++ ([1] : List (Fin 2)) ^ (a + 1) by
      rw [show a + 6 = 5 + (a + 1) by omega, list_pow_add]; rfl]
    simp [pre, List.append_assoc]
  rw [hsplit]
  refine not_pp_of_rot pre.length (by simp) (rot_append_swap pre _) ?_
  have h0len : ([0] : List (Fin 2)).length = 1 := rfl
  have hp6 : (([1, 1, 1, 1, 1, 0] : List (Fin 2)) ^ b).length = 6 * b := by
    rw [list_pow_length]; change b * 6 = 6 * b; omega
  have hplen : pre.length = 1 + 6 * b := by simp [pre, hp6]; omega
  refine not_pp_unique_one_run a 6 (by decide) pre (by omega) rfl ?_ ?_
  · cases b with
    | zero => rfl
    | succ b' =>
        rw [hplen, List.getElem?_append_right (by rw [h0len]; omega), h0len,
          show 1 + 6 * (b' + 1) - 1 - 1 = 6 * b' + 5 by omega,
          getElem_pow_word6 _ rfl (b' + 1) (6 * b' + 5) (by omega),
          show (6 * b' + 5) % 6 = 5 by omega]; rfl
  · intro j hj
    cases j with
    | zero => exact ⟨0, by decide, fun _ => rfl⟩
    | succ j' =>
        have hj' : j' < 6 * b := by omega
        refine ⟨5 - j' % 6, by omega, fun _ => ?_⟩
        rw [List.getElem?_append_right (by rw [h0len]; omega), h0len,
          show j' + 1 + (5 - j' % 6) - 1 = j' + (5 - j' % 6) by omega,
          getElem_pow_word6 _ rfl b (j' + (5 - j' % 6)) (by omega),
          show (j' + (5 - j' % 6)) % 6 = 5 by omega]; rfl

private lemma not_pp_1_RW (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_RW_1 b a)

-- Pair: `[0,1,0,1,1,1]^(b+1) ++ [1]^(a+1)` and swap
private lemma not_pp_LW_1 (b a : ℕ) :
    gsIsProperPower (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1) ++ ([1] : List (Fin 2)) ^ (a + 1)) = true → False := by
  have hsh := pow_shift_word ([0, 1, 0] : List (Fin 2)) ([1, 1, 1] : List (Fin 2)) b
  change ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1) =
    [0, 1, 0] ++ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ b) ++ [1, 1, 1] at hsh
  set pre := ([0, 1, 0] : List (Fin 2)) ++ (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ b)
  have hsplit : (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1) ++ ([1] : List (Fin 2)) ^ (a + 1)) =
      pre ++ (([1] : List (Fin 2)) ^ (a + 4)) := by
    rw [hsh, show ([1] : List (Fin 2)) ^ (a + 4) = [1, 1, 1] ++ ([1] : List (Fin 2)) ^ (a + 1) by
      rw [show a + 4 = 3 + (a + 1) by omega, list_pow_add]; rfl]
    simp [pre, List.append_assoc]
  rw [hsplit]
  refine not_pp_of_rot pre.length (by simp) (rot_append_swap pre _) ?_
  have h0len : ([0, 1, 0] : List (Fin 2)).length = 3 := rfl
  have hp6 : (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ b).length = 6 * b := by
    rw [list_pow_length]; change b * 6 = 6 * b; omega
  have hplen : pre.length = 3 + 6 * b := by simp [pre, hp6]; omega
  refine not_pp_unique_one_run a 4 (by decide) pre (by omega) rfl ?_ ?_
  · cases b with
    | zero => rfl
    | succ b' =>
        rw [hplen, List.getElem?_append_right (by rw [h0len]; omega), h0len,
          show 3 + 6 * (b' + 1) - 1 - 3 = 6 * b' + 5 by omega,
          getElem_pow_word6 _ rfl (b' + 1) (6 * b' + 5) (by omega),
          show (6 * b' + 5) % 6 = 5 by omega]; rfl
  · intro j hj
    match j with
    | 0 => exact ⟨0, by decide, fun _ => rfl⟩
    | 1 => exact ⟨1, by decide, fun _ => rfl⟩
    | 2 => exact ⟨0, by decide, fun _ => rfl⟩
    | j' + 3 =>
        have hj' : j' < 6 * b := by omega
        by_cases hm3 : j' % 6 ≤ 3
        · refine ⟨3 - j' % 6, by omega, fun _ => ?_⟩
          rw [List.getElem?_append_right (by rw [h0len]; omega), h0len,
            show j' + 3 + (3 - j' % 6) - 3 = j' + (3 - j' % 6) by omega,
            getElem_pow_word6 _ rfl b (j' + (3 - j' % 6)) (by omega),
            show (j' + (3 - j' % 6)) % 6 = 3 by omega]; rfl
        · refine ⟨5 - j' % 6, by omega, fun _ => ?_⟩
          rw [List.getElem?_append_right (by rw [h0len]; omega), h0len,
            show j' + 3 + (5 - j' % 6) - 3 = j' + (5 - j' % 6) by omega,
            getElem_pow_word6 _ rfl b (j' + (5 - j' % 6)) (by omega),
            show (j' + (5 - j' % 6)) % 6 = 5 by omega]; rfl

private lemma not_pp_1_LW (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_LW_1 b a)

-- Pair: `[0,1,0,1,1,1]^(b+1) ++ [0]` (`LW :: L0(0)`)
private lemma not_pp_LW_00 (b : ℕ) :
    gsIsProperPower (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1) ++ ([0] : List (Fin 2))) = true → False := by
  refine not_pp_of_rot (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1)).length (by simp)
    (rot_append_swap _ _) ?_
  refine not_pp_of_bitflip ?_
  rw [List.map_append, map_bitflip_pow]
  change gsIsProperPower (([1] : List (Fin 2)) ++ ([1, 0, 1, 0, 0, 0] : List (Fin 2)) ^ (b + 1)) = true → False
  have hsh := pow_shift_word ([1] : List (Fin 2)) ([0, 1, 0, 0, 0] : List (Fin 2)) b
  change ([1, 0, 1, 0, 0, 0] : List (Fin 2)) ^ (b + 1) =
    [1] ++ (([0, 1, 0, 0, 0, 1] : List (Fin 2)) ^ b) ++ [0, 1, 0, 0, 0] at hsh
  have heq : (([1] : List (Fin 2)) ++ ([1, 0, 1, 0, 0, 0] : List (Fin 2)) ^ (b + 1)) =
      (([1] : List (Fin 2)) ^ (0 + 2)) ++ ((([0, 1, 0, 0, 0, 1] : List (Fin 2)) ^ b) ++ [0, 1, 0, 0, 0]) := by
    rw [hsh]; simp [list_pow_succ_left, list_pow_zero_eq]
  rw [heq]
  set rest := (([0, 1, 0, 0, 0, 1] : List (Fin 2)) ^ b) ++ ([0, 1, 0, 0, 0] : List (Fin 2))
  have hp6 : (([0, 1, 0, 0, 0, 1] : List (Fin 2)) ^ b).length = 6 * b := by
    rw [list_pow_length]; change b * 6 = 6 * b; omega
  have hrlen : rest.length = 6 * b + 5 := by simp [rest, hp6]
  refine not_pp_unique_one_run 0 2 (by decide) rest (by omega) ?_ ?_ ?_
  · cases b with
    | zero => rfl
    | succ b' =>
        rw [List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl (b' + 1) 0 (by omega)]; rfl
  · rw [hrlen, List.getElem?_append_right (by omega), hp6, show 6 * b + 5 - 1 - 6 * b = 4 by omega]; rfl
  · intro j hj
    by_cases hlt : j < 6 * b
    · have hlt6 : j % 6 < 6 := Nat.mod_lt j (by decide)
      match hm : j % 6 with
      | 0 =>
          refine ⟨0, by decide, fun _ => ?_⟩
          rw [Nat.add_zero, List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl b j hlt, hm]; rfl
      | 1 =>
          refine ⟨1, by decide, fun _ => ?_⟩
          rw [List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl b (j + 1) (by omega),
            show (j + 1) % 6 = 2 by omega]; rfl
      | 2 =>
          refine ⟨0, by decide, fun _ => ?_⟩
          rw [Nat.add_zero, List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl b j hlt, hm]; rfl
      | 3 =>
          refine ⟨0, by decide, fun _ => ?_⟩
          rw [Nat.add_zero, List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl b j hlt, hm]; rfl
      | 4 =>
          refine ⟨0, by decide, fun _ => ?_⟩
          rw [Nat.add_zero, List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl b j hlt, hm]; rfl
      | 5 =>
          refine ⟨1, by decide, fun _ => ?_⟩
          by_cases hlt1 : j + 1 < 6 * b
          · rw [List.getElem?_append_left (by omega), getElem_pow_word6 _ rfl b (j + 1) hlt1,
              show (j + 1) % 6 = 0 by omega]; rfl
          · rw [List.getElem?_append_right (by omega), hp6, show j + 1 - 6 * b = 0 by omega]; rfl
      | _ + 6 => omega
    · have hd : j - 6 * b < 5 := by omega
      match hm : j - 6 * b with
      | 0 =>
          refine ⟨0, by decide, fun _ => ?_⟩
          rw [Nat.add_zero, List.getElem?_append_right (by omega), hp6, hm]; rfl
      | 1 =>
          refine ⟨1, by decide, fun _ => ?_⟩
          rw [List.getElem?_append_right (by omega), hp6, show j + 1 - 6 * b = 2 by omega]; rfl
      | 2 =>
          refine ⟨0, by decide, fun _ => ?_⟩
          rw [Nat.add_zero, List.getElem?_append_right (by omega), hp6, hm]; rfl
      | 3 =>
          refine ⟨0, by decide, fun _ => ?_⟩
          rw [Nat.add_zero, List.getElem?_append_right (by omega), hp6, hm]; rfl
      | 4 =>
          refine ⟨0, by decide, fun _ => ?_⟩
          rw [Nat.add_zero, List.getElem?_append_right (by omega), hp6, hm]; rfl
      | _ + 5 => omega

private lemma noAdjNonPrim_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.R0, _) :: (.R0, _) :: _, hv => by nomatch hv
  | (.R1, _) :: (.R1, _) :: _, hv => by nomatch hv
  | (.RW, _) :: (.RW, _) :: _, hv => by nomatch hv
  | (.R0, a) :: (.R1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail (f := (.R0, a)) hv)⟩
      have h1 : specR.word .R0 ^ (specR.stride .R0 * a + specR.offset .R0) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_1 a b hp
  | (.R0, a) :: (.RW, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .R0 ^ (specR.stride .R0 * a + specR.offset .R0) ++
          specR.word .RW ^ (specR.stride .RW * b + specR.offset .RW) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_RW a b hp
  | (.R1, a) :: (.R0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .R0 ^ (specR.stride .R0 * b + specR.offset .R0) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_0 a b hp
  | (.R1, a) :: (.RW, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .RW ^ (specR.stride .RW * b + specR.offset .RW) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_RW a b hp
  | (.RW, a) :: (.R0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .RW ^ (specR.stride .RW * a + specR.offset .RW) ++
          specR.word .R0 ^ (specR.stride .R0 * b + specR.offset .R0) =
          ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_RW_0 a b hp
  | (.RW, a) :: (.R1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .RW ^ (specR.stride .RW * a + specR.offset .RW) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_RW_1 a b hp

private lemma noAdjNonPrim_L : ∀ {xs : List (TokL × ℕ)}, validLWT xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | (t₁, a) :: (t₂, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validLWT_tail hv)⟩
      cases t₁ with
      | L0 =>
          cases a with
          | succ _ => cases t₂ <;> nomatch hv
          | zero =>
              cases t₂ with
              | L0 => nomatch hv
              | LW => nomatch hv
              | L1 =>
                  have h1 : specL.word .L0 ^ (specL.stride .L0 * 0 + specL.offset .L0) ++
                      specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
                      ([0] : List (Fin 2)) ^ (0 + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
                    change ([0] : List (Fin 2)) ^ (1 * 0 + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
                    rw [Nat.one_mul, Nat.one_mul]
                  rw [h1] at hp; exact not_pp_0_1 0 b hp
      | L1 =>
          cases t₂ with
          | L1 => nomatch hv
          | L0 =>
              cases b with
              | succ _ => nomatch hv
              | zero =>
                  have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
                      specL.word .L0 ^ (specL.stride .L0 * 0 + specL.offset .L0) =
                      ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (0 + 1) := by
                    change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * 0 + 1) = _
                    rw [Nat.one_mul, Nat.one_mul]
                  rw [h1] at hp; exact not_pp_1_0 a 0 hp
          | LW =>
              have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
                  specL.word .LW ^ (specL.stride .LW * b + specL.offset .LW) =
                  ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (b + 1) := by
                change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * b + 1) = _
                rw [Nat.one_mul, Nat.one_mul]
              rw [h1] at hp; exact not_pp_1_LW a b hp
      | LW =>
          cases t₂ with
          | LW => nomatch hv
          | L0 =>
              cases b with
              | succ _ => nomatch hv
              | zero =>
                  have h1 : specL.word .LW ^ (specL.stride .LW * a + specL.offset .LW) ++
                      specL.word .L0 ^ (specL.stride .L0 * 0 + specL.offset .L0) =
                      ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) := by
                    change ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * 0 + 1) = _
                    rw [Nat.one_mul]; rfl
                  rw [h1] at hp; exact not_pp_LW_00 a hp
          | L1 =>
              have h1 : specL.word .LW ^ (specL.stride .LW * a + specL.offset .LW) ++
                  specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
                  ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
                change ([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
                rw [Nat.one_mul, Nat.one_mul]
              rw [h1] at hp; exact not_pp_LW_1 a b hp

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
  have hvLWT : validLWT s.L = true := (Bool.and_eq_true _ _ |>.mp hvL).1
  exact ⟨merged_L hvLWT, merged_R hvR, noAdjStride0_L s.L, noAdjStride0_R s.R,
    noTripleCommute_L hvLWT, noTripleCommute_R hvR,
    noAdjNonPrim_L hvLWT, noAdjNonPrim_R hvR,
    no3Distinct_L s.L, no3Distinct_R s.R,
    anchored_L hvLWT, anchored_R hvR⟩


-- ============================================================================
-- Section 4b: `GuardedCoalescedWord` (`coalesced_R` & `coalesced_L`)
-- ============================================================================

private def flatNonTw {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) : List (Tok × ℕ) → List Γ
  | [] => []
  | (t, d) :: rest =>
      if spec.word t ≠ spec.word t_w then
        ((spec.word t) ^ (spec.stride t * d + spec.offset t)) ++ flatNonTw spec t_w rest
      else []

private lemma my_take_append {α : Type*} : ∀ (a b : List α) (n : ℕ),
    (a ++ b).take n = a.take n ++ b.take (n - a.length)
  | [], b, n => by simp
  | _ :: _, _, 0 => by simp
  | x :: xs, b, k + 1 => by
      simp only [List.cons_append, List.take_succ_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub, my_take_append xs b k]

private lemma takeNonTwPrefix_eq_take {Γ Tok : Type*} [DecidableEq Γ]
    (spec : GuardedStackSpec Γ Tok) (t_w : Tok) :
    ∀ (xs : List (Tok × ℕ)) (fuel : ℕ),
      takeNonTwPrefix spec t_w xs fuel = (flatNonTw spec t_w xs).take fuel
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | (_, _) :: _, 0 => by simp [takeNonTwPrefix]
  | (t, d) :: rest, fuel + 1 => by
      change (if spec.word t ≠ spec.word t_w then
          let chunk := (spec.word t ^ (spec.stride t * d + spec.offset t)).take (fuel + 1)
          chunk ++ takeNonTwPrefix spec t_w rest (fuel + 1 - chunk.length)
        else []) =
        (if spec.word t ≠ spec.word t_w then
          spec.word t ^ (spec.stride t * d + spec.offset t) ++ flatNonTw spec t_w rest
        else []).take (fuel + 1)
      by_cases h : spec.word t ≠ spec.word t_w
      · rw [if_pos h, if_pos h]
        dsimp only
        rw [my_take_append, takeNonTwPrefix_eq_take spec t_w rest]
        congr 2
        rw [List.length_take]
        omega
      · rw [if_neg h, if_neg h, List.take_nil]

private lemma infix_of_infix_take {pat u : List (Fin 2)} {fuel : ℕ}
    (h : pat <:+: u.take fuel) : pat <:+: u := by
  rcases h with ⟨p, s, hps⟩
  refine ⟨p, s ++ u.drop fuel, ?_⟩
  rw [← List.append_assoc, hps, List.take_append_drop]

private lemma infix_of_pow2_infix {w u : List (Fin 2)} (h : (w ^ 2) <:+: u) : w <:+: u := by
  rcases h with ⟨p, s, hps⟩
  refine ⟨p, w ++ s, ?_⟩
  have hw2 : (w ^ 2 : List (Fin 2)) = w ++ w := by
    change w ++ (w ++ []) = w ++ w; simp
  rw [hw2] at hps
  simpa [List.append_assoc] using hps

-- Right coalescing (`specR`, `.RW = [0, 1, 1, 1, 1, 1]`)

private def stepScanR (q : Fin 6) (b : Fin 2) : Option (Fin 6) :=
  if b == 0 then some 1
  else
    if q.val == 0 then some 0
    else if q.val == 1 then some 2
    else if q.val == 2 then some 3
    else if q.val == 3 then some 4
    else if q.val == 4 then some 5
    else none

private def scanR : Fin 6 → List (Fin 2) → Option (Fin 6)
  | q, [] => some q
  | q, b :: bs =>
      match stepScanR q b with
      | none => none
      | some q' => scanR q' bs

private lemma scanR_append : ∀ (q : Fin 6) (a b : List (Fin 2)),
    scanR q (a ++ b) = match scanR q a with | none => none | some q' => scanR q' b
  | _, [], _ => rfl
  | q, x :: xs, b => by
      dsimp only [List.cons_append, scanR]
      cases stepScanR q x with
      | none => rfl
      | some q' => exact scanR_append q' xs b

private lemma scanR_RW : ∀ q : Fin 6, scanR q [0, 1, 1, 1, 1, 1] = none
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  | ⟨_ + 6, hq⟩ => by omega

private lemma scanR_none_of_infix {u : List (Fin 2)} (h : ([0, 1, 1, 1, 1, 1] : List (Fin 2)) <:+: u) :
    scanR 0 u = none := by
  rcases h with ⟨p, s, rfl⟩
  rw [List.append_assoc, scanR_append]
  cases scanR 0 p with
  | none => rfl
  | some q =>
      dsimp only
      rw [scanR_append, scanR_RW q]

private lemma scanR_pow0 : ∀ (z : ℕ) (q : Fin 6),
    scanR q (([0] : List (Fin 2)) ^ (z + 1)) = some 1
  | 0, ⟨0, _⟩ | 0, ⟨1, _⟩ | 0, ⟨2, _⟩ | 0, ⟨3, _⟩ | 0, ⟨4, _⟩ | 0, ⟨5, _⟩ => rfl
  | 0, ⟨_ + 6, hq⟩ => by omega
  | z + 1, q => by
      change (match stepScanR q 0 with | none => none | some q' => scanR q' (([0] : List (Fin 2)) ^ (z + 1))) = some 1
      have hs : stepScanR q 0 = some 1 := rfl
      rw [hs]
      exact scanR_pow0 z 1

private lemma scanR_pow1_zero : ∀ c : ℕ, scanR 0 (([1] : List (Fin 2)) ^ c) = some 0
  | 0 => rfl
  | c + 1 => scanR_pow1_zero c

private lemma scanR_pow1_lt4 {c : ℕ} (hc : c < 4) :
    ∃ q' : Fin 6, scanR 1 (([1] : List (Fin 2)) ^ (c + 1)) = some q' := by
  rcases c with _ | _ | _ | _ | c
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · omega

private lemma flatNonTw_R_R0 (z : ℕ) (r : List (TokR × ℕ)) :
    flatNonTw specR .RW ((.R0, z) :: r) = (([0] : List (Fin 2)) ^ (z + 1)) ++ flatNonTw specR .RW r := by
  change (if specR.word .R0 ≠ specR.word .RW then
      specR.word .R0 ^ (specR.stride .R0 * z + specR.offset .R0) ++ flatNonTw specR .RW r
    else []) = _
  rw [if_pos (by decide)]
  change (([0] : List (Fin 2)) ^ (1 * z + 1)) ++ _ = _
  rw [Nat.one_mul]

private lemma flatNonTw_R_R1 (c : ℕ) (r : List (TokR × ℕ)) :
    flatNonTw specR .RW ((.R1, c) :: r) = (([1] : List (Fin 2)) ^ (c + 1)) ++ flatNonTw specR .RW r := by
  change (if specR.word .R1 ≠ specR.word .RW then
      specR.word .R1 ^ (specR.stride .R1 * c + specR.offset .R1) ++ flatNonTw specR .RW r
    else []) = _
  rw [if_pos (by decide)]
  change (([1] : List (Fin 2)) ^ (1 * c + 1)) ++ _ = _
  rw [Nat.one_mul]

private lemma flatNonTw_R_RW (w : ℕ) (r : List (TokR × ℕ)) :
    flatNonTw specR .RW ((.RW, w) :: r) = [] := by
  change (if specR.word .RW ≠ specR.word .RW then
      specR.word .RW ^ (specR.stride .RW * w + specR.offset .RW) ++ flatNonTw specR .RW r
    else []) = []
  rw [if_neg (by decide)]

private lemma scanR_flat_nonR1 : ∀ (n : ℕ) (xs : List (TokR × ℕ)) (q : Fin 6),
    xs.length ≤ n → validR xs = true → (∀ c r, xs ≠ (.R1, c) :: r) →
    (scanR q (flatNonTw specR .RW xs)).isSome = true
  | 0, xs, _, hlen, _, _ => by
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | n + 1, [], _, _, _, _ => rfl
  | n + 1, (.RW, w) :: r, _, _, _, _ => by rw [flatNonTw_R_RW]; rfl
  | n + 1, (.R1, c) :: r, _, _, _, hno => absurd rfl (hno c r)
  | n + 1, (.R0, z) :: r, q, hlen, hv, _ => by
      cases r with
      | nil => nomatch hv
      | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | R0 => nomatch hv
          | RW =>
              rw [flatNonTw_R_R0, flatNonTw_R_RW, List.append_nil, scanR_pow0]
              rfl
          | R1 =>
              have hc : d2 < 4 := validR_R0_R1_lt4 hv
              have hvr1 : validR ((.R1, d2) :: r2) = true := validR_tail hv
              have hvr2 : validR r2 = true := validR_tail hvr1
              have hnor2 : ∀ c' r', r2 ≠ (.R1, c') :: r' := by
                intro c' r' heq; rw [heq] at hvr1; nomatch hvr1
              rw [flatNonTw_R_R0, flatNonTw_R_R1, scanR_append, scanR_pow0]
              dsimp only
              rw [scanR_append]
              rcases scanR_pow1_lt4 hc with ⟨q', hq'⟩
              rw [hq']
              dsimp only
              exact scanR_flat_nonR1 n r2 q' (by simp at hlen; omega) hvr2 hnor2

private lemma scanR_flat_ok {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    (scanR 0 (flatNonTw specR .RW xs)).isSome = true := by
  cases xs with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          exact scanR_flat_nonR1 ((.R0, d) :: r).length ((.R0, d) :: r) 0 (Nat.le_refl _) hv
            (fun _ _ h => nomatch h)
      | RW =>
          exact scanR_flat_nonR1 ((.RW, d) :: r).length ((.RW, d) :: r) 0 (Nat.le_refl _) hv
            (fun _ _ h => nomatch h)
      | R1 =>
          rw [flatNonTw_R_R1, scanR_append, scanR_pow1_zero]
          exact scanR_flat_nonR1 r.length r 0 (Nat.le_refl _) (validR_tail hv)
            (fun c' r' heq => by rw [heq] at hv; nomatch hv)

private lemma coalesced_R : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → GuardedCoalescedWord specR .RW xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨fun hinf => ?_, coalesced_R (validR_tail hv)⟩
      rw [takeNonTwPrefix_eq_take] at hinf
      have h1 : ([0, 1, 1, 1, 1, 1] : List (Fin 2)) <:+: flatNonTw specR .RW (f :: rest) :=
        infix_of_pow2_infix (infix_of_infix_take hinf)
      have hnone := scanR_none_of_infix h1
      have hsome := scanR_flat_ok hv
      rw [hnone] at hsome
      nomatch hsome

-- Left coalescing (`specL`, `.LW = [0, 1, 0, 1, 1, 1]`)

private def stepScanL (q : Fin 6) (b : Fin 2) : Option (Fin 6) :=
  if b == 0 then
    if q.val == 2 || q.val == 4 then some 3
    else some 1
  else
    if q.val == 0 || q.val == 2 then some 0
    else if q.val == 1 then some 2
    else if q.val == 3 then some 4
    else if q.val == 4 then some 5
    else none

private def scanL : Fin 6 → List (Fin 2) → Option (Fin 6)
  | q, [] => some q
  | q, b :: bs =>
      match stepScanL q b with
      | none => none
      | some q' => scanL q' bs

private lemma scanL_append : ∀ (q : Fin 6) (a b : List (Fin 2)),
    scanL q (a ++ b) = match scanL q a with | none => none | some q' => scanL q' b
  | _, [], _ => rfl
  | q, x :: xs, b => by
      dsimp only [List.cons_append, scanL]
      cases stepScanL q x with
      | none => rfl
      | some q' => exact scanL_append q' xs b

private lemma scanL_LW : ∀ q : Fin 6, scanL q [0, 1, 0, 1, 1, 1] = none
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rfl
  | ⟨_ + 6, hq⟩ => by omega

private lemma scanL_none_of_infix {u : List (Fin 2)} (h : ([0, 1, 0, 1, 1, 1] : List (Fin 2)) <:+: u) :
    scanL 0 u = none := by
  rcases h with ⟨p, s, rfl⟩
  rw [List.append_assoc, scanL_append]
  cases scanL 0 p with
  | none => rfl
  | some q =>
      dsimp only
      rw [scanL_append, scanL_LW q]

private lemma scanL_pow1_zero : ∀ c : ℕ, scanL 0 (([1] : List (Fin 2)) ^ c) = some 0
  | 0 => rfl
  | c + 1 => scanL_pow1_zero c

private lemma scanL_pow1_from1_ge2 (c : ℕ) :
    scanL 1 (([1] : List (Fin 2)) ^ (c + 2)) = some 0 := by
  change scanL 0 (([1] : List (Fin 2)) ^ c) = some 0
  exact scanL_pow1_zero c

private lemma flatNonTw_L_L0_0 (r : List (TokL × ℕ)) :
    flatNonTw specL .LW ((.L0, 0) :: r) = ([0] : List (Fin 2)) ++ flatNonTw specL .LW r := by
  change (if specL.word .L0 ≠ specL.word .LW then
      specL.word .L0 ^ (specL.stride .L0 * 0 + specL.offset .L0) ++ flatNonTw specL .LW r
    else []) = _
  rw [if_pos (by decide)]
  rfl

private lemma flatNonTw_L_L1 (c : ℕ) (r : List (TokL × ℕ)) :
    flatNonTw specL .LW ((.L1, c) :: r) = (([1] : List (Fin 2)) ^ (c + 1)) ++ flatNonTw specL .LW r := by
  change (if specL.word .L1 ≠ specL.word .LW then
      specL.word .L1 ^ (specL.stride .L1 * c + specL.offset .L1) ++ flatNonTw specL .LW r
    else []) = _
  rw [if_pos (by decide)]
  change (([1] : List (Fin 2)) ^ (1 * c + 1)) ++ _ = _
  rw [Nat.one_mul]

private lemma flatNonTw_L_LW (w : ℕ) (r : List (TokL × ℕ)) :
    flatNonTw specL .LW ((.LW, w) :: r) = [] := by
  change (if specL.word .LW ≠ specL.word .LW then
      specL.word .LW ^ (specL.stride .LW * w + specL.offset .LW) ++ flatNonTw specL .LW r
    else []) = []
  rw [if_neg (by decide)]

private lemma validL_L0_shape {d : ℕ} {r : List (TokL × ℕ)} (hv : validL ((.L0, d) :: r) = true) :
    d = 0 ∧ ∃ c r2, r = (.L1, c) :: r2 := by
  have hvwt : validLWT ((.L0, d) :: r) = true := (Bool.and_eq_true _ _ |>.mp hv).1
  cases r with
  | nil => nomatch hvwt
  | cons f2 r2 =>
      rcases f2 with ⟨t2, c⟩
      cases d with
      | succ _ => cases t2 <;> nomatch hvwt
      | zero =>
          cases t2 with
          | L0 => nomatch hvwt
          | LW => nomatch hvwt
          | L1 => exact ⟨rfl, c, r2, rfl⟩

private lemma scanL_flat_mut : ∀ (n : ℕ),
    (∀ (xs : List (TokL × ℕ)) (q : Fin 6),
      xs.length ≤ n → validL xs = true → (∀ c r, xs ≠ (.L1, c) :: r) → (q = 0 ∨ q = 5) →
      (scanL q (flatNonTw specL .LW xs)).isSome = true) ∧
    (∀ (xs : List (TokL × ℕ)) (q : Fin 6),
      xs.length ≤ n → validL ((.L0, 0) :: (.L1, 0) :: xs) = true → (q = 2 ∨ q = 4) →
      (scanL q (flatNonTw specL .LW xs)).isSome = true)
  | 0 =>
      ⟨fun xs _ hlen _ _ _ => by cases xs with | nil => rfl | cons _ _ => simp at hlen,
       fun xs _ hlen _ _ => by cases xs with | nil => rfl | cons _ _ => simp at hlen⟩
  | n + 1 => by
      rcases scanL_flat_mut n with ⟨ih1, ih2⟩
      refine ⟨?_, ?_⟩
      · intro xs q hlen hv hno hq
        cases xs with
        | nil => rfl
        | cons f r =>
            rcases f with ⟨t, d⟩
            cases t with
            | LW => rw [flatNonTw_L_LW]; rfl
            | L1 => exact absurd rfl (hno d r)
            | L0 =>
                rcases validL_L0_shape hv with ⟨rfl, c, r2, rfl⟩
                have hs0 : scanL q [0] = some 1 := by rcases hq with rfl | rfl <;> rfl
                rw [flatNonTw_L_L0_0, flatNonTw_L_L1, scanL_append, hs0]
                dsimp only
                rw [scanL_append]
                cases c with
                | zero =>
                    have hs1 : scanL 1 (([1] : List (Fin 2)) ^ 1) = some 2 := rfl
                    rw [hs1]
                    dsimp only
                    exact ih2 r2 2 (by simp at hlen; omega) hv (Or.inl rfl)
                | succ c' =>
                    rw [scanL_pow1_from1_ge2 c']
                    dsimp only
                    have hvr1 : validL ((.L1, c' + 1) :: r2) = true := validL_tail hv
                    have hvr2 : validL r2 = true := validL_tail hvr1
                    have hnor2 : ∀ c'' r'', r2 ≠ (.L1, c'') :: r'' := by
                      intro c'' r'' heq
                      have hwt := (Bool.and_eq_true _ _ |>.mp hvr1).1
                      rw [heq] at hwt; nomatch hwt
                    exact ih1 r2 0 (by simp at hlen; omega) hvr2 hnor2 (Or.inl rfl)
      · intro xs q hlen hv hq
        cases xs with
        | nil => rfl
        | cons f r =>
            rcases f with ⟨t, d⟩
            cases t with
            | LW => rw [flatNonTw_L_LW]; rfl
            | L1 =>
                have hwt := (Bool.and_eq_true _ _ |>.mp (validL_tail hv)).1
                nomatch hwt
            | L0 =>
                have hv_xs : validL ((.L0, d) :: r) = true := validL_tail (validL_tail hv)
                rcases validL_L0_shape hv_xs with ⟨rfl, c, r2, rfl⟩
                have hc : c < 2 := validL_ban_010_ge2 hv
                have hs0 : scanL q [0] = some 3 := by rcases hq with rfl | rfl <;> rfl
                rw [flatNonTw_L_L0_0, flatNonTw_L_L1, scanL_append, hs0]
                dsimp only
                rw [scanL_append]
                rcases c with _ | _ | c
                · have hs1 : scanL 3 (([1] : List (Fin 2)) ^ 1) = some 4 := rfl
                  rw [hs1]
                  dsimp only
                  exact ih2 r2 4 (by simp at hlen; omega) (validL_tail (validL_tail hv)) (Or.inr rfl)
                · have hs11 : scanL 3 (([1] : List (Fin 2)) ^ 2) = some 5 := rfl
                  rw [hs11]
                  dsimp only
                  have hvr1 : validL ((.L1, 1) :: r2) = true := validL_tail hv_xs
                  have hvr2 : validL r2 = true := validL_tail hvr1
                  have hnor2 : ∀ c'' r'', r2 ≠ (.L1, c'') :: r'' := by
                    intro c'' r'' heq
                    have hwt := (Bool.and_eq_true _ _ |>.mp hvr1).1
                    rw [heq] at hwt; nomatch hwt
                  exact ih1 r2 5 (by simp at hlen; omega) hvr2 hnor2 (Or.inr rfl)
                · omega

private lemma scanL_flat_ok {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    (scanL 0 (flatNonTw specL .LW xs)).isSome = true := by
  cases xs with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          exact (scanL_flat_mut ((.L0, d) :: r).length).1 ((.L0, d) :: r) 0 (Nat.le_refl _) hv
            (fun _ _ h => nomatch h) (Or.inl rfl)
      | LW =>
          exact (scanL_flat_mut ((.LW, d) :: r).length).1 ((.LW, d) :: r) 0 (Nat.le_refl _) hv
            (fun _ _ h => nomatch h) (Or.inl rfl)
      | L1 =>
          rw [flatNonTw_L_L1, scanL_append, scanL_pow1_zero]
          have hnor : ∀ c' r', r ≠ (.L1, c') :: r' := by
            intro c' r' heq
            have hwt := (Bool.and_eq_true _ _ |>.mp hv).1
            rw [heq] at hwt; nomatch hwt
          exact (scanL_flat_mut r.length).1 r 0 (Nat.le_refl _) (validL_tail hv) hnor (Or.inl rfl)

private lemma coalesced_L : ∀ {xs : List (TokL × ℕ)},
    validL xs = true → GuardedCoalescedWord specL .LW xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨fun hinf => ?_, coalesced_L (validL_tail hv)⟩
      rw [takeNonTwPrefix_eq_take] at hinf
      have h1 : ([0, 1, 0, 1, 1, 1] : List (Fin 2)) <:+: flatNonTw specL .LW (f :: rest) :=
        infix_of_pow2_infix (infix_of_infix_take hinf)
      have hnone := scanL_none_of_infix h1
      have hsome := scanL_flat_ok hv
      rw [hnone] at hsome
      nomatch hsome

-- ============================================================================
-- Section 5: Nowhere-Density (`nd_truly_nowhere_dense`), Injectivity, & Entry
-- ============================================================================

private def No001LB (t : ListBlank (Fin 2)) : Prop :=
  ∀ pos : ℕ, ¬ (t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)

private lemma lb_nth_zero (a : Fin 2) (t : ListBlank (Fin 2)) :
    (a >> t).nth 0 = a := by
  rw [ListBlank.nth_zero, ListBlank.head_cons]

private lemma lb_nth_succ (a : Fin 2) (t : ListBlank (Fin 2)) (n : ℕ) :
    (a >> t).nth (n + 1) = t.nth n := by
  rw [ListBlank.nth_succ, ListBlank.tail_cons]

private lemma no001_default : No001LB default := by
  intro pos ⟨_, _, h2⟩
  rw [default_nth] at h2
  nomatch h2

private lemma no001_cons1 {t : ListBlank (Fin 2)} (ht : No001LB t) :
    No001LB ((1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  cases pos with
  | zero => rw [lb_nth_zero] at h0; nomatch h0
  | succ p =>
      rw [lb_nth_succ] at h0
      rw [show p + 1 + 1 = (p + 1) + 1 from rfl, lb_nth_succ] at h1
      rw [show p + 1 + 2 = (p + 2) + 1 from rfl, lb_nth_succ] at h2
      exact ht p ⟨h0, h1, h2⟩

private lemma no001_cons01 {t : ListBlank (Fin 2)} (ht : No001LB t) :
    No001LB ((0 : Fin 2) >> (1 : Fin 2) >> t) := by
  intro pos ⟨h0, h1, h2⟩
  match pos with
  | 0 => rw [lb_nth_succ, lb_nth_zero] at h1; nomatch h1
  | 1 => rw [lb_nth_succ, lb_nth_zero] at h0; nomatch h0
  | p + 2 =>
      rw [show p + 2 = (p + 1) + 1 from rfl, lb_nth_succ, lb_nth_succ] at h0
      rw [show p + 2 + 1 = (p + 2) + 1 from rfl, lb_nth_succ,
        show p + 2 = (p + 1) + 1 from rfl, lb_nth_succ] at h1
      rw [show p + 2 + 2 = (p + 3) + 1 from rfl, lb_nth_succ,
        show p + 3 = (p + 2) + 1 from rfl, lb_nth_succ] at h2
      exact ht p ⟨h0, h1, h2⟩

private lemma no001_pow1 : ∀ (k : ℕ) {t : ListBlank (Fin 2)},
    No001LB t → No001LB ((([1] : List (Fin 2)) ^ k) +> t)
  | 0, _, ht => ht
  | k + 1, _, ht => no001_cons1 (no001_pow1 k ht)

private lemma no001_powLW : ∀ (k : ℕ) {t : ListBlank (Fin 2)},
    No001LB t → No001LB ((([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> t)
  | 0, _, ht => ht
  | k + 1, _, ht => by
      rw [lb_pow_LW_succ]
      exact no001_cons01 (no001_cons01 (no001_cons1 (no001_cons1 (no001_powLW k ht))))

private lemma no001_encL : ∀ (n : ℕ) (xs : List (TokL × ℕ)),
    xs.length ≤ n → validL xs = true → No001LB (encGuardedHalf specL xs)
  | 0, xs, hlen, _ => by
      cases xs with
      | nil => exact no001_default
      | cons _ _ => simp at hlen
  | n + 1, [], _, _ => no001_default
  | n + 1, (t, d) :: r, hlen, hv => by
      cases t with
      | L1 =>
          rw [encL_cons_L1]
          exact no001_pow1 (d + 1) (no001_encL n r (by simp at hlen; omega) (validL_tail hv))
      | LW =>
          rw [encL_cons_LW]
          exact no001_powLW (d + 1) (no001_encL n r (by simp at hlen; omega) (validL_tail hv))
      | L0 =>
          rcases validL_L0_shape hv with ⟨rfl, c, r2, rfl⟩
          rw [encL_cons_L0, encL_cons_L1, lb_pow_0_succ, list_pow_zero_eq, ListBlank.append,
            lb_pow_1_succ]
          exact no001_cons01 (no001_pow1 c
            (no001_encL n r2 (by simp at hlen; omega) (validL_tail (validL_tail hv))))

private theorem nd_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specL s.L) := by
  refine isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s hv pos hmatch
  have hvL : validL s.L = true := ((evalValid_iff s).mp hv).2.1
  have hno := no001_encL s.L.length s.L (Nat.le_refl _) hvL pos
  have h0 := hmatch 0 (by decide)
  have h1 := hmatch 1 (by decide)
  have h2 := hmatch 2 (by decide)
  rw [Nat.add_zero] at h0
  exact hno ⟨h0, h1, h2⟩

-- Global `evalStackCfg_inj` (`encL_inj` & `encR_inj`)

private lemma pow0_append_eq_default : ∀ (k : ℕ) {t : ListBlank (Fin 2)},
    ((([0] : List (Fin 2)) ^ k) +> t) = default → t = default
  | 0, _, h => h
  | k + 1, _, h => by
      rw [lb_pow_0_succ] at h
      have ht := congrArg ListBlank.tail h
      rw [ListBlank.tail_cons, tail_default] at ht
      exact pow0_append_eq_default k ht

private lemma encL_eq_default {xs : List (TokL × ℕ)} (hv : validL xs = true)
    (heq : encGuardedHalf specL xs = default) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 =>
          rw [encL_cons_L1, lb_pow_1_succ] at heq
          have hh := congrArg ListBlank.head heq
          rw [ListBlank.head_cons, head_default] at hh
          nomatch hh
      | LW =>
          rw [encL_cons_LW, lb_pow_LW_succ] at heq
          have hh := congrArg (fun x => x.tail.head) heq
          rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at hh
          nomatch hh
      | L0 =>
          rcases validL_L0_shape hv with ⟨rfl, c, r2, rfl⟩
          rw [encL_cons_L0, encL_cons_L1, lb_pow_0_succ, list_pow_zero_eq, ListBlank.append,
            lb_pow_1_succ] at heq
          have hh := congrArg (fun x => x.tail.head) heq
          rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at hh
          nomatch hh

private lemma encR_eq_default : ∀ {xs : List (TokR × ℕ)},
    validR xs = true → encGuardedHalf specR xs = default → xs = []
  | [], _, _ => rfl
  | (.R1, d) :: r, _, heq => by
      rw [encR_cons_R1, lb_pow_1_succ] at heq
      have hh := congrArg ListBlank.head heq
      rw [ListBlank.head_cons, head_default] at hh
      nomatch hh
  | (.RW, d) :: r, _, heq => by
      rw [encR_cons_RW, lb_pow_RW_succ] at heq
      have hh := congrArg (fun x => x.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at hh
      nomatch hh
  | (.R0, d) :: r, hv, heq => by
      rw [encR_cons_R0] at heq
      have hrdef := pow0_append_eq_default (d + 1) heq
      have hnil := encR_eq_default (validR_tail hv) hrdef
      rw [hnil] at hv
      nomatch hv

private lemma ones_append_inj : ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    t₁.head = 0 → t₂.head = 0 →
    (([1] : List (Fin 2)) ^ a) +> t₁ = (([1] : List (Fin 2)) ^ b) +> t₂ →
    a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, b + 1, _, _, h1, _, h => by
      rw [list_pow_zero_eq, ListBlank.append, lb_pow_1_succ] at h
      have hh := congrArg ListBlank.head h
      rw [ListBlank.head_cons, h1] at hh
      nomatch hh
  | a + 1, 0, _, _, _, h2, h => by
      rw [lb_pow_1_succ, list_pow_zero_eq, ListBlank.append] at h
      have hh := congrArg ListBlank.head h
      rw [ListBlank.head_cons, h2] at hh
      nomatch hh
  | a + 1, b + 1, _, _, h1, h2, h => by
      rw [lb_pow_1_succ, lb_pow_1_succ] at h
      rcases lb_cons_inj h with ⟨_, ht⟩
      rcases ones_append_inj a b h1 h2 ht with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma encL_head_zero_of_nonL1 {xs : List (TokL × ℕ)}
    (hno : ∀ c r, xs ≠ (.L1, c) :: r) : (encGuardedHalf specL xs).head = 0 := by
  cases xs with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact absurd rfl (hno d r)
      | L0 => rw [encL_cons_L0, lb_pow_0_succ, ListBlank.head_cons]
      | LW => rw [encL_cons_LW, lb_pow_LW_succ, ListBlank.head_cons]

private lemma encR_head_zero_of_nonR1 {xs : List (TokR × ℕ)}
    (hno : ∀ c r, xs ≠ (.R1, c) :: r) : (encGuardedHalf specR xs).head = 0 := by
  cases xs with
  | nil => rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (hno d r)
      | R0 => rw [encR_cons_R0, lb_pow_0_succ, ListBlank.head_cons]
      | RW => rw [encR_cons_RW, lb_pow_RW_succ, ListBlank.head_cons]

private lemma not_LW_prefix_of_L0_L1 {c : ℕ} {r : List (TokL × ℕ)} {s : ListBlank (Fin 2)}
    (hv : validL ((.L0, 0) :: (.L1, c) :: r) = true)
    (heq : (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s =
      encGuardedHalf specL ((.L0, 0) :: (.L1, c) :: r)) : False := by
  rw [encL_cons_L0, encL_cons_L1, lb_pow_0_succ, list_pow_zero_eq, ListBlank.append,
    lb_pow_1_succ] at heq
  rcases lb_cons_inj heq with ⟨_, h1⟩
  rcases lb_cons_inj h1 with ⟨_, h2⟩
  cases c with
  | succ c' =>
      rw [lb_pow_1_succ] at h2
      rcases lb_cons_inj h2 with ⟨h01, _⟩
      nomatch h01
  | zero =>
      rw [list_pow_zero_eq, ListBlank.append] at h2
      cases r with
      | nil =>
          rw [encL_nil] at h2
          have hh := congrArg (fun x => x.tail.head) h2
          rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at hh
          nomatch hh
      | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | L1 =>
              have hwt := (Bool.and_eq_true _ _ |>.mp (validL_tail hv)).1
              nomatch hwt
          | LW =>
              rw [encL_cons_LW, lb_pow_LW_succ] at h2
              rcases lb_cons_inj h2 with ⟨_, h3⟩
              rcases lb_cons_inj h3 with ⟨_, h4⟩
              rcases lb_cons_inj h4 with ⟨h10, _⟩
              nomatch h10
          | L0 =>
              have hv_r : validL ((.L0, d2) :: r2) = true := validL_tail (validL_tail hv)
              rcases validL_L0_shape hv_r with ⟨rfl, c2, r3, rfl⟩
              have hc2 : c2 < 2 := validL_ban_010_ge2 hv
              have hvr3_0 : (encGuardedHalf specL r3).head = 0 := by
                refine encL_head_zero_of_nonL1 fun c' r' heq' => ?_
                have hwt := (Bool.and_eq_true _ _ |>.mp (validL_tail hv_r)).1
                rw [heq'] at hwt; nomatch hwt
              rw [encL_cons_L0, encL_cons_L1, lb_pow_0_succ, list_pow_zero_eq, ListBlank.append,
                lb_pow_1_succ] at h2
              rcases lb_cons_inj h2 with ⟨_, h3⟩
              rcases lb_cons_inj h3 with ⟨_, h4⟩
              rcases c2 with _ | _ | c2
              · rw [list_pow_zero_eq, ListBlank.append] at h4
                have hh := congrArg ListBlank.head h4
                rw [ListBlank.head_cons, hvr3_0] at hh
                nomatch hh
              · rw [lb_pow_1_succ, list_pow_zero_eq, ListBlank.append] at h4
                rcases lb_cons_inj h4 with ⟨_, h5⟩
                have hh := congrArg ListBlank.head h5
                rw [ListBlank.head_cons, hvr3_0] at hh
                nomatch hh
              · omega

private lemma not_LW_prefix_of_nonLW {xs : List (TokL × ℕ)} {s : ListBlank (Fin 2)}
    (hv : validL xs = true) (hno : ∀ w r, xs ≠ (.LW, w) :: r)
    (heq : (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s =
      encGuardedHalf specL xs) : False := by
  cases xs with
  | nil =>
      rw [encL_nil] at heq
      have hh := congrArg (fun x => x.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at hh
      nomatch hh
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW => exact hno d r rfl
      | L1 =>
          rw [encL_cons_L1, lb_pow_1_succ] at heq
          rcases lb_cons_inj heq with ⟨h01, _⟩
          nomatch h01
      | L0 =>
          rcases validL_L0_shape hv with ⟨rfl, c, r2, rfl⟩
          exact not_LW_prefix_of_L0_L1 hv heq

private lemma lw_append_inj : ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    (∀ s, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s = t₁ → False) →
    (∀ s, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s = t₂ → False) →
    (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ a) +> t₁ =
      (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ b) +> t₂ →
    a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, b + 1, _, _, h1, _, h => by
      rw [lb_pow_LW_succ] at h
      exact absurd h.symm (h1 _)
  | a + 1, 0, _, _, _, h2, h => by
      rw [lb_pow_LW_succ] at h
      exact absurd h (h2 _)
  | a + 1, b + 1, _, _, h1, h2, h => by
      rw [lb_pow_LW_succ, lb_pow_LW_succ] at h
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lw_append_inj a b h1 h2 h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma encL_inj_aux : ∀ (n : ℕ) {xs ys : List (TokL × ℕ)},
    xs.length ≤ n → validL xs = true → validL ys = true →
    encGuardedHalf specL xs = encGuardedHalf specL ys → xs = ys
  | 0, xs, ys, hlen, _, hvy, heq => by
      cases xs with
      | nil => exact (encL_eq_default hvy heq.symm).symm
      | cons _ _ => simp at hlen
  | n + 1, [], ys, _, _, hvy, heq => (encL_eq_default hvy heq.symm).symm
  | n + 1, xs, [], _, hvx, _, heq => encL_eq_default hvx heq
  | n + 1, (tx, dx) :: rx, (ty, dy) :: ry, hlen, hvx, hvy, heq => by
      cases tx with
      | L1 =>
          cases ty with
          | L0 =>
              rw [encL_cons_L1, encL_cons_L0, lb_pow_1_succ, lb_pow_0_succ] at heq
              rcases lb_cons_inj heq with ⟨h10, _⟩; nomatch h10
          | LW =>
              rw [encL_cons_L1, encL_cons_LW, lb_pow_1_succ, lb_pow_LW_succ] at heq
              rcases lb_cons_inj heq with ⟨h10, _⟩; nomatch h10
          | L1 =>
              rw [encL_cons_L1, encL_cons_L1] at heq
              have hx0 : (encGuardedHalf specL rx).head = 0 := by
                refine encL_head_zero_of_nonL1 fun c r hr => ?_
                have hwt := (Bool.and_eq_true _ _ |>.mp hvx).1; rw [hr] at hwt; nomatch hwt
              have hy0 : (encGuardedHalf specL ry).head = 0 := by
                refine encL_head_zero_of_nonL1 fun c r hr => ?_
                have hwt := (Bool.and_eq_true _ _ |>.mp hvy).1; rw [hr] at hwt; nomatch hwt
              rcases ones_append_inj (dx + 1) (dy + 1) hx0 hy0 heq with ⟨hd, hr⟩
              have hd' : dx = dy := by omega
              rw [hd', encL_inj_aux n (by simp at hlen; omega) (validL_tail hvx) (validL_tail hvy) hr]
      | LW =>
          cases ty with
          | L1 =>
              rw [encL_cons_LW, encL_cons_L1, lb_pow_LW_succ, lb_pow_1_succ] at heq
              rcases lb_cons_inj heq with ⟨h01, _⟩; nomatch h01
          | L0 =>
              rcases validL_L0_shape hvy with ⟨rfl, cy, ry2, rfl⟩
              rw [encL_cons_LW, lb_pow_LW_succ] at heq
              exact absurd heq (not_LW_prefix_of_L0_L1 hvy)
          | LW =>
              rw [encL_cons_LW, encL_cons_LW] at heq
              have hx_no : ∀ s, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s = encGuardedHalf specL rx → False := by
                intro s hs
                refine not_LW_prefix_of_nonLW (validL_tail hvx) ?_ hs
                intro w r hr
                have hwt := (Bool.and_eq_true _ _ |>.mp hvx).1; rw [hr] at hwt; nomatch hwt
              have hy_no : ∀ s, (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s = encGuardedHalf specL ry → False := by
                intro s hs
                refine not_LW_prefix_of_nonLW (validL_tail hvy) ?_ hs
                intro w r hr
                have hwt := (Bool.and_eq_true _ _ |>.mp hvy).1; rw [hr] at hwt; nomatch hwt
              rcases lw_append_inj (dx + 1) (dy + 1) hx_no hy_no heq with ⟨hd, hr⟩
              have hd' : dx = dy := by omega
              rw [hd', encL_inj_aux n (by simp at hlen; omega) (validL_tail hvx) (validL_tail hvy) hr]
      | L0 =>
          rcases validL_L0_shape hvx with ⟨rfl, cx, rx2, rfl⟩
          cases ty with
          | L1 =>
              rw [encL_cons_L0, encL_cons_L1, lb_pow_0_succ, lb_pow_1_succ] at heq
              rcases lb_cons_inj heq with ⟨h01, _⟩; nomatch h01
          | LW =>
              rw [encL_cons_LW, lb_pow_LW_succ] at heq
              exact absurd heq.symm (not_LW_prefix_of_L0_L1 hvx)
          | L0 =>
              rcases validL_L0_shape hvy with ⟨rfl, cy, ry2, rfl⟩
              rw [encL_cons_L0, encL_cons_L0, lb_pow_0_succ, lb_pow_0_succ,
                list_pow_zero_eq, ListBlank.append] at heq
              rcases lb_cons_inj heq with ⟨_, hr⟩
              rw [encL_inj_aux n (by simp at hlen ⊢; omega) (validL_tail hvx) (validL_tail hvy) hr]

-- Right injectivity (`encR_inj_aux`)

private lemma not_RW_prefix_of_R0 {z : ℕ} {r : List (TokR × ℕ)} {s : ListBlank (Fin 2)}
    (hv : validR ((.R0, z) :: r) = true)
    (heq : (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s =
      encGuardedHalf specR ((.R0, z) :: r)) : False := by
  rw [encR_cons_R0, lb_pow_0_succ] at heq
  rcases lb_cons_inj heq with ⟨_, h1⟩
  cases z with
  | succ z' =>
      rw [lb_pow_0_succ] at h1
      rcases lb_cons_inj h1 with ⟨h10, _⟩; nomatch h10
  | zero =>
      rw [list_pow_zero_eq, ListBlank.append] at h1
      cases r with
      | nil => nomatch hv
      | cons f2 r2 =>
          rcases f2 with ⟨t2, c⟩
          cases t2 with
          | R0 => nomatch hv
          | RW =>
              rw [encR_cons_RW, lb_pow_RW_succ] at h1
              rcases lb_cons_inj h1 with ⟨h10, _⟩; nomatch h10
          | R1 =>
              have hc : c < 4 := validR_R0_R1_lt4 hv
              have hvr2_0 : (encGuardedHalf specR r2).head = 0 := by
                refine encR_head_zero_of_nonR1 fun c' r' hr => ?_
                have hv1 := validR_tail hv; rw [hr] at hv1; nomatch hv1
              rw [encR_cons_R1] at h1
              rcases c with _ | _ | _ | _ | c
              · rw [lb_pow_1_succ, list_pow_zero_eq, ListBlank.append] at h1
                rcases lb_cons_inj h1 with ⟨_, h2⟩
                have hh := congrArg ListBlank.head h2
                rw [ListBlank.head_cons, hvr2_0] at hh; nomatch hh
              · rw [lb_pow_1_succ, lb_pow_1_succ, list_pow_zero_eq, ListBlank.append] at h1
                rcases lb_cons_inj h1 with ⟨_, h2⟩
                rcases lb_cons_inj h2 with ⟨_, h3⟩
                have hh := congrArg ListBlank.head h3
                rw [ListBlank.head_cons, hvr2_0] at hh; nomatch hh
              · rw [lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, list_pow_zero_eq, ListBlank.append] at h1
                rcases lb_cons_inj h1 with ⟨_, h2⟩
                rcases lb_cons_inj h2 with ⟨_, h3⟩
                rcases lb_cons_inj h3 with ⟨_, h4⟩
                have hh := congrArg ListBlank.head h4
                rw [ListBlank.head_cons, hvr2_0] at hh; nomatch hh
              · rw [lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ,
                  list_pow_zero_eq, ListBlank.append] at h1
                rcases lb_cons_inj h1 with ⟨_, h2⟩
                rcases lb_cons_inj h2 with ⟨_, h3⟩
                rcases lb_cons_inj h3 with ⟨_, h4⟩
                rcases lb_cons_inj h4 with ⟨_, h5⟩
                have hh := congrArg ListBlank.head h5
                rw [ListBlank.head_cons, hvr2_0] at hh; nomatch hh
              · omega

private lemma not_RW_prefix_of_nonRW {xs : List (TokR × ℕ)} {s : ListBlank (Fin 2)}
    (hv : validR xs = true) (hno : ∀ w r, xs ≠ (.RW, w) :: r)
    (heq : (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s =
      encGuardedHalf specR xs) : False := by
  cases xs with
  | nil =>
      rw [encR_nil] at heq
      have hh := congrArg (fun x => x.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at hh
      nomatch hh
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | RW => exact hno d r rfl
      | R1 =>
          rw [encR_cons_R1, lb_pow_1_succ] at heq
          rcases lb_cons_inj heq with ⟨h01, _⟩; nomatch h01
      | R0 => exact not_RW_prefix_of_R0 hv heq

private lemma rw_append_inj : ∀ (a b : ℕ) {t₁ t₂ : ListBlank (Fin 2)},
    (∀ s, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s = t₁ → False) →
    (∀ s, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s = t₂ → False) →
    (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ a) +> t₁ =
      (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ b) +> t₂ →
    a = b ∧ t₁ = t₂
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, b + 1, _, _, h1, _, h => by
      rw [lb_pow_RW_succ] at h
      exact absurd h.symm (h1 _)
  | a + 1, 0, _, _, _, h2, h => by
      rw [lb_pow_RW_succ] at h
      exact absurd h (h2 _)
  | a + 1, b + 1, _, _, h1, h2, h => by
      rw [lb_pow_RW_succ, lb_pow_RW_succ] at h
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases lb_cons_inj h with ⟨_, h⟩
      rcases rw_append_inj a b h1 h2 h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private lemma validR_R0_change_d {d₁ d₂ : ℕ} {r : List (TokR × ℕ)}
    (hv : validR ((.R0, d₁) :: r) = true) : validR ((.R0, d₂) :: r) = true := by
  cases r with
  | nil => nomatch hv
  | cons f2 r2 =>
      rcases f2 with ⟨t2, c⟩
      cases t2 with
      | R0 => nomatch hv
      | RW => exact hv
      | R1 => exact hv

private lemma r0_peel_inj : ∀ (zx zy : ℕ) {rx ry : List (TokR × ℕ)},
    validR ((.R0, zx) :: rx) = true →
    validR ((.R0, zy) :: ry) = true →
    encGuardedHalf specR ((.R0, zx) :: rx) = encGuardedHalf specR ((.R0, zy) :: ry) →
    zx = zy ∧ encGuardedHalf specR rx = encGuardedHalf specR ry
  | 0, 0, rx, ry, _, _, heq => by
      rw [encR_cons_R0, encR_cons_R0, lb_pow_0_succ, lb_pow_0_succ,
        list_pow_zero_eq, ListBlank.append] at heq
      exact ⟨rfl, (lb_cons_inj heq).2⟩
  | 0, zy + 1, rx, ry, hvx, hvy, heq => by
      rw [encR_cons_R0, encR_cons_R0, lb_pow_0_succ, lb_pow_0_succ,
        list_pow_zero_eq, ListBlank.append] at heq
      have hsub : encGuardedHalf specR rx = encGuardedHalf specR ((.R0, zy) :: ry) := by
        rw [encR_cons_R0]; exact (lb_cons_inj heq).2
      have hvy' : validR ((.R0, zy) :: ry) = true := validR_R0_change_d hvy
      cases rx with
      | nil => nomatch hvx
      | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | R0 => nomatch hvx
          | R1 =>
              rw [encR_cons_R1, lb_pow_1_succ, encR_cons_R0, lb_pow_0_succ] at hsub
              rcases lb_cons_inj hsub with ⟨h10, _⟩; nomatch h10
          | RW =>
              rw [encR_cons_RW, lb_pow_RW_succ] at hsub
              exact absurd hsub (not_RW_prefix_of_R0 hvy')
  | zx + 1, 0, rx, ry, hvx, hvy, heq => by
      rw [encR_cons_R0, encR_cons_R0, lb_pow_0_succ (zx + 1), lb_pow_0_succ 0,
        list_pow_zero_eq, ListBlank.append] at heq
      have hsub : encGuardedHalf specR ((.R0, zx) :: rx) = encGuardedHalf specR ry := by
        rw [encR_cons_R0]; exact (lb_cons_inj heq).2
      have hvx' : validR ((.R0, zx) :: rx) = true := validR_R0_change_d hvx
      cases ry with
      | nil => nomatch hvy
      | cons f2 r2 =>
          rcases f2 with ⟨t2, d2⟩
          cases t2 with
          | R0 => nomatch hvy
          | R1 =>
              rw [encR_cons_R0, lb_pow_0_succ, encR_cons_R1, lb_pow_1_succ] at hsub
              rcases lb_cons_inj hsub with ⟨h01, _⟩; nomatch h01
          | RW =>
              rw [encR_cons_RW, lb_pow_RW_succ] at hsub
              exact absurd hsub.symm (not_RW_prefix_of_R0 hvx')
  | zx + 1, zy + 1, rx, ry, hvx, hvy, heq => by
      have hstep : encGuardedHalf specR ((.R0, zx) :: rx) = encGuardedHalf specR ((.R0, zy) :: ry) := by
        rw [encR_cons_R0, encR_cons_R0] at heq ⊢
        rw [lb_pow_0_succ, lb_pow_0_succ] at heq
        exact (lb_cons_inj heq).2
      rcases r0_peel_inj zx zy (validR_R0_change_d hvx) (validR_R0_change_d hvy) hstep with ⟨rfl, hr⟩
      exact ⟨rfl, hr⟩

private lemma encR_inj_aux : ∀ (n : ℕ) {xs ys : List (TokR × ℕ)},
    xs.length ≤ n → validR xs = true → validR ys = true →
    encGuardedHalf specR xs = encGuardedHalf specR ys → xs = ys
  | 0, xs, ys, hlen, _, hvy, heq => by
      cases xs with
      | nil => exact (encR_eq_default hvy heq.symm).symm
      | cons _ _ => simp at hlen
  | n + 1, [], ys, _, _, hvy, heq => (encR_eq_default hvy heq.symm).symm
  | n + 1, xs, [], _, hvx, _, heq => encR_eq_default hvx heq
  | n + 1, (tx, dx) :: rx, (ty, dy) :: ry, hlen, hvx, hvy, heq => by
      cases tx with
      | R1 =>
          cases ty with
          | R0 =>
              rw [encR_cons_R1, encR_cons_R0, lb_pow_1_succ, lb_pow_0_succ] at heq
              rcases lb_cons_inj heq with ⟨h10, _⟩; nomatch h10
          | RW =>
              rw [encR_cons_R1, encR_cons_RW, lb_pow_1_succ, lb_pow_RW_succ] at heq
              rcases lb_cons_inj heq with ⟨h10, _⟩; nomatch h10
          | R1 =>
              rw [encR_cons_R1, encR_cons_R1] at heq
              have hx0 : (encGuardedHalf specR rx).head = 0 :=
                encR_head_zero_of_nonR1 fun c r hr => by rw [hr] at hvx; nomatch hvx
              have hy0 : (encGuardedHalf specR ry).head = 0 :=
                encR_head_zero_of_nonR1 fun c r hr => by rw [hr] at hvy; nomatch hvy
              rcases ones_append_inj (dx + 1) (dy + 1) hx0 hy0 heq with ⟨hd, hr⟩
              have hd' : dx = dy := by omega
              rw [hd', encR_inj_aux n (by simp at hlen; omega) (validR_tail hvx) (validR_tail hvy) hr]
      | RW =>
          cases ty with
          | R1 =>
              rw [encR_cons_RW, encR_cons_R1, lb_pow_RW_succ, lb_pow_1_succ] at heq
              rcases lb_cons_inj heq with ⟨h01, _⟩; nomatch h01
          | R0 =>
              rw [encR_cons_RW, lb_pow_RW_succ] at heq
              exact absurd heq (not_RW_prefix_of_R0 hvy)
          | RW =>
              rw [encR_cons_RW, encR_cons_RW] at heq
              have hx_no : ∀ s, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s = encGuardedHalf specR rx → False :=
                fun _ hs => not_RW_prefix_of_nonRW (validR_tail hvx) (fun w r hr => by rw [hr] at hvx; nomatch hvx) hs
              have hy_no : ∀ s, (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> s = encGuardedHalf specR ry → False :=
                fun _ hs => not_RW_prefix_of_nonRW (validR_tail hvy) (fun w r hr => by rw [hr] at hvy; nomatch hvy) hs
              rcases rw_append_inj (dx + 1) (dy + 1) hx_no hy_no heq with ⟨hd, hr⟩
              have hd' : dx = dy := by omega
              rw [hd', encR_inj_aux n (by simp at hlen; omega) (validR_tail hvx) (validR_tail hvy) hr]
      | R0 =>
          cases ty with
          | R1 =>
              rw [encR_cons_R0, encR_cons_R1, lb_pow_0_succ, lb_pow_1_succ] at heq
              rcases lb_cons_inj heq with ⟨h01, _⟩; nomatch h01
          | RW =>
              rw [encR_cons_RW, lb_pow_RW_succ] at heq
              exact absurd heq.symm (not_RW_prefix_of_R0 hvx)
          | R0 =>
              rcases r0_peel_inj dx dy hvx hvy heq with ⟨rfl, hr⟩
              rw [encR_inj_aux n (by simp at hlen; omega) (validR_tail hvx) (validR_tail hvy) hr]

private lemma cfg_left_inj {q : Fin 6} {l₁ l₂ r₁ r₂ : ListBlank (Fin 2)}
    (h : (l₁ <{{q}} r₁) = (l₂ <{{q}} r₂)) : l₁ = l₂ ∧ r₁ = r₂ := by
  injection h with _ ht
  injection ht with hh htl hr
  exact ⟨listblank_eq_of_head_tail hh htl, hr⟩

private lemma cfg_right_inj {q : Fin 6} {l₁ l₂ r₁ r₂ : ListBlank (Fin 2)}
    (h : (l₁ {{q}}> r₁) = (l₂ {{q}}> r₂)) : l₁ = l₂ ∧ r₁ = r₂ := by
  injection h with _ ht
  injection ht with hh hl htr
  exact ⟨hl, listblank_eq_of_head_tail hh htr⟩

private lemma evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  rintro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv₁ hv₂ heq
  have ⟨_, hvL₁, hvR₁⟩ := (evalValid_iff _).mp hv₁
  have ⟨_, hvL₂, hvR₂⟩ := (evalValid_iff _).mp hv₂
  have hm : m₁ = m₂ := by
    have hq := congrArg Cfg.q heq
    dsimp only [evalStackCfg, Cfg.q] at hq
    cases m₁ <;> cases m₂ <;> cases hq <;> rfl
  subst hm
  have hlr : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ ∧
      encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
    cases m₁ with
    | mAL => exact cfg_left_inj heq
    | mEL => exact cfg_left_inj heq
    | mCR => exact cfg_right_inj heq
    | mBR => exact cfg_right_inj heq
    | mFR => exact cfg_right_inj heq
  rw [encL_inj_aux L₁.length (Nat.le_refl _) hvL₁ hvL₂ hlr.1,
    encR_inj_aux R₁.length (Nat.le_refl _) hvR₁ hvR₂ hlr.2]

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨1, by decide, ?_⟩
  rfl


-- ============================================================================
-- Section 6a: Smart Constructor Specs, `HalfUpd`, & `UnifiedJBLU` Combinators
-- ============================================================================

private lemma lb_pow_add (w : List (Fin 2)) (a b : ℕ) (t : ListBlank (Fin 2)) :
    (w ^ (a + b)) +> t = (w ^ a) +> ((w ^ b) +> t) := by
  rw [list_pow_add, append_assoc_lb]

private lemma lb_pow_0_default : ∀ n : ℕ,
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default
  | 0 => rfl
  | n + 1 => by rw [lb_pow_0_succ, lb_pow_0_default n, zero_cons_default]

private lemma cL_zero (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = 0 := rfl

private lemma cR_zero (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = 0 := rfl

private lemma bitLenL_nil : guardedStackBitLen specL [] = 0 := rfl
private lemma bitLenR_nil : guardedStackBitLen specR [] = 0 := rfl

private lemma bitLenL_L0 (d : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L0, d) :: xs) = (d + 1) + guardedStackBitLen specL xs := by
  change 1 * (1 * d + 1) + guardedStackBitLen specL xs = _
  omega

private lemma bitLenL_L1 (d : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L1, d) :: xs) = (d + 1) + guardedStackBitLen specL xs := by
  change 1 * (1 * d + 1) + guardedStackBitLen specL xs = _
  omega

private lemma bitLenL_LW (d : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.LW, d) :: xs) = 6 * (d + 1) + guardedStackBitLen specL xs := by
  change 6 * (1 * d + 1) + guardedStackBitLen specL xs = _
  omega

private lemma bitLenR_R0 (d : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.R0, d) :: xs) = (d + 1) + guardedStackBitLen specR xs := by
  change 1 * (1 * d + 1) + guardedStackBitLen specR xs = _
  omega

private lemma bitLenR_R1 (d : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.R1, d) :: xs) = (d + 1) + guardedStackBitLen specR xs := by
  change 1 * (1 * d + 1) + guardedStackBitLen specR xs = _
  omega

private lemma bitLenR_RW (d : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.RW, d) :: xs) = 6 * (d + 1) + guardedStackBitLen specR xs := by
  change 6 * (1 * d + 1) + guardedStackBitLen specR xs = _
  omega

private lemma bitLen_append {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) :
    ∀ (u rest : List (Tok × ℕ)),
      guardedStackBitLen spec (u ++ rest) =
        guardedStackBitLen spec u + guardedStackBitLen spec rest
  | [], _ => by simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | f :: u, rest => by
      simp only [List.cons_append, guardedStackBitLen_nil, guardedStackBitLen_cons, bitLen_append spec u rest]
      omega

-- Bounded `HalfUpdate` wrapper (`HalfUpd`)

private def HalfUpd {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (xs xs' : List (Tok × ℕ)) (rdMax wrMax : ℕ) (allowPeel : Bool) : Prop :=
  ∃ rd wr peel,
    HalfUpdate spec xs xs' rd wr peel ∧
    rd ≤ rdMax ∧ wr ≤ wrMax ∧ (peel = true → allowPeel = true)

private lemma hu_id {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok) (xs : List (Tok × ℕ)) :
    HalfUpd spec xs xs 0 0 false :=
  ⟨0, 0, false, Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩,
    Nat.le_refl _, Nat.le_refl _, fun h => nomatch h⟩

private lemma hu_caseA {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v rest : List (Tok × ℕ)) :
    HalfUpd spec (u ++ rest) (v ++ rest)
      (guardedStackBitLen spec u) (guardedStackBitLen spec v) false :=
  ⟨_, _, false, Or.inl ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩,
    Nat.le_refl _, Nat.le_refl _, fun h => nomatch h⟩

private lemma hu_caseB_grow {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (rest : List (Tok × ℕ))
    (hstr : 1 ≤ spec.stride t) (hle : d ≤ d') :
    HalfUpd spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest)
      (guardedStackBitLen spec u)
      (guardedStackBitLen spec v + (d' - d) * spec.stride t * (spec.word t).length)
      false := by
  refine ⟨_, _, decide (d' < d ∧ 2 ≤ d),
    Or.inr ⟨u, v, t, d, d', rest, rfl, rfl, hstr, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · have hsub : d - d' = 0 := by omega
    rw [hsub, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
  · exact Nat.le_refl _
  · intro hp
    have hlt : d' < d ∧ 2 ≤ d := of_decide_eq_true hp
    omega

private lemma hu_caseB_peel {Tok : Type*} (spec : GuardedStackSpec (Fin 2) Tok)
    (u v : List (Tok × ℕ)) (t : Tok) (d d' : ℕ) (rest : List (Tok × ℕ))
    (hstr : 1 ≤ spec.stride t) (hle : d' ≤ d) :
    HalfUpd spec (u ++ (t, d) :: rest) (v ++ (t, d') :: rest)
      (guardedStackBitLen spec u + (d - d') * spec.stride t * (spec.word t).length)
      (guardedStackBitLen spec v)
      true := by
  refine ⟨_, _, decide (d' < d ∧ 2 ≤ d),
    Or.inr ⟨u, v, t, d, d', rest, rfl, rfl, hstr, rfl, rfl, rfl⟩,
    Nat.le_refl _, ?_, fun _ => rfl⟩
  have hsub : d' - d = 0 := by omega
  rw [hsub, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]

private lemma hu_weaken {Tok : Type*} {spec : GuardedStackSpec (Fin 2) Tok}
    {xs xs' : List (Tok × ℕ)} {rd1 wr1 rd2 wr2 : ℕ} {ap1 ap2 : Bool}
    (h : HalfUpd spec xs xs' rd1 wr1 ap1)
    (hrd : rd1 ≤ rd2) (hwr : wr1 ≤ wr2) (hap : ap1 = true → ap2 = true) :
    HalfUpd spec xs xs' rd2 wr2 ap2 := by
  rcases h with ⟨rd, wr, peel, hupd, h1, h2, h3⟩
  exact ⟨rd, wr, peel, hupd, Nat.le_trans h1 hrd, Nat.le_trans h2 hwr, fun hp => hap (h3 hp)⟩

private lemma hu_prepend {Tok : Type*} {spec : GuardedStackSpec (Fin 2) Tok}
    {xs ys : List (Tok × ℕ)} {rdMax wrMax : ℕ} {allowPeel : Bool}
    (p : List (Tok × ℕ)) (h : HalfUpd spec xs ys rdMax wrMax allowPeel) :
    HalfUpd spec xs (p ++ ys) rdMax (guardedStackBitLen spec p + wrMax) allowPeel := by
  rcases h with ⟨rd, wr, peel, hupd, hrd, hwr, hp⟩
  rcases hupd with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨u, v, t, d, d', rest, rfl, rfl, hstr, rfl, rfl, rfl⟩
  · refine ⟨_, _, false, Or.inl ⟨u, p ++ v, rest, rfl, by simp [List.append_assoc], rfl, rfl, rfl⟩,
      hrd, ?_, hp⟩
    rw [bitLen_append]; omega
  · refine ⟨_, _, _, Or.inr ⟨u, p ++ v, t, d, d', rest, rfl, by simp [List.append_assoc],
      hstr, rfl, rfl, rfl⟩, hrd, ?_, hp⟩
    rw [bitLen_append]; omega

private lemma hu_cons_same {Tok : Type*} {spec : GuardedStackSpec (Fin 2) Tok}
    {xs ys : List (Tok × ℕ)} {rdMax wrMax : ℕ} {allowPeel : Bool}
    (f : Tok × ℕ) (h : HalfUpd spec xs ys rdMax wrMax allowPeel) :
    HalfUpd spec (f :: xs) (f :: ys)
      (guardedFrameBitLen spec f + rdMax)
      (guardedFrameBitLen spec f + wrMax) allowPeel := by
  rcases h with ⟨rd, wr, peel, hupd, hrd, hwr, hp⟩
  rcases hupd with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨u, v, t, d, d', rest, rfl, rfl, hstr, rfl, rfl, rfl⟩
  · refine ⟨_, _, false, Or.inl ⟨f :: u, f :: v, rest, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, hp⟩
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega
  · refine ⟨_, _, _, Or.inr ⟨f :: u, f :: v, t, d, d', rest, rfl, rfl, hstr, rfl, rfl, rfl⟩,
      ?_, ?_, hp⟩
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega

-- 4-way `UnifiedJBLU` wrappers (`cL = cR = cL' = cR' = 0` definitionally)

private lemma jblu_LL {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {apR : Bool}
    (hm : modeIsRight m = false) (hm' : modeIsRight m' = false) (hn : 1 ≤ n)
    (hL : HalfUpd specL L L' rdL wrL false)
    (hR : HalfUpd specR R R' rdR wrR apR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hmonR : R' = [] ∨ guardedStackBitLen specR R ≤ guardedStackBitLen specR R')
    (hpeelR : apR = true → guardedStackBitLen specR R < guardedStackBitLen specR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L')
      (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', cL_zero, cR_zero, cL_zero, cR_zero]
  rcases hL with ⟨rL, wL, pL, huL, hrL, hwL, hpL⟩
  rcases hR with ⟨rR, wR, pR, huR, hrR, hwR, hpR⟩
  have hpL_f : pL = false := by cases pL with | false => rfl | true => exact absurd (hpL rfl) (by decide)
  refine ⟨hn, rL, wL, rR, wR, pL, pR, huL, huR, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h1, _⟩, _⟩; rw [hpL_f] at h1; nomatch h1
  · intro _; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ⟨hmonR, hpL_f⟩
  · intro h1; rw [hpL_f] at h1; nomatch h1
  · intro h1; exact Or.inl (by simpa using hpeelR (hpR h1))

private lemma jblu_RR {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {apL : Bool}
    (hm : modeIsRight m = true) (hm' : modeIsRight m' = true) (hn : 1 ≤ n)
    (hL : HalfUpd specL L L' rdL wrL apL)
    (hR : HalfUpd specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hmonL : L' = [] ∨ guardedStackBitLen specL L ≤ guardedStackBitLen specL L')
    (hpeelL : apL = true → guardedStackBitLen specL L < guardedStackBitLen specL L') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L')
      (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', cL_zero, cR_zero, cL_zero, cR_zero]
  rcases hL with ⟨rL, wL, pL, huL, hrL, hwL, hpL⟩
  rcases hR with ⟨rR, wR, pR, huR, hrR, hwR, hpR⟩
  have hpR_f : pR = false := by cases pR with | false => rfl | true => exact absurd (hpR rfl) (by decide)
  refine ⟨hn, rL, wL, rR, wR, pL, pR, huL, huR, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ⟨h2, _⟩⟩; rw [hpR_f] at h2; nomatch h2
  · intro _; simp only [↓reduceIte, Nat.zero_add]; exact ⟨hmonL, hpR_f⟩
  · intro h1; exact Or.inl (by simpa using hpeelL (hpL h1))
  · intro h1; rw [hpR_f] at h1; nomatch h1

private lemma jblu_LR {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {apL : Bool}
    (hm : modeIsRight m = false) (hm' : modeIsRight m' = true) (hn : 1 ≤ n)
    (hL : HalfUpd specL L L' rdL wrL apL)
    (hR : HalfUpd specR R R' rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hcons : apL = true →
      guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L')
      (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', cL_zero, cR_zero, cL_zero, cR_zero]
  rcases hL with ⟨rL, wL, pL, huL, hrL, hwL, hpL⟩
  rcases hR with ⟨rR, wR, pR, huR, hrR, hwR, hpR⟩
  have hpR_f : pR = false := by cases pR with | false => rfl | true => exact absurd (hpR rfl) (by decide)
  refine ⟨hn, rL, wL, rR, wR, pL, pR, huL, huR, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ⟨h2, _⟩⟩; rw [hpR_f] at h2; nomatch h2
  · intro h; nomatch h
  · intro h1; exact Or.inr ⟨rfl, rfl, by simpa using hcons (hpL h1)⟩
  · intro h1; rw [hpR_f] at h1; nomatch h1

private lemma jblu_RL {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {apL apR : Bool}
    (hm : modeIsRight m = true) (hm' : modeIsRight m' = false) (hn : 1 ≤ n)
    (hL : HalfUpd specL L L' rdL wrL apL)
    (hR : HalfUpd specR R R' rdR wrR apR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hgrowL : apL = true → guardedStackBitLen specL L < guardedStackBitLen specL L')
    (hcons : apR = true →
      guardedStackBitLen specL L + guardedStackBitLen specR R ≤
        guardedStackBitLen specL L' + guardedStackBitLen specR R') :
    UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L')
      (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n := by
  rw [hm, hm', cL_zero, cR_zero, cL_zero, cR_zero]
  rcases hL with ⟨rL, wL, pL, huL, hrL, hwL, hpL⟩
  rcases hR with ⟨rR, wR, pR, huR, hrR, hwR, hpR⟩
  refine ⟨hn, rL, wL, rR, wR, pL, pR, huL, huR, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨h1, hnlt⟩, _⟩
    exact hnlt (by simpa using hgrowL (hpL h1))
  · intro h; nomatch h
  · intro h1; exact Or.inl (by simpa using hgrowL (hpL h1))
  · intro h1; exact Or.inr ⟨rfl, rfl, by simpa using hcons (hpR h1)⟩

-- ============================================================================
-- DFA & Smart Constructor Lemmas on `L`
-- ============================================================================

private lemma eq4_false_of_bne4 {q : Fin 5} (h : (q.val != 4) = true) : (q.val == 4) = false := by
  rcases q with ⟨_ | _ | _ | _ | _ | _, hq⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · nomatch h
  · omega

private lemma dfaStL_L1_ne4 (c : ℕ) {rest : List (TokL × ℕ)}
    (h : ((dfaStL rest).val != 4) = true) :
    ((dfaStL ((.L1, c) :: rest)).val != 4) = true := by
  rw [dfaStL_cons, if_neg (by rw [eq4_false_of_bne4 h]; decide)]
  dsimp only
  split_ifs <;> decide

private lemma dfaStL_LW_eq0 (w : ℕ) {rest : List (TokL × ℕ)}
    (h : ((dfaStL rest).val != 4) = true) :
    dfaStL ((.LW, w) :: rest) = ⟨0, by decide⟩ := by
  rw [dfaStL_cons, if_neg (by rw [eq4_false_of_bne4 h]; decide)]

private lemma dfaStL_eq1_L1_ge2 {c : ℕ} {rest : List (TokL × ℕ)}
    (h1 : (dfaStL ((.L1, c) :: rest)).val = 1) : 2 ≤ c := by
  rw [dfaStL_cons] at h1
  by_cases h4 : (dfaStL rest).val == 4
  · rw [if_pos h4] at h1; nomatch h1
  · rw [if_neg h4] at h1
    dsimp only at h1
    by_cases hc0 : (c == 0) && (dfaStL rest).val == 2
    · rw [if_pos hc0] at h1; nomatch h1
    · rw [if_neg hc0] at h1
      by_cases hc2 : 2 ≤ c
      · exact hc2
      · rw [if_neg (by simpa using hc2)] at h1; nomatch h1

private lemma dfaStL_eq2_shape {xs : List (TokL × ℕ)}
    (hwt : validLWT xs = true) (h2 : (dfaStL xs).val = 2) :
    ∃ d r2, xs = (.L0, 0) :: (.L1, d + 2) :: r2 := by
  cases xs with
  | nil => nomatch h2
  | cons f r1 =>
      rcases f with ⟨t, d0⟩
      have h4 : ¬ ((dfaStL r1).val == 4) = true := by
        intro hc; rw [dfaStL_cons, if_pos hc] at h2; nomatch h2
      cases t with
      | LW =>
          rw [dfaStL_cons, if_neg h4] at h2; nomatch h2
      | L1 =>
          rw [dfaStL_cons, if_neg h4] at h2
          dsimp only at h2
          split_ifs at h2 <;> nomatch h2
      | L0 =>
          rw [dfaStL_cons, if_neg h4] at h2
          dsimp only at h2
          by_cases hq3 : (dfaStL r1).val == 3
          · rw [if_pos hq3] at h2; nomatch h2
          · rw [if_neg hq3] at h2
            by_cases hq1 : (dfaStL r1).val == 1
            · have hr1_val : (dfaStL r1).val = 1 := beq_iff_eq.mp hq1
              cases r1 with
              | nil => nomatch hwt
              | cons f2 r2 =>
                  rcases f2 with ⟨t2, c⟩
                  cases d0 with
                  | succ _ => cases t2 <;> nomatch hwt
                  | zero =>
                      cases t2 with
                      | L0 => nomatch hwt
                      | LW => nomatch hwt
                      | L1 =>
                          have hc2 : 2 ≤ c := dfaStL_eq1_L1_ge2 hr1_val
                          exact ⟨c - 2, r2, by congr 2; congr 1; omega⟩
            · rw [if_neg hq1] at h2; nomatch h2

private lemma dfaStL_L0_L1_ne4 (c : ℕ) {rest : List (TokL × ℕ)}
    (hne4 : ((dfaStL rest).val != 4) = true)
    (hnot : ¬ (c = 0 ∧ (dfaStL rest).val = 2)) :
    ((dfaStL ((.L0, 0) :: (.L1, c) :: rest)).val != 4) = true := by
  have hq1_ne34 : (dfaStL ((.L1, c) :: rest)).val ≠ 3 ∧ (dfaStL ((.L1, c) :: rest)).val ≠ 4 := by
    rw [dfaStL_cons, if_neg (by rw [eq4_false_of_bne4 hne4]; decide)]
    dsimp only
    have hnotb : ¬ (((c == 0) && (dfaStL rest).val == 2) = true) := by
      intro hb
      rcases Bool.and_eq_true _ _ |>.mp hb with ⟨hc0, hq2⟩
      exact hnot ⟨beq_iff_eq.mp hc0, beq_iff_eq.mp hq2⟩
    rw [if_neg hnotb]
    split_ifs <;> decide
  rw [dfaStL_cons]
  have h4' : ¬ ((dfaStL ((.L1, c) :: rest)).val == 4) = true :=
    fun hb => hq1_ne34.2 (beq_iff_eq.mp hb)
  have h3' : ¬ ((dfaStL ((.L1, c) :: rest)).val == 3) = true :=
    fun hb => hq1_ne34.1 (beq_iff_eq.mp hb)
  rw [if_neg h4']
  dsimp only
  rw [if_neg h3']
  split_ifs <;> decide

private lemma validLWT_L1_change_d (d₁ d₂ : ℕ) (rest : List (TokL × ℕ)) :
    validLWT ((.L1, d₁) :: rest) = validLWT ((.L1, d₂) :: rest) := by
  cases rest with
  | nil => rfl
  | cons f r => rcases f with ⟨t, c⟩; cases t <;> cases c <;> rfl

private lemma validLWT_LW_change_d (d₁ d₂ : ℕ) (rest : List (TokL × ℕ)) :
    validLWT ((.LW, d₁) :: rest) = validLWT ((.LW, d₂) :: rest) := by
  cases rest with
  | nil => rfl
  | cons f r => rcases f with ⟨t, c⟩; cases t <;> cases c <;> rfl

-- `pushL1` specs

private lemma headL_pushL1 (m : StackMode) (k : ℕ) (xs : List (TokL × ℕ)) :
    headL m (pushL1 (k + 1) xs) = true := by
  cases xs with
  | nil => cases m <;> rfl
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t <;> cases m <;> rfl

private lemma validL_pushL1 (k : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    validL (pushL1 k xs) = true := by
  cases k with
  | zero => exact hv
  | succ k' =>
      rcases Bool.and_eq_true _ _ |>.mp hv with ⟨hwt, hdfa⟩
      cases xs with
      | nil =>
          unfold pushL1 validL
          rw [Bool.and_eq_true]
          exact ⟨rfl, dfaStL_L1_ne4 k' rfl⟩
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              have hr_dfa : ((dfaStL r).val != 4) = true := dfaStL_ne4_tail hdfa
              unfold pushL1 validL
              rw [Bool.and_eq_true, ← validLWT_L1_change_d d (d + k' + 1) r]
              exact ⟨hwt, dfaStL_L1_ne4 _ hr_dfa⟩
          | L0 =>
              rcases validL_L0_shape hv with ⟨rfl, c, r2, rfl⟩
              unfold pushL1 validL
              rw [Bool.and_eq_true]
              exact ⟨hwt, dfaStL_L1_ne4 _ hdfa⟩
          | LW =>
              unfold pushL1 validL
              rw [Bool.and_eq_true]
              exact ⟨hwt, dfaStL_L1_ne4 _ hdfa⟩

private lemma encL_pushL1 (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL1 k xs) =
      (([1] : List (Fin 2)) ^ k) +> encGuardedHalf specL xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases xs with
      | nil => dsimp only [pushL1]; rw [encL_cons_L1]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 => dsimp only [pushL1]; rw [encL_cons_L1]
          | LW => dsimp only [pushL1]; rw [encL_cons_L1]
          | L1 =>
              dsimp only [pushL1]
              rw [encL_cons_L1, encL_cons_L1,
                show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, lb_pow_add]

private lemma bitLenL_pushL1 (k : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL1 k xs) = k + guardedStackBitLen specL xs := by
  cases k with
  | zero => simp [pushL1]
  | succ k' =>
      cases xs with
      | nil => simp [pushL1, bitLenL_L1]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 => simp [pushL1, bitLenL_L1]
          | LW => simp [pushL1, bitLenL_L1]
          | L1 => rw [pushL1, bitLenL_L1, bitLenL_L1]; omega

private lemma hu_pushL1 (k : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpd specL xs (pushL1 k xs) 0 k false := by
  cases k with
  | zero => exact hu_id specL xs
  | succ k' =>
      cases xs with
      | nil =>
          simpa [pushL1, bitLenL_L1, bitLenL_nil] using hu_caseA specL [] [(.L1, k')] []
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 =>
              simpa [pushL1, bitLenL_L1, bitLenL_nil] using
                hu_caseA specL [] [(.L1, k')] ((.L0, d) :: r)
          | LW =>
              simpa [pushL1, bitLenL_L1, bitLenL_nil] using
                hu_caseA specL [] [(.L1, k')] ((.LW, d) :: r)
          | L1 =>
              have h := hu_caseB_grow specL [] [] .L1 d (d + k' + 1) r (by decide) (by omega)
              refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
              change 0 + (d + k' + 1 - d) * 1 * 1 ≤ k' + 1
              omega

-- `pushLW` specs

private lemma validL_pushLW (k : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    validL (pushLW k xs) = true := by
  cases k with
  | zero => exact hv
  | succ k' =>
      rcases Bool.and_eq_true _ _ |>.mp hv with ⟨hwt, hdfa⟩
      cases xs with
      | nil =>
          unfold pushLW validL
          rw [Bool.and_eq_true, dfaStL_LW_eq0 k' rfl]
          exact ⟨rfl, rfl⟩
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW =>
              have hr_dfa : ((dfaStL r).val != 4) = true := dfaStL_ne4_tail hdfa
              unfold pushLW validL
              rw [Bool.and_eq_true, ← validLWT_LW_change_d d (d + k' + 1) r, dfaStL_LW_eq0 _ hr_dfa]
              exact ⟨hwt, rfl⟩
          | L1 =>
              unfold pushLW validL
              rw [Bool.and_eq_true, dfaStL_LW_eq0 _ hdfa]
              exact ⟨hwt, rfl⟩
          | L0 =>
              rcases validL_L0_shape hv with ⟨rfl, c, r2, rfl⟩
              unfold pushLW validL
              rw [Bool.and_eq_true, dfaStL_LW_eq0 _ hdfa]
              exact ⟨hwt, rfl⟩

private lemma encL_pushLW (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushLW k xs) =
      (([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specL xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases xs with
      | nil => dsimp only [pushLW]; rw [encL_cons_LW]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 => dsimp only [pushLW]; rw [encL_cons_LW]
          | L1 => dsimp only [pushLW]; rw [encL_cons_LW]
          | LW =>
              dsimp only [pushLW]
              rw [encL_cons_LW, encL_cons_LW,
                show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, lb_pow_add]

private lemma bitLenL_pushLW (k : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushLW k xs) = 6 * k + guardedStackBitLen specL xs := by
  cases k with
  | zero => simp [pushLW]
  | succ k' =>
      cases xs with
      | nil => dsimp only [pushLW]; rw [bitLenL_LW, bitLenL_nil]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 => dsimp only [pushLW]; rw [bitLenL_LW]
          | L1 => dsimp only [pushLW]; rw [bitLenL_LW]
          | LW => dsimp only [pushLW]; rw [bitLenL_LW, bitLenL_LW]; omega

private lemma hu_pushLW (k : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpd specL xs (pushLW k xs) 0 (6 * k) false := by
  cases k with
  | zero => exact hu_id specL xs
  | succ k' =>
      cases xs with
      | nil =>
          have h := hu_caseA specL [] [(.LW, k')] []
          refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
          rw [bitLenL_LW, bitLenL_nil]; omega
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 =>
              have h := hu_caseA specL [] [(.LW, k')] ((.L0, d) :: r)
              refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
              rw [bitLenL_LW, bitLenL_nil]; omega
          | L1 =>
              have h := hu_caseA specL [] [(.LW, k')] ((.L1, d) :: r)
              refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
              rw [bitLenL_LW, bitLenL_nil]; omega
          | LW =>
              have h := hu_caseB_grow specL [] [] .LW d (d + k' + 1) r (by decide) (by omega)
              refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
              change 0 + (d + k' + 1 - d) * 1 * 6 ≤ 6 * (k' + 1)
              omega

-- `.LW` bounce specs (used in both `mAL` and `mEL`)

private lemma validL_lwBounce0 {restL : List (TokL × ℕ)}
    (hv : validL ((.LW, 0) :: restL) = true) :
    validL ((.L1, 1) :: (.L0, 0) :: pushL1 3 restL) = true := by
  have hvr : validL restL = true := validL_tail hv
  have hv3 : validL (pushL1 3 restL) = true := validL_pushL1 3 hvr
  rcases Bool.and_eq_true _ _ |>.mp hv3 with ⟨hwt3, hdfa3⟩
  have hshape3 : ∃ c3 r3, pushL1 3 restL = (.L1, c3 + 2) :: r3 := by
    cases restL with
    | nil => exact ⟨0, [], rfl⟩
    | cons f r =>
        rcases f with ⟨t, d⟩
        cases t with
        | L0 => exact ⟨0, (.L0, d) :: r, rfl⟩
        | LW => exact ⟨0, (.LW, d) :: r, rfl⟩
        | L1 => exact ⟨d + 1, r, rfl⟩
  rcases hshape3 with ⟨c3, r3, h3eq⟩
  rw [h3eq] at hwt3 hdfa3 ⊢
  have hr3_dfa : ((dfaStL r3).val != 4) = true := dfaStL_ne4_tail hdfa3
  have hq3 : dfaStL ((.L1, c3 + 2) :: r3) = ⟨1, by decide⟩ := by
    rw [dfaStL_cons, if_neg (by rw [eq4_false_of_bne4 hr3_dfa]; decide)]
    dsimp only
    have hc0 : (c3 + 2 == 0) = false := rfl
    rw [hc0, Bool.false_and, if_neg (by decide), if_pos (decide_eq_true (by omega))]
  have hq0 : dfaStL ((.L1, 1) :: (.L0, 0) :: (.L1, c3 + 2) :: r3) = ⟨0, by decide⟩ := by
    rw [dfaStL_cons, dfaStL_cons, hq3]; rfl
  unfold validL
  rw [Bool.and_eq_true, hq0]
  exact ⟨hwt3, rfl⟩

private lemma encL_lwBounce0 (restL : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, 1) :: (.L0, 0) :: pushL1 3 restL) =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specL restL := by
  rw [encL_cons_L1, encL_cons_L0, encL_pushL1]
  rfl

private lemma bitLenL_lwBounce0 (restL : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L1, 1) :: (.L0, 0) :: pushL1 3 restL) =
      guardedStackBitLen specL ((.LW, 0) :: restL) := by
  rw [bitLenL_L1, bitLenL_L0, bitLenL_pushL1, bitLenL_LW]; omega

private lemma hu_lwBounce0 (restL : List (TokL × ℕ)) :
    HalfUpd specL ((.LW, 0) :: restL) ((.L1, 1) :: (.L0, 0) :: pushL1 3 restL) 6 6 false := by
  cases restL with
  | nil =>
      have h := hu_caseA specL [(.LW, 0)] [(.L1, 1), (.L0, 0), (.L1, 2)] []
      refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
      · rw [bitLenL_LW, bitLenL_nil]
      · rw [bitLenL_L1, bitLenL_L0, bitLenL_L1, bitLenL_nil]
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          have h := hu_caseA specL [(.LW, 0)] [(.L1, 1), (.L0, 0), (.L1, 2)] ((.L0, d) :: r)
          refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
          · rw [bitLenL_LW, bitLenL_nil]
          · rw [bitLenL_L1, bitLenL_L0, bitLenL_L1, bitLenL_nil]
      | LW =>
          have h := hu_caseA specL [(.LW, 0)] [(.L1, 1), (.L0, 0), (.L1, 2)] ((.LW, d) :: r)
          refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
          · rw [bitLenL_LW, bitLenL_nil]
          · rw [bitLenL_L1, bitLenL_L0, bitLenL_L1, bitLenL_nil]
      | L1 =>
          have h := hu_caseB_grow specL [(.LW, 0)] [(.L1, 1), (.L0, 0)] .L1 d (d + 3) r
            (by decide) (by omega)
          refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
          · rw [bitLenL_LW, bitLenL_nil]
          · rw [bitLenL_L1, bitLenL_L0, bitLenL_nil]
            change 3 + (d + 3 - d) * 1 * 1 ≤ 6; omega

private lemma validL_lwBounceSucc (d : ℕ) {restL : List (TokL × ℕ)}
    (hv : validL ((.LW, d + 1) :: restL) = true) :
    validL ((.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d) :: restL) = true := by
  rcases Bool.and_eq_true _ _ |>.mp hv with ⟨hwt, hdfa⟩
  have hr_dfa : ((dfaStL restL).val != 4) = true := dfaStL_ne4_tail hdfa
  have hwt' : validLWT ((.LW, d) :: restL) = true := by
    rw [validLWT_LW_change_d d (d + 1) restL]; exact hwt
  have hq_lw : dfaStL ((.LW, d) :: restL) = ⟨0, by decide⟩ := dfaStL_LW_eq0 d hr_dfa
  have hq_top : dfaStL ((.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d) :: restL) = ⟨0, by decide⟩ := by
    rw [dfaStL_cons, dfaStL_cons, dfaStL_cons, hq_lw]; rfl
  unfold validL
  rw [Bool.and_eq_true, hq_top]
  exact ⟨hwt', rfl⟩

private lemma encL_lwBounceSucc (d : ℕ) (restL : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d) :: restL) =
      (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        encGuardedHalf specL ((.LW, d) :: restL) := by
  rw [encL_cons_L1, encL_cons_L0, encL_cons_L1]
  rfl

private lemma bitLenL_lwBounceSucc (d : ℕ) (restL : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d) :: restL) =
      guardedStackBitLen specL ((.LW, d + 1) :: restL) := by
  rw [bitLenL_L1, bitLenL_L0, bitLenL_L1, bitLenL_LW, bitLenL_LW]; omega

private lemma hu_lwBounceSucc (d : ℕ) (restL : List (TokL × ℕ)) :
    HalfUpd specL ((.LW, d + 1) :: restL)
      ((.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d) :: restL) 6 6 true := by
  have h := hu_caseB_peel specL [] [(.L1, 1), (.L0, 0), (.L1, 2)] .LW (d + 1) d restL
    (by decide) (by omega)
  refine hu_weaken h ?_ ?_ (fun _ => rfl)
  · rw [bitLenL_nil]; change 0 + (d + 1 - d) * 1 * 6 ≤ 6; omega
  · rw [bitLenL_L1, bitLenL_L0, bitLenL_L1, bitLenL_nil]

-- `pushL0OnL1`, `pushL0One`, `pushL10One`, `pushL10s` specs

private lemma not_L1_pushLW (k : ℕ) (xs : List (TokL × ℕ))
    (hno : ∀ c r, xs ≠ (.L1, c) :: r) :
    ∀ c r, pushLW k xs ≠ (.L1, c) :: r := by
  cases k with
  | zero => exact hno
  | succ k' =>
      cases xs with
      | nil => intro _ _ h; nomatch h
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t <;> (intro _ _ h; nomatch h)

private lemma not_L1_pushL0OnL1 (c : ℕ) (rest : List (TokL × ℕ)) :
    ∀ c' r', pushL0OnL1 c rest ≠ (.L1, c') :: r' := by
  cases c with
  | succ _ => intro _ _ h; nomatch h
  | zero =>
      cases rest with
      | nil => intro _ _ h; nomatch h
      | cons f1 r1 =>
          rcases f1 with ⟨t1, d1⟩
          cases t1 with
          | L1 => intro _ _ h; nomatch h
          | LW => intro _ _ h; nomatch h
          | L0 =>
              cases d1 with
              | succ _ => intro _ _ h; nomatch h
              | zero =>
                  cases r1 with
                  | nil => intro _ _ h; nomatch h
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L0 => intro _ _ h; nomatch h
                      | LW => intro _ _ h; nomatch h
                      | L1 =>
                          rcases d2 with _ | _ | d
                          · intro _ _ h; nomatch h
                          · intro _ _ h; nomatch h
                          · cases d with
                            | zero =>
                                change ∀ c' r', pushLW 1 r2 ≠ (.L1, c') :: r'
                                exact not_L1_pushLW 1 [] (fun _ _ h => nomatch h) |> fun _ =>
                                  by cases r2 with
                                     | nil => intro _ _ h; nomatch h
                                     | cons f3 r3 =>
                                         rcases f3 with ⟨t3, _⟩; cases t3 <;> (intro _ _ h; nomatch h)
                            | succ d' => intro _ _ h; nomatch h

private lemma validL_pushL0OnL1 {c : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L1, c) :: rest) = true) :
    validL (pushL0OnL1 c rest) = true := by
  have hvr : validL rest = true := validL_tail hv
  rcases Bool.and_eq_true _ _ |>.mp hv with ⟨hwt, _⟩
  rcases Bool.and_eq_true _ _ |>.mp hvr with ⟨hwt_r, hdfa_r⟩
  have hnonCoalesce :
      ¬ (c = 0 ∧ ∃ d r2, rest = (.L0, 0) :: (.L1, d + 2) :: r2) →
      validL ((.L0, 0) :: (.L1, c) :: rest) = true := by
    intro hnc
    unfold validL
    rw [Bool.and_eq_true]
    refine ⟨hwt, dfaStL_L0_L1_ne4 c hdfa_r ?_⟩
    rintro ⟨rfl, hq2⟩
    exact hnc ⟨rfl, dfaStL_eq2_shape hwt_r hq2⟩
  cases c with
  | succ c' =>
      exact hnonCoalesce (fun ⟨hc, _⟩ => nomatch hc)
  | zero =>
      cases rest with
      | nil => exact hnonCoalesce (fun ⟨_, _, _, hr⟩ => nomatch hr)
      | cons f1 r1 =>
          rcases f1 with ⟨t1, d1⟩
          cases t1 with
          | L1 => nomatch hwt
          | LW => exact hnonCoalesce (fun ⟨_, _, _, hr⟩ => nomatch hr)
          | L0 =>
              cases d1 with
              | succ _ => nomatch hwt
              | zero =>
                  cases r1 with
                  | nil => nomatch hwt_r
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L0 => nomatch hwt_r
                      | LW => nomatch hwt_r
                      | L1 =>
                          rcases d2 with _ | _ | d
                          · exact hnonCoalesce (fun ⟨_, d', _, hr⟩ => by injection hr with _ hr'; injection hr' with h2 _; injection h2; omega)
                          · exact hnonCoalesce (fun ⟨_, d', _, hr⟩ => by injection hr with _ hr'; injection hr' with h2 _; injection h2; omega)
                          · have hvr1 : validL ((.L1, d + 2) :: r2) = true := validL_tail hvr
                            have hvr2 : validL r2 = true := validL_tail hvr1
                            cases d with
                            | zero =>
                                change validL (pushLW 1 r2) = true
                                exact validL_pushLW 1 hvr2
                            | succ d' =>
                                change validL ((.LW, 0) :: (.L1, d') :: r2) = true
                                rcases Bool.and_eq_true _ _ |>.mp hvr1 with ⟨hwt1, _⟩
                                rcases Bool.and_eq_true _ _ |>.mp hvr2 with ⟨_, hdfa2⟩
                                have hwt_d' : validLWT ((.L1, d') :: r2) = true := by
                                  rw [validLWT_L1_change_d d' (d' + 3) r2]; exact hwt1
                                have hdfa_d' : ((dfaStL ((.L1, d') :: r2)).val != 4) = true :=
                                  dfaStL_L1_ne4 d' hdfa2
                                unfold validL
                                rw [Bool.and_eq_true, dfaStL_LW_eq0 0 hdfa_d']
                                exact ⟨hwt_d', rfl⟩

private lemma encL_pushL0OnL1 (c : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL0OnL1 c rest) =
      (0 : Fin 2) >> encGuardedHalf specL ((.L1, c) :: rest) := by
  have hdef : encGuardedHalf specL ((.L0, 0) :: (.L1, c) :: rest) =
      (0 : Fin 2) >> encGuardedHalf specL ((.L1, c) :: rest) := by
    rw [encL_cons_L0]; rfl
  cases c with
  | succ _ => exact hdef
  | zero =>
      cases rest with
      | nil => exact hdef
      | cons f1 r1 =>
          rcases f1 with ⟨t1, d1⟩
          cases t1 with
          | L1 => exact hdef
          | LW => exact hdef
          | L0 =>
              cases d1 with
              | succ _ => exact hdef
              | zero =>
                  cases r1 with
                  | nil => exact hdef
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L0 => exact hdef
                      | LW => exact hdef
                      | L1 =>
                          rcases d2 with _ | _ | d
                          · exact hdef
                          · exact hdef
                          · cases d with
                            | zero =>
                                change encGuardedHalf specL (pushLW 1 r2) = _
                                rw [encL_pushLW, encL_cons_L1, encL_cons_L0, encL_cons_L1]
                                rfl
                            | succ d' =>
                                change encGuardedHalf specL ((.LW, 0) :: (.L1, d') :: r2) = _
                                rw [encL_cons_LW, encL_cons_L1, encL_cons_L1, encL_cons_L0, encL_cons_L1]
                                rfl

private lemma bitLenL_pushL0OnL1 (c : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL0OnL1 c rest) =
      1 + guardedStackBitLen specL ((.L1, c) :: rest) := by
  have hdef : guardedStackBitLen specL ((.L0, 0) :: (.L1, c) :: rest) =
      1 + guardedStackBitLen specL ((.L1, c) :: rest) := by
    rw [bitLenL_L0]
  cases c with
  | succ _ => exact hdef
  | zero =>
      cases rest with
      | nil => exact hdef
      | cons f1 r1 =>
          rcases f1 with ⟨t1, d1⟩
          cases t1 with
          | L1 => exact hdef
          | LW => exact hdef
          | L0 =>
              cases d1 with
              | succ _ => exact hdef
              | zero =>
                  cases r1 with
                  | nil => exact hdef
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L0 => exact hdef
                      | LW => exact hdef
                      | L1 =>
                          rcases d2 with _ | _ | d
                          · exact hdef
                          · exact hdef
                          · cases d with
                            | zero =>
                                change guardedStackBitLen specL (pushLW 1 r2) = _
                                rw [bitLenL_pushLW, bitLenL_L1, bitLenL_L0, bitLenL_L1]; omega
                            | succ d' =>
                                change guardedStackBitLen specL ((.LW, 0) :: (.L1, d') :: r2) = _
                                rw [bitLenL_LW, bitLenL_L1, bitLenL_L1, bitLenL_L0, bitLenL_L1]; omega

private lemma hu_pop_pushLW1 (u : List (TokL × ℕ)) (r2 : List (TokL × ℕ)) :
    HalfUpd specL (u ++ r2) (pushLW 1 r2)
      (guardedStackBitLen specL u) 6 false := by
  cases r2 with
  | nil =>
      have h := hu_caseA specL u [(.LW, 0)] []
      refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
      rw [bitLenL_LW, bitLenL_nil]
  | cons f3 r3 =>
      rcases f3 with ⟨t3, w⟩
      cases t3 with
      | L0 =>
          have h := hu_caseA specL u [(.LW, 0)] ((.L0, w) :: r3)
          refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
          rw [bitLenL_LW, bitLenL_nil]
      | L1 =>
          have h := hu_caseA specL u [(.LW, 0)] ((.L1, w) :: r3)
          refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
          rw [bitLenL_LW, bitLenL_nil]
      | LW =>
          have h := hu_caseB_grow specL u [] .LW w (w + 1) r3 (by decide) (by omega)
          refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
          rw [bitLenL_nil]; change 0 + (w + 1 - w) * 1 * 6 ≤ 6; omega

private lemma hu_pushL0OnL1 (c : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpd specL ((.L1, c) :: rest) (pushL0OnL1 c rest) 5 6 true := by
  have hdef : HalfUpd specL ((.L1, c) :: rest) ((.L0, 0) :: (.L1, c) :: rest) 5 6 true := by
    have h := hu_caseA specL [] [(.L0, 0)] ((.L1, c) :: rest)
    refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
    · rw [bitLenL_nil]; omega
    · rw [bitLenL_L0, bitLenL_nil]; omega
  cases c with
  | succ _ => exact hdef
  | zero =>
      cases rest with
      | nil => exact hdef
      | cons f1 r1 =>
          rcases f1 with ⟨t1, d1⟩
          cases t1 with
          | L1 => exact hdef
          | LW => exact hdef
          | L0 =>
              cases d1 with
              | succ _ => exact hdef
              | zero =>
                  cases r1 with
                  | nil => exact hdef
                  | cons f2 r2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L0 => exact hdef
                      | LW => exact hdef
                      | L1 =>
                          rcases d2 with _ | _ | d
                          · exact hdef
                          · exact hdef
                          · cases d with
                            | zero =>
                                change HalfUpd specL ([(.L1, 0), (.L0, 0), (.L1, 2)] ++ r2) (pushLW 1 r2) 5 6 true
                                refine hu_weaken (hu_pop_pushLW1 [(.L1, 0), (.L0, 0), (.L1, 2)] r2)
                                  ?_ (Nat.le_refl _) (fun hb => nomatch hb)
                                rw [bitLenL_L1, bitLenL_L0, bitLenL_L1, bitLenL_nil]
                            | succ d' =>
                                change HalfUpd specL ([(.L1, 0), (.L0, 0)] ++ (.L1, d' + 3) :: r2)
                                  ([(.LW, 0)] ++ (.L1, d') :: r2) 5 6 true
                                refine hu_weaken
                                  (hu_caseB_peel specL [(.L1, 0), (.L0, 0)] [(.LW, 0)] .L1 (d' + 3) d' r2
                                    (by decide) (by omega)) ?_ ?_ (fun _ => rfl)
                                · rw [bitLenL_L1, bitLenL_L0, bitLenL_nil]
                                  change 2 + (d' + 3 - d') * 1 * 1 ≤ 5; omega
                                · rw [bitLenL_LW, bitLenL_nil]

private lemma validL_pushL10One {c : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L1, c) :: rest) = true) :
    validL (pushL10One ((.L1, c) :: rest)) = true := by
  have hv0 := validL_pushL0OnL1 hv
  have hno := not_L1_pushL0OnL1 c rest
  rcases Bool.and_eq_true _ _ |>.mp hv0 with ⟨hwt0, hdfa0⟩
  change validL ((.L1, 0) :: pushL0OnL1 c rest) = true
  unfold validL
  rw [Bool.and_eq_true]
  refine ⟨?_, dfaStL_L1_ne4 0 hdfa0⟩
  cases h : pushL0OnL1 c rest with
  | nil => rfl
  | cons f r =>
      rw [h] at hwt0 hv0
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact absurd h (hno d r)
      | LW => exact hwt0
      | L0 =>
          rcases validL_L0_shape hv0 with ⟨rfl, _, _, rfl⟩
          exact hwt0

private lemma pushL10s_starts_L1 : ∀ (q : ℕ) (c : ℕ) (rest : List (TokL × ℕ)),
    ∃ c' rest', pushL10s q ((.L1, c) :: rest) = (.L1, c') :: rest'
  | 0, c, rest => ⟨c, rest, rfl⟩
  | q + 1, c, rest => by
      rcases pushL10s_starts_L1 q c rest with ⟨c', rest', heq⟩
      exact ⟨0, pushL0OnL1 c' rest', by rw [pushL10s, heq, pushL10One]⟩

private lemma headL_pushL10s (m : StackMode) (q c : ℕ) (rest : List (TokL × ℕ)) :
    headL m (pushL10s q ((.L1, c) :: rest)) = true := by
  rcases pushL10s_starts_L1 q c rest with ⟨c', rest', heq⟩
  rw [heq]; cases m <;> rfl

private lemma validL_pushL10s : ∀ (q : ℕ) {c : ℕ} {rest : List (TokL × ℕ)},
    validL ((.L1, c) :: rest) = true → validL (pushL10s q ((.L1, c) :: rest)) = true
  | 0, _, _, hv => hv
  | q + 1, c, rest, hv => by
      have ih := validL_pushL10s q hv
      rcases pushL10s_starts_L1 q c rest with ⟨c', rest', heq⟩
      rw [pushL10s, heq]
      rw [heq] at ih
      exact validL_pushL10One ih

private lemma validL_pushL0One_pushL10s (q : ℕ) {c : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L1, c) :: rest) = true) :
    validL (pushL0One (pushL10s q ((.L1, c) :: rest))) = true := by
  have hvq := validL_pushL10s q hv
  rcases pushL10s_starts_L1 q c rest with ⟨c', rest', heq⟩
  rw [heq] at hvq ⊢
  exact validL_pushL0OnL1 hvq

private lemma encL_pushL10s : ∀ (q : ℕ) (c : ℕ) (rest : List (TokL × ℕ)),
    encGuardedHalf specL (pushL10s q ((.L1, c) :: rest)) =
      (([1, 0] : List (Fin 2)) ^ q) +> encGuardedHalf specL ((.L1, c) :: rest)
  | 0, _, _ => rfl
  | q + 1, c, rest => by
      rcases pushL10s_starts_L1 q c rest with ⟨c', rest', heq⟩
      have ih := encL_pushL10s q c rest
      rw [pushL10s, heq, pushL10One, encL_cons_L1, lb_pow_1_succ 0, list_pow_zero_eq,
        ListBlank.append, encL_pushL0OnL1, ← heq, ih]
      rfl

private lemma encL_pushL0One_pushL10s (q c : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (pushL0One (pushL10s q ((.L1, c) :: rest))) =
      (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ q) +> encGuardedHalf specL ((.L1, c) :: rest)) := by
  rcases pushL10s_starts_L1 q c rest with ⟨c', rest', heq⟩
  rw [heq, pushL0One, encL_pushL0OnL1, ← heq, encL_pushL10s]

private lemma bitLenL_pushL10s : ∀ (q c : ℕ) (rest : List (TokL × ℕ)),
    guardedStackBitLen specL (pushL10s q ((.L1, c) :: rest)) =
      2 * q + guardedStackBitLen specL ((.L1, c) :: rest)
  | 0, _, _ => by simp [pushL10s]
  | q + 1, c, rest => by
      rcases pushL10s_starts_L1 q c rest with ⟨c', rest', heq⟩
      have ih := bitLenL_pushL10s q c rest
      rw [pushL10s, heq, pushL10One, bitLenL_L1, bitLenL_pushL0OnL1, ← heq, ih]
      omega

private lemma bitLenL_pushL0One_pushL10s (q c : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushL0One (pushL10s q ((.L1, c) :: rest))) =
      (2 * q + 1) + guardedStackBitLen specL ((.L1, c) :: rest) := by
  rcases pushL10s_starts_L1 q c rest with ⟨c', rest', heq⟩
  rw [heq, pushL0One, bitLenL_pushL0OnL1, ← heq, bitLenL_pushL10s]
  omega

-- `HalfUpd` for `pushL10s q (pushL1 k ((.L1, c) :: rest))` (`k ≤ 3`) via `NoCoalesceTail`

private def NoCoalesceTail : List (TokL × ℕ) → Prop
  | (.L0, 0) :: (.L1, _ + 2) :: _ => False
  | _ => True

private lemma pushL0OnL1_of_noCoalesce {tail : List (TokL × ℕ)} (h : NoCoalesceTail tail) :
    pushL0OnL1 0 tail = (.L0, 0) :: (.L1, 0) :: tail := by
  cases tail with
  | nil => rfl
  | cons f1 r1 =>
      rcases f1 with ⟨t1, d1⟩
      cases t1 with
      | L1 => rfl
      | LW => rfl
      | L0 =>
          cases d1 with
          | succ _ => rfl
          | zero =>
              cases r1 with
              | nil => rfl
              | cons f2 r2 =>
                  rcases f2 with ⟨t2, d2⟩
                  cases t2 with
                  | L0 => rfl
                  | LW => rfl
                  | L1 =>
                      rcases d2 with _ | _ | _
                      · rfl
                      · rfl
                      · exact False.elim h

private def alt10 : ℕ → List (TokL × ℕ)
  | 0 => []
  | m + 1 => (.L1, 0) :: (.L0, 0) :: alt10 m

private lemma bitLenL_alt10 : ∀ m : ℕ, guardedStackBitLen specL (alt10 m) = 2 * m
  | 0 => rfl
  | m + 1 => by rw [alt10, bitLenL_L1, bitLenL_L0, bitLenL_alt10 m]; omega

private lemma alt10_snoc : ∀ k : ℕ,
    alt10 k ++ [(.L1, 0), (.L0, 0)] = (.L1, 0) :: (.L0, 0) :: alt10 k
  | 0 => rfl
  | k + 1 => by simp only [alt10, List.cons_append, alt10_snoc k]

private lemma pushL10s_of_noCoalesce : ∀ (m : ℕ) {tail : List (TokL × ℕ)},
    NoCoalesceTail tail →
    pushL10s m ((.L1, 0) :: tail) = alt10 m ++ ((.L1, 0) :: tail) ∧
    pushL0One (pushL10s m ((.L1, 0) :: tail)) =
      ((.L0, 0) :: alt10 m) ++ ((.L1, 0) :: tail)
  | 0, tail, h => ⟨rfl, pushL0OnL1_of_noCoalesce h⟩
  | m + 1, tail, h => by
      have h1 : NoCoalesceTail ((.L0, 0) :: (.L1, 0) :: tail) := trivial
      have step1 : pushL10s (m + 1) ((.L1, 0) :: tail) =
          pushL10s m ((.L1, 0) :: (.L0, 0) :: (.L1, 0) :: tail) := by
        clear h1
        induction m with
        | zero => dsimp only [pushL10s, pushL10One]; rw [pushL0OnL1_of_noCoalesce h]
        | succ m' ih =>
            change pushL10One (pushL10s (m' + 1) ((.L1, 0) :: tail)) =
              pushL10One (pushL10s m' ((.L1, 0) :: (.L0, 0) :: (.L1, 0) :: tail))
            rw [ih]
      rcases pushL10s_of_noCoalesce m h1 with ⟨eqA, eqB⟩
      have hinner : alt10 m ++ (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: tail =
          alt10 (m + 1) ++ (.L1, 0) :: tail := by
        change alt10 m ++ ([(.L1, 0), (.L0, 0)] ++ ((.L1, 0) :: tail)) = _
        rw [← List.append_assoc, alt10_snoc m, alt10]
      refine ⟨?_, ?_⟩
      · rw [step1, eqA, hinner]
      · rw [step1, eqB, List.cons_append, hinner, ← List.cons_append]

private lemma noCoalesce_pushLW1 (r : List (TokL × ℕ)) : NoCoalesceTail (pushLW 1 r) := by
  cases r with
  | nil => trivial
  | cons f r' => rcases f with ⟨t, _⟩; cases t <;> trivial

private lemma noCoalesce_pushL0OnL1_lt2 {c : ℕ} (hc : c < 2) (rest : List (TokL × ℕ)) :
    NoCoalesceTail (pushL0OnL1 c rest) := by
  rcases c with _ | _ | c
  · cases rest with
    | nil => trivial
    | cons f1 r1 =>
        rcases f1 with ⟨t1, d1⟩
        cases t1 with
        | L1 => trivial
        | LW => trivial
        | L0 =>
            cases d1 with
            | succ _ => trivial
            | zero =>
                cases r1 with
                | nil => trivial
                | cons f2 r2 =>
                    rcases f2 with ⟨t2, d2⟩
                    cases t2 with
                    | L0 => trivial
                    | LW => trivial
                    | L1 =>
                        rcases d2 with _ | _ | d
                        · trivial
                        · trivial
                        · cases d with
                          | zero => exact noCoalesce_pushLW1 r2
                          | succ _ => trivial
  · trivial
  · omega

private lemma hu_step2_base {k c : ℕ} (hk : k ≤ 3) (rest : List (TokL × ℕ)) :
    let L := (.L1, c) :: rest
    let tail2 := pushL0One (pushL10s 1 (pushL1 k L))
    NoCoalesceTail tail2 ∧ HalfUpd specL L tail2 5 (k + 8) true := by
  have hpush : pushL1 k ((.L1, c) :: rest) = (.L1, c + k) :: rest := by
    cases k <;> rfl
  dsimp only
  rw [hpush, show pushL10s 1 ((.L1, c + k) :: rest) = (.L1, 0) :: pushL0OnL1 (c + k) rest from rfl,
    pushL0One]
  by_cases hlt : c + k < 2
  · have hnc := noCoalesce_pushL0OnL1_lt2 hlt rest
    rw [pushL0OnL1_of_noCoalesce hnc]
    refine ⟨trivial, ?_⟩
    cases k with
    | zero =>
        rw [Nat.add_zero] at hnc ⊢
        have h1 := hu_prepend [(.L0, 0), (.L1, 0)] (hu_pushL0OnL1 c rest)
        refine hu_weaken h1 (Nat.le_refl _) ?_ (fun _ => rfl)
        rw [bitLenL_L0, bitLenL_L1, bitLenL_nil]
    | succ k' =>
        have hc0 : c = 0 ∧ k' = 0 := by omega
        rcases hc0 with ⟨rfl, rfl⟩
        change HalfUpd specL ([] ++ (.L1, 0) :: rest)
          ([(.L0, 0), (.L1, 0), (.L0, 0)] ++ (.L1, 1) :: rest) 5 9 true
        refine hu_weaken
          (hu_caseB_grow specL [] [(.L0, 0), (.L1, 0), (.L0, 0)] .L1 0 1 rest (by decide) (by omega))
          ?_ ?_ (fun hb => nomatch hb)
        · rw [bitLenL_nil]; omega
        · rw [bitLenL_L0, bitLenL_L1, bitLenL_L0, bitLenL_nil]
          change 3 + (1 - 0) * 1 * 1 ≤ 9; omega
  · have hge2 : 2 ≤ c + k := by omega
    have hck_succ : pushL0OnL1 (c + k) rest = (.L0, 0) :: (.L1, (c + k - 2) + 2) :: rest := by
      rcases hck : c + k with _ | _ | m
      · omega
      · omega
      · simp [pushL0OnL1]
    rw [hck_succ]
    cases hd : c + k - 2 with
    | zero =>
        change NoCoalesceTail (pushLW 1 rest) ∧
          HalfUpd specL ([(.L1, c)] ++ rest) (pushLW 1 rest) 5 (k + 8) true
        refine ⟨noCoalesce_pushLW1 rest, ?_⟩
        refine hu_weaken (hu_pop_pushLW1 [(.L1, c)] rest) ?_ (by omega) (fun hb => nomatch hb)
        rw [bitLenL_L1, bitLenL_nil]; omega
    | succ d' =>
        change NoCoalesceTail ((.LW, 0) :: (.L1, d') :: rest) ∧
          HalfUpd specL ([] ++ (.L1, c) :: rest) ([(.LW, 0)] ++ (.L1, d') :: rest) 5 (k + 8) true
        refine ⟨trivial, ?_⟩
        have hd_le : d' ≤ c := by omega
        refine hu_weaken
          (hu_caseB_peel specL [] [(.LW, 0)] .L1 c d' rest (by decide) hd_le)
          ?_ ?_ (fun _ => rfl)
        · rw [bitLenL_nil]; change 0 + (c - d') * 1 * 1 ≤ 5; omega
        · rw [bitLenL_LW, bitLenL_nil]; omega

private lemma hu_pushL10s_pushL1 {k : ℕ} (hk : k ≤ 3) (q c : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpd specL ((.L1, c) :: rest)
      (pushL10s q (pushL1 k ((.L1, c) :: rest))) 5 (2 * q + k + 5) true ∧
    HalfUpd specL ((.L1, c) :: rest)
      (pushL0One (pushL10s q (pushL1 k ((.L1, c) :: rest)))) 5 (2 * q + k + 6) true := by
  have hpush : pushL1 k ((.L1, c) :: rest) = (.L1, c + k) :: rest := by
    cases k <;> rfl
  rcases q with _ | _ | m
  · rw [hpush, pushL10s]
    refine ⟨?_, ?_⟩
    · refine hu_weaken (hu_caseB_grow specL [] [] .L1 c (c + k) rest (by decide) (by omega))
        ?_ ?_ (fun hb => nomatch hb)
      · rw [bitLenL_nil]; omega
      · rw [bitLenL_nil]; change 0 + (c + k - c) * 1 * 1 ≤ 2 * 0 + k + 5; omega
    · cases k with
      | zero =>
          rw [Nat.add_zero]
          exact hu_weaken (hu_pushL0OnL1 c rest) (Nat.le_refl _) (by omega) (fun _ => rfl)
      | succ k' =>
          have h0 : pushL0One ((.L1, c + (k' + 1)) :: rest) =
              [(.L0, 0)] ++ (.L1, c + (k' + 1)) :: rest := by
            rw [show c + (k' + 1) = (c + k') + 1 by omega]; rfl
          rw [h0]
          refine hu_weaken
            (hu_caseB_grow specL [] [(.L0, 0)] .L1 c (c + (k' + 1)) rest (by decide) (by omega))
            ?_ ?_ (fun hb => nomatch hb)
          · rw [bitLenL_nil]; omega
          · rw [bitLenL_L0, bitLenL_nil]
            change 1 + (c + (k' + 1) - c) * 1 * 1 ≤ 2 * 0 + (k' + 1) + 6; omega
  · rcases hu_step2_base (c := c) hk rest with ⟨_, htail2⟩
    refine ⟨?_, ?_⟩
    · rw [hpush, show pushL10s 1 ((.L1, c + k) :: rest) =
          [(.L1, 0)] ++ pushL0One ((.L1, c + k) :: rest) from rfl]
      cases k with
      | zero =>
          rw [Nat.add_zero]
          have h1 := hu_prepend [(.L1, 0)] (hu_pushL0OnL1 c rest)
          refine hu_weaken h1 (Nat.le_refl _) ?_ (fun _ => rfl)
          rw [bitLenL_L1, bitLenL_nil]
      | succ k' =>
          have h0 : pushL0One ((.L1, c + (k' + 1)) :: rest) =
              [(.L0, 0)] ++ (.L1, c + (k' + 1)) :: rest := by
            rw [show c + (k' + 1) = (c + k') + 1 by omega]; rfl
          rw [h0]
          change HalfUpd specL ([] ++ (.L1, c) :: rest)
            ([(.L1, 0), (.L0, 0)] ++ (.L1, c + (k' + 1)) :: rest) 5 (2 * 1 + (k' + 1) + 5) true
          refine hu_weaken
            (hu_caseB_grow specL [] [(.L1, 0), (.L0, 0)] .L1 c (c + (k' + 1)) rest (by decide) (by omega))
            ?_ ?_ (fun hb => nomatch hb)
          · rw [bitLenL_nil]; omega
          · rw [bitLenL_L1, bitLenL_L0, bitLenL_nil]
            change 2 + (c + (k' + 1) - c) * 1 * 1 ≤ 2 * 1 + (k' + 1) + 5; omega
    · exact hu_weaken htail2 (Nat.le_refl _) (by omega) (fun _ => rfl)
  · rcases hu_step2_base (c := c) hk rest with ⟨hnc2, htail2⟩
    have hstep_m :
        pushL10s (m + 2) (pushL1 k ((.L1, c) :: rest)) =
          pushL10s m ((.L1, 0) :: pushL0One (pushL10s 1 (pushL1 k ((.L1, c) :: rest)))) := by
      induction m with
      | zero =>
          rw [hpush]
          rfl
      | succ m' ih =>
          change pushL10One (pushL10s (m' + 2) (pushL1 k ((.L1, c) :: rest))) =
            pushL10One (pushL10s m' ((.L1, 0) :: pushL0One (pushL10s 1 (pushL1 k ((.L1, c) :: rest)))))
          rw [ih]
    rcases pushL10s_of_noCoalesce m hnc2 with ⟨eqA, eqB⟩
    have hbase1 : HalfUpd specL ((.L1, c) :: rest)
        ((.L1, 0) :: pushL0One (pushL10s 1 (pushL1 k ((.L1, c) :: rest)))) 5 (k + 9) true := by
      have hp := hu_prepend [(.L1, 0)] htail2
      refine hu_weaken hp (Nat.le_refl _) ?_ (fun _ => rfl)
      rw [bitLenL_L1, bitLenL_nil]; omega
    refine ⟨?_, ?_⟩
    · rw [hstep_m, eqA]
      refine hu_weaken (hu_prepend (alt10 m) hbase1) (Nat.le_refl _) ?_ (fun _ => rfl)
      rw [bitLenL_alt10]; omega
    · rw [hstep_m, eqB]
      refine hu_weaken (hu_prepend ((.L0, 0) :: alt10 m) hbase1) (Nat.le_refl _) ?_ (fun _ => rfl)
      rw [bitLenL_L0, bitLenL_alt10]; omega

-- `pushRWToL` specs

private lemma headL_pushRWToL (m : StackMode) (k c : ℕ) (rest : List (TokL × ℕ)) :
    headL m (pushRWToL (k + 1) ((.L1, c) :: rest)) = true := by
  cases c <;> cases m <;> rfl

private lemma validL_pushRWToL (k : ℕ) {c : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.L1, c) :: rest) = true) :
    validL (pushRWToL (k + 1) ((.L1, c) :: rest)) = true := by
  have hvr : validL rest = true := validL_tail hv
  rcases Bool.and_eq_true _ _ |>.mp hv with ⟨hwt, _⟩
  cases c with
  | zero =>
      change validL ((.L1, 0) :: pushLW (k + 1) rest) = true
      have hvlw := validL_pushLW (k + 1) hvr
      rcases Bool.and_eq_true _ _ |>.mp hvlw with ⟨hwt_lw, hdfa_lw⟩
      have hstarts_lw : ∃ w r', pushLW (k + 1) rest = (.LW, w) :: r' := by
        cases rest with
        | nil => exact ⟨k, [], rfl⟩
        | cons f r => rcases f with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩
      rcases hstarts_lw with ⟨w, r', hlw_eq⟩
      rw [hlw_eq] at hwt_lw hdfa_lw ⊢
      unfold validL
      rw [Bool.and_eq_true]
      exact ⟨hwt_lw, dfaStL_L1_ne4 0 hdfa_lw⟩
  | succ c' =>
      change validL ((.L1, 0) :: (.LW, k) :: (.L1, c') :: rest) = true
      rcases Bool.and_eq_true _ _ |>.mp hvr with ⟨_, hdfa_r⟩
      have hwt' : validLWT ((.L1, c') :: rest) = true := by
        rw [validLWT_L1_change_d c' (c' + 1) rest]; exact hwt
      have hdfa1 : ((dfaStL ((.L1, c') :: rest)).val != 4) = true := dfaStL_L1_ne4 c' hdfa_r
      have hdfa2 : dfaStL ((.LW, k) :: (.L1, c') :: rest) = ⟨0, by decide⟩ :=
        dfaStL_LW_eq0 k hdfa1
      unfold validL
      rw [Bool.and_eq_true]
      refine ⟨hwt', dfaStL_L1_ne4 0 (by rw [hdfa2]; decide)⟩

private lemma encL_pushRWToL (k c : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL (pushRWToL (k + 1) ((.L1, c) :: rest)) =
      (1 : Fin 2) >>
        ((([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +>
          ((([1] : List (Fin 2)) ^ c) +> encGuardedHalf specL rest)) := by
  cases c with
  | zero =>
      change encGuardedHalf specL ((.L1, 0) :: pushLW (k + 1) rest) = _
      rw [encL_cons_L1, encL_pushLW]; rfl
  | succ c' =>
      change encGuardedHalf specL ((.L1, 0) :: (.LW, k) :: (.L1, c') :: rest) = _
      rw [encL_cons_L1, encL_cons_LW, encL_cons_L1]; rfl

private lemma bitLenL_pushRWToL (k c : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushRWToL (k + 1) ((.L1, c) :: rest)) =
      6 * (k + 1) + guardedStackBitLen specL ((.L1, c) :: rest) := by
  cases c with
  | zero =>
      change guardedStackBitLen specL ((.L1, 0) :: pushLW (k + 1) rest) = _
      rw [bitLenL_L1, bitLenL_pushLW, bitLenL_L1]; omega
  | succ c' =>
      change guardedStackBitLen specL ((.L1, 0) :: (.LW, k) :: (.L1, c') :: rest) = _
      rw [bitLenL_L1, bitLenL_LW, bitLenL_L1, bitLenL_L1]; omega

private lemma hu_pushRWToL (k c : ℕ) (rest : List (TokL × ℕ)) :
    HalfUpd specL ((.L1, c) :: rest) (pushRWToL (k + 1) ((.L1, c) :: rest))
      1 (6 * (k + 1) + 1) true := by
  cases c with
  | zero =>
      change HalfUpd specL ((.L1, 0) :: rest) ((.L1, 0) :: pushLW (k + 1) rest) _ _ true
      have h := hu_cons_same (.L1, 0) (hu_pushLW (k + 1) rest)
      refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
      · change 1 * (1 * 0 + 1) + 0 ≤ 1; omega
      · change 1 * (1 * 0 + 1) + 6 * (k + 1) ≤ 6 * (k + 1) + 1; omega
  | succ c' =>
      change HalfUpd specL ([] ++ (.L1, c' + 1) :: rest)
        ([(.L1, 0), (.LW, k)] ++ (.L1, c') :: rest) _ _ true
      refine hu_weaken
        (hu_caseB_peel specL [] [(.L1, 0), (.LW, k)] .L1 (c' + 1) c' rest (by decide) (by omega))
        ?_ ?_ (fun _ => rfl)
      · rw [bitLenL_nil]; change 0 + (c' + 1 - c') * 1 * 1 ≤ 1; omega
      · rw [bitLenL_L1, bitLenL_LW, bitLenL_nil]; omega

-- ============================================================================
-- Smart Constructor Lemmas on `R` (`pushR1`, `pushRW`, `pushR0`, `dropZeroPushR1One`)
-- ============================================================================

private lemma validR_R1_change_d (d₁ d₂ : ℕ) (rest : List (TokR × ℕ)) :
    validR ((.R1, d₁) :: rest) = validR ((.R1, d₂) :: rest) := by
  cases rest with
  | nil => rfl
  | cons f r => rcases f with ⟨t, _⟩; cases t <;> rfl

private lemma validR_RW_change_d (d₁ d₂ : ℕ) (rest : List (TokR × ℕ)) :
    validR ((.RW, d₁) :: rest) = validR ((.RW, d₂) :: rest) := by
  cases rest with
  | nil => rfl
  | cons f r => rcases f with ⟨t, _⟩; cases t <;> rfl

private lemma validR_pushR1 (k : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushR1 k xs) = true := by
  cases k with
  | zero => exact hv
  | succ k' =>
      cases xs with
      | nil => rfl
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => exact hv
          | RW => exact hv
          | R1 => rw [pushR1, ← validR_R1_change_d d (d + k' + 1) r]; exact hv

private lemma encR_pushR1 (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR1 k xs) =
      (([1] : List (Fin 2)) ^ k) +> encGuardedHalf specR xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases xs with
      | nil => dsimp only [pushR1]; rw [encR_cons_R1]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => dsimp only [pushR1]; rw [encR_cons_R1]
          | RW => dsimp only [pushR1]; rw [encR_cons_R1]
          | R1 =>
              dsimp only [pushR1]
              rw [encR_cons_R1, encR_cons_R1,
                show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, lb_pow_add]

private lemma bitLenR_pushR1 (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR1 k xs) = k + guardedStackBitLen specR xs := by
  cases k with
  | zero => simp [pushR1]
  | succ k' =>
      cases xs with
      | nil => simp [pushR1, bitLenR_R1]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => simp [pushR1, bitLenR_R1]
          | RW => simp [pushR1, bitLenR_R1]
          | R1 => rw [pushR1, bitLenR_R1, bitLenR_R1]; omega

private lemma hu_pushR1 (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpd specR xs (pushR1 k xs) 0 k false := by
  cases k with
  | zero => exact hu_id specR xs
  | succ k' =>
      cases xs with
      | nil =>
          simpa [pushR1, bitLenR_R1, bitLenR_nil] using hu_caseA specR [] [(.R1, k')] []
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              simpa [pushR1, bitLenR_R1, bitLenR_nil] using
                hu_caseA specR [] [(.R1, k')] ((.R0, d) :: r)
          | RW =>
              simpa [pushR1, bitLenR_R1, bitLenR_nil] using
                hu_caseA specR [] [(.R1, k')] ((.RW, d) :: r)
          | R1 =>
              have h := hu_caseB_grow specR [] [] .R1 d (d + k' + 1) r (by decide) (by omega)
              refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
              change 0 + (d + k' + 1 - d) * 1 * 1 ≤ k' + 1; omega

private lemma validR_pushRW (k : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushRW k xs) = true := by
  cases k with
  | zero => exact hv
  | succ k' =>
      cases xs with
      | nil => rfl
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => exact hv
          | R1 => exact hv
          | RW => rw [pushRW, ← validR_RW_change_d d (d + k' + 1) r]; exact hv

private lemma pushRW_starts_RW (k : ℕ) (xs : List (TokR × ℕ)) :
    ∃ w r, pushRW (k + 1) xs = (.RW, w) :: r := by
  cases xs with
  | nil => exact ⟨k, [], rfl⟩
  | cons f r => rcases f with ⟨t, d⟩; cases t <;> exact ⟨_, _, rfl⟩

private lemma encR_pushRW (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRW k xs) =
      (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> encGuardedHalf specR xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases xs with
      | nil => dsimp only [pushRW]; rw [encR_cons_RW]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => dsimp only [pushRW]; rw [encR_cons_RW]
          | R1 => dsimp only [pushRW]; rw [encR_cons_RW]
          | RW =>
              dsimp only [pushRW]
              rw [encR_cons_RW, encR_cons_RW,
                show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, lb_pow_add]

private lemma bitLenR_pushRW (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushRW k xs) = 6 * k + guardedStackBitLen specR xs := by
  cases k with
  | zero => simp [pushRW]
  | succ k' =>
      cases xs with
      | nil => dsimp only [pushRW]; rw [bitLenR_RW, bitLenR_nil]
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => dsimp only [pushRW]; rw [bitLenR_RW]
          | R1 => dsimp only [pushRW]; rw [bitLenR_RW]
          | RW => dsimp only [pushRW]; rw [bitLenR_RW, bitLenR_RW]; omega

private lemma hu_pushRW (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpd specR xs (pushRW k xs) 0 (6 * k) false := by
  cases k with
  | zero => exact hu_id specR xs
  | succ k' =>
      cases xs with
      | nil =>
          have h := hu_caseA specR [] [(.RW, k')] []
          refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
          rw [bitLenR_RW, bitLenR_nil]; omega
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              have h := hu_caseA specR [] [(.RW, k')] ((.R0, d) :: r)
              refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
              rw [bitLenR_RW, bitLenR_nil]; omega
          | R1 =>
              have h := hu_caseA specR [] [(.RW, k')] ((.R1, d) :: r)
              refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
              rw [bitLenR_RW, bitLenR_nil]; omega
          | RW =>
              have h := hu_caseB_grow specR [] [] .RW d (d + k' + 1) r (by decide) (by omega)
              refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
              change 0 + (d + k' + 1 - d) * 1 * 6 ≤ 6 * (k' + 1); omega

private lemma hu_pop_pushRW1 (u : List (TokR × ℕ)) (r : List (TokR × ℕ)) :
    HalfUpd specR (u ++ r) (pushRW 1 r)
      (guardedStackBitLen specR u) 6 false := by
  cases r with
  | nil =>
      have h := hu_caseA specR u [(.RW, 0)] []
      refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
      rw [bitLenR_RW, bitLenR_nil]
  | cons f r' =>
      rcases f with ⟨t, w⟩
      cases t with
      | R0 =>
          have h := hu_caseA specR u [(.RW, 0)] ((.R0, w) :: r')
          refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
          rw [bitLenR_RW, bitLenR_nil]
      | R1 =>
          have h := hu_caseA specR u [(.RW, 0)] ((.R1, w) :: r')
          refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
          rw [bitLenR_RW, bitLenR_nil]
      | RW =>
          have h := hu_caseB_grow specR u [] .RW w (w + 1) r' (by decide) (by omega)
          refine hu_weaken h (Nat.le_refl _) ?_ (fun hb => nomatch hb)
          rw [bitLenR_nil]; change 0 + (w + 1 - w) * 1 * 6 ≤ 6; omega

-- `pushR0` specs

private lemma validR_pushR0 (k : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushR0 k xs) = true := by
  cases k with
  | zero => exact hv
  | succ k' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => exact validR_R0_change_d hv
          | RW => exact hv
          | R1 =>
              rcases d with _ | _ | _ | _ | rem1
              · exact hv
              · exact hv
              · exact hv
              · exact hv
              · have hvr : validR rest = true := validR_tail hv
                cases rem1 with
                | zero =>
                    have hvmid : validR (pushRW 1 rest) = true := validR_pushRW 1 hvr
                    rcases pushRW_starts_RW 0 rest with ⟨w, r', heq⟩
                    cases k' with
                    | zero => exact hvmid
                    | succ k'' =>
                        change validR ((.R0, k'') :: pushRW 1 rest) = true
                        rw [heq] at hvmid ⊢; exact hvmid
                | succ r' =>
                    have hvmid : validR ((.RW, 0) :: (.R1, r') :: rest) = true := by
                      change validR ((.R1, r') :: rest) = true
                      rw [validR_R1_change_d r' (r' + 5) rest]; exact hv
                    cases k' with
                    | zero => exact hvmid
                    | succ k'' => exact hvmid

private lemma encR_pushR0 (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR0 k xs) =
      (([0] : List (Fin 2)) ^ k) +> encGuardedHalf specR xs := by
  cases k with
  | zero => rfl
  | succ k' =>
      cases xs with
      | nil =>
          change default = _
          rw [encR_nil, lb_pow_0_default]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              dsimp only [pushR0]
              rw [encR_cons_R0, encR_cons_R0,
                show d + k' + 1 + 1 = (k' + 1) + (d + 1) by omega, lb_pow_add]
          | RW => dsimp only [pushR0]; rw [encR_cons_R0]
          | R1 =>
              rcases d with _ | _ | _ | _ | rem1
              · dsimp only [pushR0]; rw [encR_cons_R0]
              · dsimp only [pushR0]; rw [encR_cons_R0]
              · dsimp only [pushR0]; rw [encR_cons_R0]
              · dsimp only [pushR0]; rw [encR_cons_R0]
              · cases rem1 with
                | zero =>
                    cases k' with
                    | zero =>
                        change encGuardedHalf specR (pushRW 1 rest) = _
                        rw [encR_pushRW, encR_cons_R1]; rfl
                    | succ k'' =>
                        change encGuardedHalf specR ((.R0, k'') :: pushRW 1 rest) = _
                        rw [encR_cons_R0, encR_pushRW, encR_cons_R1,
                          show k'' + 2 = (k'' + 1) + 1 by omega, lb_pow_add [0] (k'' + 1) 1]
                        rfl
                | succ r' =>
                    cases k' with
                    | zero =>
                        change encGuardedHalf specR ((.RW, 0) :: (.R1, r') :: rest) = _
                        rw [encR_cons_RW, encR_cons_R1, encR_cons_R1]; rfl
                    | succ k'' =>
                        change encGuardedHalf specR ((.R0, k'') :: (.RW, 0) :: (.R1, r') :: rest) = _
                        rw [encR_cons_R0, encR_cons_RW, encR_cons_R1, encR_cons_R1,
                          show k'' + 2 = (k'' + 1) + 1 by omega, lb_pow_add [0] (k'' + 1) 1]
                        rfl

private lemma bitLenR_pushR0_ne (k : ℕ) {xs : List (TokR × ℕ)} (hne : xs ≠ []) :
    guardedStackBitLen specR (pushR0 k xs) = k + guardedStackBitLen specR xs := by
  cases k with
  | zero => rw [pushR0, Nat.zero_add]
  | succ k' =>
      cases xs with
      | nil => exact absurd rfl hne
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 => dsimp only [pushR0]; rw [bitLenR_R0, bitLenR_R0]; omega
          | RW => dsimp only [pushR0]; rw [bitLenR_R0]
          | R1 =>
              rcases d with _ | _ | _ | _ | rem1
              · dsimp only [pushR0]; rw [bitLenR_R0]
              · dsimp only [pushR0]; rw [bitLenR_R0]
              · dsimp only [pushR0]; rw [bitLenR_R0]
              · dsimp only [pushR0]; rw [bitLenR_R0]
              · cases rem1 with
                | zero =>
                    cases k' with
                    | zero =>
                        change guardedStackBitLen specR (pushRW 1 rest) = _
                        rw [bitLenR_pushRW, bitLenR_R1]; omega
                    | succ k'' =>
                        change guardedStackBitLen specR ((.R0, k'') :: pushRW 1 rest) = _
                        rw [bitLenR_R0, bitLenR_pushRW, bitLenR_R1]; omega
                | succ r' =>
                    cases k' with
                    | zero =>
                        change guardedStackBitLen specR ((.RW, 0) :: (.R1, r') :: rest) = _
                        rw [bitLenR_RW, bitLenR_R1, bitLenR_R1]; omega
                    | succ k'' =>
                        change guardedStackBitLen specR ((.R0, k'') :: (.RW, 0) :: (.R1, r') :: rest) = _
                        rw [bitLenR_R0, bitLenR_RW, bitLenR_R1, bitLenR_R1]; omega

private lemma hu_pushR0 (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpd specR xs (pushR0 k xs) 5 (k + 5) true := by
  cases k with
  | zero => exact hu_weaken (hu_id specR xs) (by omega) (by omega) (fun hb => nomatch hb)
  | succ k' =>
      cases xs with
      | nil => exact hu_weaken (hu_id specR []) (by omega) (by omega) (fun hb => nomatch hb)
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              have h := hu_caseB_grow specR [] [] .R0 d (d + k' + 1) rest (by decide) (by omega)
              refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
              · rw [bitLenR_nil]; omega
              · rw [bitLenR_nil]; change 0 + (d + k' + 1 - d) * 1 * 1 ≤ k' + 1 + 5; omega
          | RW =>
              have h := hu_caseA specR [] [(.R0, k')] ((.RW, d) :: rest)
              refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
              · rw [bitLenR_nil]; omega
              · rw [bitLenR_R0, bitLenR_nil]; omega
          | R1 =>
              rcases d with _ | _ | _ | _ | rem1
              · have h := hu_caseA specR [] [(.R0, k')] ((.R1, 0) :: rest)
                refine hu_weaken h (by rw [bitLenR_nil]; omega) (by rw [bitLenR_R0, bitLenR_nil]; omega) (fun hb => nomatch hb)
              · have h := hu_caseA specR [] [(.R0, k')] ((.R1, 1) :: rest)
                refine hu_weaken h (by rw [bitLenR_nil]; omega) (by rw [bitLenR_R0, bitLenR_nil]; omega) (fun hb => nomatch hb)
              · have h := hu_caseA specR [] [(.R0, k')] ((.R1, 2) :: rest)
                refine hu_weaken h (by rw [bitLenR_nil]; omega) (by rw [bitLenR_R0, bitLenR_nil]; omega) (fun hb => nomatch hb)
              · have h := hu_caseA specR [] [(.R0, k')] ((.R1, 3) :: rest)
                refine hu_weaken h (by rw [bitLenR_nil]; omega) (by rw [bitLenR_R0, bitLenR_nil]; omega) (fun hb => nomatch hb)
              · cases rem1 with
                | zero =>
                    have hmid : HalfUpd specR ((.R1, 4) :: rest) (pushRW 1 rest) 5 6 false := by
                      refine hu_weaken (hu_pop_pushRW1 [(.R1, 4)] rest) ?_ (Nat.le_refl _) (fun hb => nomatch hb)
                      rw [bitLenR_R1, bitLenR_nil]
                    cases k' with
                    | zero => exact hu_weaken hmid (Nat.le_refl _) (Nat.le_refl _) (fun hb => nomatch hb)
                    | succ k'' =>
                        have hp := hu_prepend [(.R0, k'')] hmid
                        refine hu_weaken hp (Nat.le_refl _) ?_ (fun hb => nomatch hb)
                        rw [bitLenR_R0, bitLenR_nil]
                | succ r' =>
                    have hmid : HalfUpd specR ((.R1, r' + 5) :: rest) ((.RW, 0) :: (.R1, r') :: rest) 5 6 true := by
                      refine hu_weaken
                        (hu_caseB_peel specR [] [(.RW, 0)] .R1 (r' + 5) r' rest (by decide) (by omega))
                        ?_ ?_ (fun _ => rfl)
                      · rw [bitLenR_nil]; change 0 + (r' + 5 - r') * 1 * 1 ≤ 5; omega
                      · rw [bitLenR_RW, bitLenR_nil]
                    cases k' with
                    | zero => exact hmid
                    | succ k'' =>
                        have hp := hu_prepend [(.R0, k'')] hmid
                        refine hu_weaken hp (Nat.le_refl _) ?_ (fun _ => rfl)
                        rw [bitLenR_R0, bitLenR_nil]

-- `dropZeroPushR1One` unified spec

private lemma spec_dropZeroPushR1One {restR : List (TokR × ℕ)}
    (hv : validR restR = true) (hno : ∀ c r, restR ≠ (.R1, c) :: r) :
    ∃ tail_r : ListBlank (Fin 2),
      encGuardedHalf specR restR = (0 : Fin 2) >> tail_r ∧
      encGuardedHalf specR (dropZeroPushR1One restR) = (1 : Fin 2) >> tail_r ∧
      validR (dropZeroPushR1One restR) = true ∧
      guardedStackBitLen specR restR ≤ guardedStackBitLen specR (dropZeroPushR1One restR) ∧
      HalfUpd specR restR (dropZeroPushR1One restR) 6 6 true := by
  cases restR with
  | nil =>
      refine ⟨default, zero_cons_default.symm, rfl, rfl, by decide, ?_⟩
      have h := hu_caseA specR [] [(.R1, 0)] []
      refine hu_weaken h ?_ ?_ (fun hb => nomatch hb)
      · rw [bitLenR_nil]; omega
      · rw [bitLenR_R1, bitLenR_nil]; omega
  | cons f r2 =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact absurd rfl (hno d r2)
      | R0 =>
          have hvr2 : validR r2 = true := validR_tail hv
          cases d with
          | zero =>
              refine ⟨encGuardedHalf specR r2, ?_, ?_, validR_pushR1 1 hvr2, ?_, ?_⟩
              · rw [encR_cons_R0]; rfl
              · change encGuardedHalf specR (pushR1 1 r2) = _; rw [encR_pushR1]; rfl
              · change guardedStackBitLen specR ((.R0, 0) :: r2) ≤ guardedStackBitLen specR (pushR1 1 r2)
                rw [bitLenR_R0, bitLenR_pushR1]
              · change HalfUpd specR ((.R0, 0) :: r2) (pushR1 1 r2) 6 6 true
                cases r2 with
                | nil =>
                    have h := hu_caseA specR [(.R0, 0)] [(.R1, 0)] []
                    exact hu_weaken h (by rw [bitLenR_R0, bitLenR_nil]; omega)
                      (by rw [bitLenR_R1, bitLenR_nil]; omega) (fun hb => nomatch hb)
                | cons f3 r3 =>
                    rcases f3 with ⟨t3, c⟩
                    cases t3 with
                    | R0 => nomatch hv
                    | RW =>
                        have h := hu_caseA specR [(.R0, 0)] [(.R1, 0)] ((.RW, c) :: r3)
                        exact hu_weaken h (by rw [bitLenR_R0, bitLenR_nil]; omega)
                          (by rw [bitLenR_R1, bitLenR_nil]; omega) (fun hb => nomatch hb)
                    | R1 =>
                        have h := hu_caseB_grow specR [(.R0, 0)] [] .R1 c (c + 1) r3 (by decide) (by omega)
                        refine hu_weaken h (by rw [bitLenR_R0, bitLenR_nil]; omega) ?_ (fun hb => nomatch hb)
                        rw [bitLenR_nil]; change 0 + (c + 1 - c) * 1 * 1 ≤ 6; omega
          | succ d' =>
              have hvd' : validR ((.R0, d') :: r2) = true := validR_R0_change_d hv
              refine ⟨encGuardedHalf specR ((.R0, d') :: r2), ?_, ?_, hvd', ?_, ?_⟩
              · rw [encR_cons_R0, encR_cons_R0]; rfl
              · change encGuardedHalf specR ((.R1, 0) :: (.R0, d') :: r2) = _
                rw [encR_cons_R1]; rfl
              · change guardedStackBitLen specR ((.R0, d' + 1) :: r2) ≤
                  guardedStackBitLen specR ((.R1, 0) :: (.R0, d') :: r2)
                rw [bitLenR_R0, bitLenR_R1, bitLenR_R0]; omega
              · change HalfUpd specR ([] ++ (.R0, d' + 1) :: r2) ([(.R1, 0)] ++ (.R0, d') :: r2) 6 6 true
                refine hu_weaken
                  (hu_caseB_peel specR [] [(.R1, 0)] .R0 (d' + 1) d' r2 (by decide) (by omega))
                  ?_ ?_ (fun _ => rfl)
                · rw [bitLenR_nil]; change 0 + (d' + 1 - d') * 1 * 1 ≤ 6; omega
                · rw [bitLenR_R1, bitLenR_nil]; omega
      | RW =>
          have hvr2 : validR r2 = true := validR_tail hv
          cases d with
          | zero =>
              refine ⟨(([1] : List (Fin 2)) ^ 5) +> encGuardedHalf specR r2, ?_, ?_,
                validR_pushR1 6 hvr2, ?_, ?_⟩
              · rw [encR_cons_RW]; rfl
              · change encGuardedHalf specR (pushR1 6 r2) = _; rw [encR_pushR1]; rfl
              · change guardedStackBitLen specR ((.RW, 0) :: r2) ≤ guardedStackBitLen specR (pushR1 6 r2)
                rw [bitLenR_RW, bitLenR_pushR1]
              · change HalfUpd specR ((.RW, 0) :: r2) (pushR1 6 r2) 6 6 true
                cases r2 with
                | nil =>
                    have h := hu_caseA specR [(.RW, 0)] [(.R1, 5)] []
                    exact hu_weaken h (by rw [bitLenR_RW, bitLenR_nil])
                      (by rw [bitLenR_R1, bitLenR_nil]) (fun hb => nomatch hb)
                | cons f3 r3 =>
                    rcases f3 with ⟨t3, c⟩
                    cases t3 with
                    | RW => nomatch hv
                    | R0 =>
                        have h := hu_caseA specR [(.RW, 0)] [(.R1, 5)] ((.R0, c) :: r3)
                        exact hu_weaken h (by rw [bitLenR_RW, bitLenR_nil])
                          (by rw [bitLenR_R1, bitLenR_nil]) (fun hb => nomatch hb)
                    | R1 =>
                        have h := hu_caseB_grow specR [(.RW, 0)] [] .R1 c (c + 6) r3 (by decide) (by omega)
                        refine hu_weaken h (by rw [bitLenR_RW, bitLenR_nil]) ?_ (fun hb => nomatch hb)
                        rw [bitLenR_nil]; change 0 + (c + 6 - c) * 1 * 1 ≤ 6; omega
          | succ d' =>
              have hvd' : validR ((.RW, d') :: r2) = true := by
                rw [validR_RW_change_d d' (d' + 1) r2]; exact hv
              refine ⟨(([1] : List (Fin 2)) ^ 5) +> encGuardedHalf specR ((.RW, d') :: r2),
                ?_, ?_, hvd', ?_, ?_⟩
              · rw [encR_cons_RW, encR_cons_RW]; rfl
              · change encGuardedHalf specR ((.R1, 5) :: (.RW, d') :: r2) = _
                rw [encR_cons_R1]; rfl
              · change guardedStackBitLen specR ((.RW, d' + 1) :: r2) ≤
                  guardedStackBitLen specR ((.R1, 5) :: (.RW, d') :: r2)
                rw [bitLenR_RW, bitLenR_R1, bitLenR_RW]; omega
              · change HalfUpd specR ([] ++ (.RW, d' + 1) :: r2) ([(.R1, 5)] ++ (.RW, d') :: r2) 6 6 true
                refine hu_weaken
                  (hu_caseB_peel specR [] [(.R1, 5)] .RW (d' + 1) d' r2 (by decide) (by omega))
                  ?_ ?_ (fun _ => rfl)
                · rw [bitLenR_nil]; change 0 + (d' + 1 - d') * 1 * 6 ≤ 6; omega
                · rw [bitLenR_R1, bitLenR_nil]

-- ============================================================================
-- Section 6b (Part 1): Raw-TM Combinators, Sweeps, & Modes `mAL`, `mEL`, `mFR`
-- ============================================================================

private lemma ms_zero (c : Cfg (Fin 2) (Fin 6)) : (c [target_tm]⊢^{0} c) := rfl

private lemma ms_succ_of_step {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : step target_tm c₁ = some c₂)
    (n : ℕ) : multiStep target_tm c₁ (n + 1) = multiStep target_tm c₂ n := by
  change (Option.bind · (step target_tm))^[n] (step target_tm c₁) = _
  rw [h]; rfl

private lemma ms_step {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ}
    (h1 : step target_tm c₁ = some c₂) (hn : c₂ [target_tm]⊢^{n} c₃) :
    (c₁ [target_tm]⊢^{n + 1} c₃) := by
  rw [ms_succ_of_step h1]; exact hn

private lemma iter_bind_none : ∀ m : ℕ,
    (Option.bind · (step target_tm))^[m] (none : Option (Cfg (Fin 2) (Fin 6))) = none
  | 0 => rfl
  | m + 1 => iter_bind_none m

private lemma ms_trans : ∀ {m n : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)},
    (c₁ [target_tm]⊢^{m} c₂) → (c₂ [target_tm]⊢^{n} c₃) → (c₁ [target_tm]⊢^{m + n} c₃)
  | 0, _, _, _, _, hm, hn => by
      have heq := Option.some.inj hm.symm
      subst heq; simpa [Nat.zero_add] using hn
  | m + 1, _, c₁, c₂, _, hm, hn => by
      change (Option.bind · (step target_tm))^[m] (step target_tm c₁) = some c₂ at hm
      cases hs : step target_tm c₁ with
      | none => rw [hs, iter_bind_none] at hm; nomatch hm
      | some c' =>
          rw [hs] at hm
          rw [Nat.succ_add]
          exact ms_step hs (ms_trans hm hn)

private lemma gsFinal_step {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {n : ℕ} {d : Dir}
    (hn : 1 ≤ n) (h1 : step target_tm c₁ = some c₂)
    (hf : GSFinalStepDir target_tm c₂ n d) :
    GSFinalStepDir target_tm c₁ (n + 1) d := by
  rcases hf with ⟨c_prev, hprev, hdir⟩
  refine ⟨c_prev, ?_, hdir⟩
  rw [show n + 1 - 1 = (n - 1) + 1 by omega, ms_succ_of_step h1]
  exact hprev

def StepsDir (n : ℕ) (d : Dir) (c₁ c₂ : Cfg (Fin 2) (Fin 6)) : Prop :=
  1 ≤ n ∧ (c₁ [target_tm]⊢^{n} c₂) ∧ GSFinalStepDir target_tm c₁ n d

private lemma sd_one {c₁ c₂ : Cfg (Fin 2) (Fin 6)} {d : Dir}
    (h : step target_tm c₁ = some c₂ ∧ gsStepMoveDir target_tm c₁ = some d) :
    StepsDir 1 d c₁ c₂ :=
  ⟨Nat.le_refl 1, ms_step h.1 rfl, ⟨c₁, rfl, h.2⟩⟩

private lemma sd_step {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} {n : ℕ} {d d' : Dir}
    (h : step target_tm c₁ = some c₂ ∧ gsStepMoveDir target_tm c₁ = some d')
    (hrest : StepsDir n d c₂ c₃) :
    StepsDir (n + 1) d c₁ c₃ := by
  rcases hrest with ⟨hn, hms, hfin⟩
  exact ⟨by omega, ms_step h.1 hms, gsFinal_step hn h.1 hfin⟩

private lemma sd_prepend : ∀ {m n : ℕ} {d : Dir} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)},
    (c₁ [target_tm]⊢^{m} c₂) → StepsDir n d c₂ c₃ → StepsDir (m + n) d c₁ c₃
  | 0, _, _, _, _, _, hm, hsd => by
      have heq := Option.some.inj hm.symm
      subst heq
      simpa [Nat.zero_add] using hsd
  | m + 1, _, _, c₁, c₂, _, hm, hsd => by
      change (Option.bind · (step target_tm))^[m] (step target_tm c₁) = some c₂ at hm
      cases hs : step target_tm c₁ with
      | none => rw [hs, iter_bind_none] at hm; nomatch hm
      | some c' =>
          rw [hs] at hm
          have ih := sd_prepend hm hsd
          rw [Nat.succ_add]
          rcases ih with ⟨hn, hms, hfin⟩
          exact ⟨by omega, ms_step hs hms, gsFinal_step hn hs hfin⟩

-- Symbolic 1-step lemmas for all 11 active transitions of `target_tm`

private lemma step_LL {q q' : Fin 6} {b w : Fin 2}
    (h : target_tm q b = some (some q', Stmt.write w Dir.left))
    (l r : ListBlank (Fin 2)) :
    step target_tm ((b >> l) <{{q}} r) = some (l <{{q'}} (w >> r)) ∧
    gsStepMoveDir target_tm ((b >> l) <{{q}} r) = some Dir.left := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons, step, gsStepMoveDir, h]
  exact ⟨rfl, rfl⟩

private lemma step_LR {q q' : Fin 6} {b w : Fin 2}
    (h : target_tm q b = some (some q', Stmt.write w Dir.right))
    (l r : ListBlank (Fin 2)) :
    step target_tm ((b >> l) <{{q}} r) = some ((w >> l) {{q'}}> r) ∧
    gsStepMoveDir target_tm ((b >> l) <{{q}} r) = some Dir.right := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons, step, gsStepMoveDir, h]
  exact ⟨rfl, rfl⟩

private lemma step_RL {q q' : Fin 6} {b w : Fin 2}
    (h : target_tm q b = some (some q', Stmt.write w Dir.left))
    (l r : ListBlank (Fin 2)) :
    step target_tm (l {{q}}> (b >> r)) = some (l <{{q'}} (w >> r)) ∧
    gsStepMoveDir target_tm (l {{q}}> (b >> r)) = some Dir.left := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons, step, gsStepMoveDir, h]
  exact ⟨rfl, rfl⟩

private lemma step_RR {q q' : Fin 6} {b w : Fin 2}
    (h : target_tm q b = some (some q', Stmt.write w Dir.right))
    (l r : ListBlank (Fin 2)) :
    step target_tm (l {{q}}> (b >> r)) = some ((w >> l) {{q'}}> r) ∧
    gsStepMoveDir target_tm (l {{q}}> (b >> r)) = some Dir.right := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons, step, gsStepMoveDir, h]
  exact ⟨rfl, rfl⟩

private theorem sA0L (l r : ListBlank (Fin 2)) :
    step target_tm (((0 : Fin 2) >> l) <{{0}} r) = some (((1 : Fin 2) >> l) {{1}}> r) ∧
    gsStepMoveDir target_tm (((0 : Fin 2) >> l) <{{0}} r) = some Dir.right :=
  step_LR (q := 0) (b := 0) rfl l r
private theorem sA0R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{0}}> ((0 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{1}}> r) ∧
    gsStepMoveDir target_tm (l {{0}}> ((0 : Fin 2) >> r)) = some Dir.right :=
  step_RR (q := 0) (b := 0) rfl l r
private theorem sA1L (l r : ListBlank (Fin 2)) :
    step target_tm (((1 : Fin 2) >> l) <{{0}} r) = some (l <{{0}} ((1 : Fin 2) >> r)) ∧
    gsStepMoveDir target_tm (((1 : Fin 2) >> l) <{{0}} r) = some Dir.left :=
  step_LL (q := 0) (b := 1) rfl l r
private theorem sA1R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{0}}> ((1 : Fin 2) >> r)) = some (l <{{0}} ((1 : Fin 2) >> r)) ∧
    gsStepMoveDir target_tm (l {{0}}> ((1 : Fin 2) >> r)) = some Dir.left :=
  step_RL (q := 0) (b := 1) rfl l r
private theorem sB0R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{1}}> ((0 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{2}}> r) ∧
    gsStepMoveDir target_tm (l {{1}}> ((0 : Fin 2) >> r)) = some Dir.right :=
  step_RR (q := 1) (b := 0) rfl l r
private theorem sB1R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{1}}> ((1 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{4}}> r) ∧
    gsStepMoveDir target_tm (l {{1}}> ((1 : Fin 2) >> r)) = some Dir.right :=
  step_RR (q := 1) (b := 1) rfl l r
private theorem sC0R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{2}}> ((0 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{3}}> r) ∧
    gsStepMoveDir target_tm (l {{2}}> ((0 : Fin 2) >> r)) = some Dir.right :=
  step_RR (q := 2) (b := 0) rfl l r
private theorem sC1R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{2}}> ((1 : Fin 2) >> r)) = some (((0 : Fin 2) >> l) {{3}}> r) ∧
    gsStepMoveDir target_tm (l {{2}}> ((1 : Fin 2) >> r)) = some Dir.right :=
  step_RR (q := 2) (b := 1) rfl l r
private theorem sD0R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{3}}> ((0 : Fin 2) >> r)) = some (l <{{0}} ((1 : Fin 2) >> r)) ∧
    gsStepMoveDir target_tm (l {{3}}> ((0 : Fin 2) >> r)) = some Dir.left :=
  step_RL (q := 3) (b := 0) rfl l r
private theorem sD1R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{3}}> ((1 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{2}}> r) ∧
    gsStepMoveDir target_tm (l {{3}}> ((1 : Fin 2) >> r)) = some Dir.right :=
  step_RR (q := 3) (b := 1) rfl l r
private theorem sE0L (l r : ListBlank (Fin 2)) :
    step target_tm (((0 : Fin 2) >> l) <{{4}} r) = some (((1 : Fin 2) >> l) {{5}}> r) ∧
    gsStepMoveDir target_tm (((0 : Fin 2) >> l) <{{4}} r) = some Dir.right :=
  step_LR (q := 4) (b := 0) rfl l r
private theorem sE0R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{4}}> ((0 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{5}}> r) ∧
    gsStepMoveDir target_tm (l {{4}}> ((0 : Fin 2) >> r)) = some Dir.right :=
  step_RR (q := 4) (b := 0) rfl l r
private theorem sE1L (l r : ListBlank (Fin 2)) :
    step target_tm (((1 : Fin 2) >> l) <{{4}} r) = some (l <{{4}} ((0 : Fin 2) >> r)) ∧
    gsStepMoveDir target_tm (((1 : Fin 2) >> l) <{{4}} r) = some Dir.left :=
  step_LL (q := 4) (b := 1) rfl l r
private theorem sE1R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{4}}> ((1 : Fin 2) >> r)) = some (l <{{4}} ((0 : Fin 2) >> r)) ∧
    gsStepMoveDir target_tm (l {{4}}> ((1 : Fin 2) >> r)) = some Dir.left :=
  step_RL (q := 4) (b := 1) rfl l r
private theorem sF0R (l r : ListBlank (Fin 2)) :
    step target_tm (l {{5}}> ((0 : Fin 2) >> r)) = some (((1 : Fin 2) >> l) {{0}}> r) ∧
    gsStepMoveDir target_tm (l {{5}}> ((0 : Fin 2) >> r)) = some Dir.right :=
  step_RR (q := 5) (b := 0) rfl l r

-- 5 Inductive Raw-TM Sweeps

lemma sweep_A_1s : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
    StepsDir (k + 1) Dir.left
      (((([1] : List (Fin 2)) ^ (k + 1)) +> l) <{{0}} r)
      (l <{{0}} ((([1] : List (Fin 2)) ^ (k + 1)) +> r))
  | 0, l, r => sd_one (sA1L l r)
  | k + 1, l, r => by
      rw [lb_pow_1_succ (k + 1) l]
      have ih := sweep_A_1s k l ((1 : Fin 2) >> r)
      have heq : ((([1] : List (Fin 2)) ^ (k + 1)) +> ((1 : Fin 2) >> r)) =
          ((([1] : List (Fin 2)) ^ (k + 1 + 1)) +> r) := by
        rw [lb_pow_add [1] (k + 1) 1 r]; rfl
      rw [heq] at ih
      exact sd_step (sA1L _ _) ih

lemma sweep_E_1s : ∀ (k : ℕ) (l r : ListBlank (Fin 2)),
    StepsDir (k + 1) Dir.left
      (((([1] : List (Fin 2)) ^ (k + 1)) +> l) <{{4}} r)
      (l <{{4}} ((([0] : List (Fin 2)) ^ (k + 1)) +> r))
  | 0, l, r => sd_one (sE1L l r)
  | k + 1, l, r => by
      rw [lb_pow_1_succ (k + 1) l]
      have ih := sweep_E_1s k l ((0 : Fin 2) >> r)
      have heq : ((([0] : List (Fin 2)) ^ (k + 1)) +> ((0 : Fin 2) >> r)) =
          ((([0] : List (Fin 2)) ^ (k + 1 + 1)) +> r) := by
        rw [lb_pow_add [0] (k + 1) 1 r]; rfl
      rw [heq] at ih
      exact sd_step (sE1L _ _) ih

private lemma sweep_E_LW_one (l r : ListBlank (Fin 2)) :
    StepsDir 20 Dir.left
      ((([0, 1, 0, 1, 1, 1] : List (Fin 2)) +> l) <{{4}}
        (([0, 0, 0, 0, 0] : List (Fin 2)) +> r))
      (l <{{4}}
        (([0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1] : List (Fin 2)) +> r)) :=
  sd_step (sE0L _ _) <|
  sd_step (sF0R _ _) <|
  sd_step (sA0R _ _) <|
  sd_step (sB0R _ _) <|
  sd_step (sC0R _ _) <|
  sd_step (sD0R _ _) <|
  sd_step (sA1L _ _) <|
  sd_step (sA1L _ _) <|
  sd_step (sA1L _ _) <|
  sd_step (sA1L _ _) <|
  sd_step (sA1L _ _) <|
  sd_step (sA1L _ _) <|
  sd_step (sA0L _ _) <|
  sd_step (sB1R _ _) <|
  sd_step (sE1R _ _) <|
  sd_step (sE1L _ _) <|
  sd_step (sE1L _ _) <|
  sd_step (sE1L _ _) <|
  sd_step (sE1L _ _) <|
  sd_one (sE1L _ _)

lemma sweep_E_LW : ∀ (d : ℕ) (l r : ListBlank (Fin 2)),
    StepsDir (20 * (d + 1)) Dir.left
      (((([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> l) <{{4}}
        ((([0] : List (Fin 2)) ^ 5) +> r))
      (l <{{4}}
        ((([0] : List (Fin 2)) ^ 5) +> ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> r)))
  | 0, l, r => sweep_E_LW_one l r
  | d + 1, l, r => by
      rw [lb_pow_LW_succ (d + 1) l]
      have h1 := sweep_E_LW_one ((([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> l) r
      have ih := sweep_E_LW d l ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 1) +> r)
      have hcomb := sd_prepend h1.2.1 ih
      rw [show 20 + 20 * (d + 1) = 20 * (d + 1 + 1) by omega,
        ← lb_pow_add [0, 1, 1, 1, 1, 1] (d + 1) 1 r] at hcomb
      exact hcomb

lemma sweep_C_11s_ms : ∀ (q : ℕ) (l r : ListBlank (Fin 2)),
    (l {{2}}> ((([1] : List (Fin 2)) ^ (2 * q)) +> r)) [target_tm]⊢^{2 * q}
      (((([1, 0] : List (Fin 2)) ^ q) +> l) {{2}}> r)
  | 0, l, r => rfl
  | q + 1, l, r => by
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      change ((l {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (2 * q)) +> r)))
        [target_tm]⊢^{(2 * q + 1) + 1} _)
      have h2 := ms_step (sC1R _ _).1 (ms_step (sD1R _ _).1
        (sweep_C_11s_ms q ((1 : Fin 2) >> (0 : Fin 2) >> l) r))
      have heq : ((([1, 0] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> (0 : Fin 2) >> l)) =
          ((([1, 0] : List (Fin 2)) ^ (q + 1)) +> l) := by
        rw [lb_pow_add [1, 0] q 1 l]; rfl
      rw [heq] at h2
      exact h2

private lemma sweep_C_RW_one (tl r : ListBlank (Fin 2)) :
    StepsDir 6 Dir.right
      (((1 : Fin 2) >> tl) {{2}}>
        (([0, 1, 1, 1, 1, 1] : List (Fin 2)) +> r))
      ((([1, 0, 1, 0, 1, 1, 1] : List (Fin 2)) +> tl) {{2}}> r) :=
  sd_step (sC0R _ _) <|
  sd_step (sD1R _ _) <|
  sd_step (sC1R _ _) <|
  sd_step (sD1R _ _) <|
  sd_step (sC1R _ _) <|
  sd_one (sD1R _ _)

lemma sweep_C_RW : ∀ (d : ℕ) (tl r : ListBlank (Fin 2)),
    StepsDir (6 * (d + 1)) Dir.right
      (((1 : Fin 2) >> tl) {{2}}>
        ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> r))
      (((1 : Fin 2) >> ((([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> tl)) {{2}}> r)
  | 0, tl, r => sweep_C_RW_one tl r
  | d + 1, tl, r => by
      rw [lb_pow_RW_succ (d + 1) r]
      have h1 := sweep_C_RW_one tl ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> r)
      have ih := sweep_C_RW d ((([0, 1, 0, 1, 1, 1] : List (Fin 2)) ^ 1) +> tl) r
      have hcomb := sd_prepend h1.2.1 ih
      rw [show 6 + 6 * (d + 1) = 6 * (d + 1 + 1) by omega,
        ← lb_pow_add [0, 1, 0, 1, 1, 1] (d + 1) 1 tl] at hcomb
      exact hcomb

-- `StepSoundConclusion` packaging

private def StepSoundConclusion (s s' : GuardedStackState StackMode TokL TokR) : Prop :=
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
    ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')

private lemma mk_sound_LL {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    (n : ℕ) (hm : modeIsRight m = false) (hm' : modeIsRight m' = false)
    (hv' : evalOneSidedValid guardSpec ⟨m', L', R'⟩ = true)
    (hj : UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L')
      (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n)
    (hms : (evalStackCfg ⟨m, L, R⟩) [target_tm]⊢^{n} evalStackCfg ⟨m', L', R'⟩) :
    StepSoundConclusion ⟨m, L, R⟩ ⟨m', L', R'⟩ := by
  refine ⟨hv', n, hj, ?_, ?_, hms⟩
  · intro h; dsimp only at h; rw [hm] at h; nomatch h
  · intro _ h; dsimp only at h; rw [hm'] at h; nomatch h

private lemma mk_sound_RR {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    (n : ℕ) (hm : modeIsRight m = true) (hm' : modeIsRight m' = true)
    (hv' : evalOneSidedValid guardSpec ⟨m', L', R'⟩ = true)
    (hj : UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L')
      (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n)
    (hms : (evalStackCfg ⟨m, L, R⟩) [target_tm]⊢^{n} evalStackCfg ⟨m', L', R'⟩) :
    StepSoundConclusion ⟨m, L, R⟩ ⟨m', L', R'⟩ := by
  refine ⟨hv', n, hj, ?_, ?_, hms⟩
  · intro _ h; dsimp only at h; rw [hm'] at h; nomatch h
  · intro h; dsimp only at h; rw [hm] at h; nomatch h

private lemma mk_sound_LR {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    (n : ℕ) (hm : modeIsRight m = false) (_hm' : modeIsRight m' = true)
    (hv' : evalOneSidedValid guardSpec ⟨m', L', R'⟩ = true)
    (hj : UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L')
      (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n)
    (hsd : StepsDir n Dir.right (evalStackCfg ⟨m, L, R⟩) (evalStackCfg ⟨m', L', R'⟩)) :
    StepSoundConclusion ⟨m, L, R⟩ ⟨m', L', R'⟩ := by
  refine ⟨hv', n, hj, ?_, fun _ _ => hsd.2.2, hsd.2.1⟩
  intro h; dsimp only at h; rw [hm] at h; nomatch h

private lemma mk_sound_RL {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)}
    (n : ℕ) (hm : modeIsRight m = true) (_hm' : modeIsRight m' = false)
    (hv' : evalOneSidedValid guardSpec ⟨m', L', R'⟩ = true)
    (hj : UnifiedJBLU specL specR (modeIsRight m) (modeIsRight m')
      (gsEffCushionLen specL (modePfxL m) L)
      (gsEffCushionLen specR (modePfxR m) R)
      (gsEffCushionLen specL (modePfxL m') L')
      (gsEffCushionLen specR (modePfxR m') R')
      L L' R R' n)
    (hsd : StepsDir n Dir.left (evalStackCfg ⟨m, L, R⟩) (evalStackCfg ⟨m', L', R'⟩)) :
    StepSoundConclusion ⟨m, L, R⟩ ⟨m', L', R'⟩ := by
  refine ⟨hv', n, hj, fun _ _ => hsd.2.2, ?_, hsd.2.1⟩
  intro h; dsimp only at h; rw [hm] at h; nomatch h

-- Mode `mAL`

private lemma step_sound_mAL {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hvL : validL L = true) (hvR : validR R = true)
    (hstep : stepStack ⟨.mAL, L, R⟩ = some s') :
    StepSoundConclusion ⟨.mAL, L, R⟩ s' := by
  cases L with
  | nil =>
      dsimp only [stepStack] at hstep; injection hstep with h; subst h
      refine mk_sound_LR 1 rfl rfl ((evalValid_iff _).mpr ⟨rfl, rfl, hvR⟩) ?_ ?_
      · exact jblu_LR (apL := false) rfl rfl (Nat.le_refl 1)
          (hu_weaken (hu_caseA specL [] [(.L1, 0)] []) (by rw [bitLenL_nil])
            (by rw [bitLenL_L1, bitLenL_nil]) (fun hb => nomatch hb))
          (hu_id specR R) (by omega) (by omega) (fun hb => nomatch hb)
      · change StepsDir 1 Dir.right (default <{{0}} encGuardedHalf specR R)
          (encGuardedHalf specL [(.L1, 0)] {{1}}> encGuardedHalf specR R)
        rw [← zero_cons_default]; exact sd_one (sA0L default _)
  | cons f restL =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          dsimp only [stepStack] at hstep; injection hstep with h; subst h
          rcases validL_L0_shape hvL with ⟨rfl, c, r2, rfl⟩
          have hvr : validL ((.L1, c) :: r2) = true := validL_tail hvL
          refine mk_sound_LR 1 rfl rfl
            ((evalValid_iff _).mpr ⟨headL_pushL1 .mBR 0 ((.L1, c) :: r2),
              validL_pushL1 1 hvr, hvR⟩) ?_ ?_
          · have hL : HalfUpd specL ((.L0, 0) :: (.L1, c) :: r2)
                (pushL1 1 ((.L1, c) :: r2)) 1 2 false := by
              have hb := hu_caseB_grow specL [(.L0, 0)] [] .L1 c (c + 1) r2 (by decide) (by omega)
              refine hu_weaken hb ?_ ?_ (fun hb' => nomatch hb')
              · rw [bitLenL_L0, bitLenL_nil]
              · rw [bitLenL_nil]; change 0 + (c + 1 - c) * 1 * 1 ≤ 2; omega
            exact jblu_LR rfl rfl (Nat.le_refl 1) hL (hu_id specR R)
              (by omega) (by omega) (fun hb => nomatch hb)
          · change StepsDir 1 Dir.right
              (encGuardedHalf specL ((.L0, 0) :: (.L1, c) :: r2) <{{0}} encGuardedHalf specR R)
              (encGuardedHalf specL (pushL1 1 ((.L1, c) :: r2)) {{1}}> encGuardedHalf specR R)
            rw [encL_cons_L0, encL_pushL1]; exact sd_one (sA0L _ _)
      | LW =>
          cases d with
          | zero =>
              dsimp only [stepStack] at hstep; injection hstep with h; subst h
              refine mk_sound_LR 1 rfl rfl
                ((evalValid_iff _).mpr ⟨rfl, validL_lwBounce0 hvL, hvR⟩) ?_ ?_
              · exact jblu_LR rfl rfl (Nat.le_refl 1) (hu_lwBounce0 restL) (hu_id specR R)
                  (by omega) (by omega) (fun hb => nomatch hb)
              · change StepsDir 1 Dir.right
                  (encGuardedHalf specL ((.LW, 0) :: restL) <{{0}} encGuardedHalf specR R)
                  (encGuardedHalf specL ((.L1, 1) :: (.L0, 0) :: pushL1 3 restL) {{1}}>
                    encGuardedHalf specR R)
                rw [encL_cons_LW, lb_pow_LW_succ 0, list_pow_zero_eq, ListBlank.append,
                  encL_lwBounce0]
                exact sd_one (sA0L _ _)
          | succ d' =>
              dsimp only [stepStack] at hstep; injection hstep with h; subst h
              refine mk_sound_LR 1 rfl rfl
                ((evalValid_iff _).mpr ⟨rfl, validL_lwBounceSucc d' hvL, hvR⟩) ?_ ?_
              · exact jblu_LR rfl rfl (Nat.le_refl 1) (hu_lwBounceSucc d' restL) (hu_id specR R)
                  (by omega) (by omega) (by intro _; rw [bitLenL_lwBounceSucc])
              · change StepsDir 1 Dir.right
                  (encGuardedHalf specL ((.LW, d' + 1) :: restL) <{{0}} encGuardedHalf specR R)
                  (encGuardedHalf specL ((.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d') :: restL)
                    {{1}}> encGuardedHalf specR R)
                rw [encL_cons_LW, lb_pow_LW_succ (d' + 1), ← encL_cons_LW, encL_lwBounceSucc]
                exact sd_one (sA0L _ _)
      | L1 =>
          dsimp only [stepStack] at hstep; injection hstep with h; subst h
          have hvr : validL restL = true := validL_tail hvL
          refine mk_sound_LL (d + 1) rfl rfl
            ((evalValid_iff _).mpr ⟨rfl, hvr, validR_pushR1 (d + 1) hvR⟩) ?_ ?_
          · exact jblu_LL rfl rfl (by omega)
              (by simpa [bitLenL_L1, bitLenL_nil] using hu_caseA specL [(.L1, d)] [] restL)
              (hu_pushR1 (d + 1) R) (by omega) (by omega)
              (Or.inr (by rw [bitLenR_pushR1]; omega)) (fun hb => nomatch hb)
          · change (encGuardedHalf specL ((.L1, d) :: restL) <{{0}} encGuardedHalf specR R)
              [target_tm]⊢^{d + 1}
              (encGuardedHalf specL restL <{{0}} encGuardedHalf specR (pushR1 (d + 1) R))
            rw [encL_cons_L1, encR_pushR1]
            exact (sweep_A_1s d _ _).2.1

-- Mode `mEL`

private lemma step_sound_mEL_bounce {d : ℕ} {restL : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hvL : validL ((.LW, d) :: restL) = true) (hvR : validR R = true)
    (hdef : stepStack ⟨.mEL, (.LW, d) :: restL, R⟩ =
      match d with
      | 0 => some ⟨.mFR, (.L1, 1) :: (.L0, 0) :: pushL1 3 restL, R⟩
      | d' + 1 => some ⟨.mFR, (.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d') :: restL, R⟩)
    (hstep : stepStack ⟨.mEL, (.LW, d) :: restL, R⟩ = some s') :
    StepSoundConclusion ⟨.mEL, (.LW, d) :: restL, R⟩ s' := by
  rw [hdef] at hstep
  cases d with
  | zero =>
      injection hstep with h; subst h
      refine mk_sound_LR 1 rfl rfl
        ((evalValid_iff _).mpr ⟨rfl, validL_lwBounce0 hvL, hvR⟩) ?_ ?_
      · exact jblu_LR rfl rfl (Nat.le_refl 1) (hu_lwBounce0 restL) (hu_id specR R)
          (by omega) (by omega) (fun hb => nomatch hb)
      · change StepsDir 1 Dir.right
          (encGuardedHalf specL ((.LW, 0) :: restL) <{{4}} encGuardedHalf specR R)
          (encGuardedHalf specL ((.L1, 1) :: (.L0, 0) :: pushL1 3 restL) {{5}}>
            encGuardedHalf specR R)
        rw [encL_cons_LW, lb_pow_LW_succ 0, list_pow_zero_eq, ListBlank.append,
          encL_lwBounce0]
        exact sd_one (sE0L _ _)
  | succ d' =>
      injection hstep with h; subst h
      refine mk_sound_LR 1 rfl rfl
        ((evalValid_iff _).mpr ⟨rfl, validL_lwBounceSucc d' hvL, hvR⟩) ?_ ?_
      · exact jblu_LR rfl rfl (Nat.le_refl 1) (hu_lwBounceSucc d' restL) (hu_id specR R)
          (by omega) (by omega) (by intro _; rw [bitLenL_lwBounceSucc])
      · change StepsDir 1 Dir.right
          (encGuardedHalf specL ((.LW, d' + 1) :: restL) <{{4}} encGuardedHalf specR R)
          (encGuardedHalf specL ((.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d') :: restL)
            {{5}}> encGuardedHalf specR R)
        rw [encL_cons_LW, lb_pow_LW_succ (d' + 1), ← encL_cons_LW, encL_lwBounceSucc]
        exact sd_one (sE0L _ _)

private lemma step_sound_mEL {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hvL : validL L = true) (hvR : validR R = true)
    (hstep : stepStack ⟨.mEL, L, R⟩ = some s') :
    StepSoundConclusion ⟨.mEL, L, R⟩ s' := by
  cases L with
  | nil =>
      dsimp only [stepStack] at hstep; injection hstep with h; subst h
      refine mk_sound_LR 1 rfl rfl ((evalValid_iff _).mpr ⟨rfl, rfl, hvR⟩) ?_ ?_
      · exact jblu_LR (apL := false) rfl rfl (Nat.le_refl 1)
          (hu_weaken (hu_caseA specL [] [(.L1, 0)] []) (by rw [bitLenL_nil])
            (by rw [bitLenL_L1, bitLenL_nil]) (fun hb => nomatch hb))
          (hu_id specR R) (by omega) (by omega) (fun hb => nomatch hb)
      · change StepsDir 1 Dir.right (default <{{4}} encGuardedHalf specR R)
          (encGuardedHalf specL [(.L1, 0)] {{5}}> encGuardedHalf specR R)
        rw [← zero_cons_default]; exact sd_one (sE0L default _)
  | cons f restL =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          dsimp only [stepStack] at hstep; injection hstep with h; subst h
          rcases validL_L0_shape hvL with ⟨rfl, c, r2, rfl⟩
          have hvr : validL ((.L1, c) :: r2) = true := validL_tail hvL
          refine mk_sound_LR 1 rfl rfl
            ((evalValid_iff _).mpr ⟨headL_pushL1 .mFR 0 ((.L1, c) :: r2),
              validL_pushL1 1 hvr, hvR⟩) ?_ ?_
          · have hL : HalfUpd specL ((.L0, 0) :: (.L1, c) :: r2)
                (pushL1 1 ((.L1, c) :: r2)) 1 2 false := by
              have hb := hu_caseB_grow specL [(.L0, 0)] [] .L1 c (c + 1) r2 (by decide) (by omega)
              refine hu_weaken hb ?_ ?_ (fun hb' => nomatch hb')
              · rw [bitLenL_L0, bitLenL_nil]
              · rw [bitLenL_nil]; change 0 + (c + 1 - c) * 1 * 1 ≤ 2; omega
            exact jblu_LR rfl rfl (Nat.le_refl 1) hL (hu_id specR R)
              (by omega) (by omega) (fun hb => nomatch hb)
          · change StepsDir 1 Dir.right
              (encGuardedHalf specL ((.L0, 0) :: (.L1, c) :: r2) <{{4}} encGuardedHalf specR R)
              (encGuardedHalf specL (pushL1 1 ((.L1, c) :: r2)) {{5}}> encGuardedHalf specR R)
            rw [encL_cons_L0, encL_pushL1]; exact sd_one (sE0L _ _)
      | L1 =>
          dsimp only [stepStack] at hstep; injection hstep with h; subst h
          have hvr : validL restL = true := validL_tail hvL
          have hL : HalfUpd specL ((.L1, d) :: restL) restL (d + 1) 0 false := by
            simpa [bitLenL_L1, bitLenL_nil] using hu_caseA specL [(.L1, d)] [] restL
          have hms : (evalStackCfg ⟨.mEL, (.L1, d) :: restL, R⟩) [target_tm]⊢^{d + 1}
              (evalStackCfg ⟨.mEL, restL, pushR0 (d + 1) R⟩) := by
            change (encGuardedHalf specL ((.L1, d) :: restL) <{{4}} encGuardedHalf specR R)
              [target_tm]⊢^{d + 1}
              (encGuardedHalf specL restL <{{4}} encGuardedHalf specR (pushR0 (d + 1) R))
            rw [encL_cons_L1, encR_pushR0]
            exact (sweep_E_1s d _ _).2.1
          by_cases hR : R = []
          · subst hR
            refine mk_sound_LL (d + 1) rfl rfl ((evalValid_iff _).mpr ⟨rfl, hvr, rfl⟩) ?_ hms
            exact jblu_LL rfl rfl (by omega) hL (hu_id specR [])
              (by omega) (by omega) (Or.inl rfl) (fun hb => nomatch hb)
          · refine mk_sound_LL (d + 1) rfl rfl
              ((evalValid_iff _).mpr ⟨rfl, hvr, validR_pushR0 (d + 1) hvR⟩) ?_ hms
            exact jblu_LL rfl rfl (by omega) hL (hu_pushR0 (d + 1) R)
              (by omega) (by omega)
              (Or.inr (by rw [bitLenR_pushR0_ne (d + 1) hR]; omega))
              (fun _ => by rw [bitLenR_pushR0_ne (d + 1) hR]; omega)
      | LW =>
          cases R with
          | nil => exact step_sound_mEL_bounce hvL hvR (by cases d <;> rfl) hstep
          | cons fr restR =>
              rcases fr with ⟨tr, zr⟩
              cases tr with
              | R1 => exact step_sound_mEL_bounce hvL hvR (by cases d <;> rfl) hstep
              | RW => exact step_sound_mEL_bounce hvL hvR (by cases d <;> rfl) hstep
              | R0 =>
                  rcases zr with _ | _ | _ | _ | zm4
                  · exact step_sound_mEL_bounce hvL hvR (by cases d <;> rfl) hstep
                  · exact step_sound_mEL_bounce hvL hvR (by cases d <;> rfl) hstep
                  · exact step_sound_mEL_bounce hvL hvR (by cases d <;> rfl) hstep
                  · exact step_sound_mEL_bounce hvL hvR (by cases d <;> rfl) hstep
                  · have hvrL : validL restL = true := validL_tail hvL
                    have hvrR : validR restR = true := validR_tail hvR
                    have hL_pop : HalfUpd specL ((.LW, d) :: restL) restL (6 * (d + 1)) 0 false := by
                      simpa [bitLenL_LW, bitLenL_nil] using hu_caseA specL [(.LW, d)] [] restL
                    cases zm4 with
                    | zero =>
                        dsimp only [stepStack] at hstep; injection hstep with h; subst h
                        have hvr_rw : validR ((.R0, 4) :: pushRW (d + 1) restR) = true := by
                          have h1 := validR_pushRW (d + 1) hvrR
                          rcases pushRW_starts_RW d restR with ⟨w, r', heq⟩
                          rw [heq] at h1 ⊢; exact h1
                        refine mk_sound_LL (20 * (d + 1)) rfl rfl
                          ((evalValid_iff _).mpr ⟨rfl, hvrL, hvr_rw⟩) ?_ ?_
                        · have hR_upd : HalfUpd specR ((.R0, 4) :: restR)
                              ((.R0, 4) :: pushRW (d + 1) restR) 5 (6 * (d + 1) + 5) false := by
                            have hc := hu_cons_same (.R0, 4) (hu_pushRW (d + 1) restR)
                            refine hu_weaken hc ?_ ?_ (fun hb => nomatch hb)
                            · change 1 * (1 * 4 + 1) + 0 ≤ 5; omega
                            · change 1 * (1 * 4 + 1) + 6 * (d + 1) ≤ 6 * (d + 1) + 5; omega
                          exact jblu_LL rfl rfl (by omega) hL_pop hR_upd (by omega) (by omega)
                            (Or.inr (by rw [bitLenR_R0, bitLenR_R0, bitLenR_pushRW]; omega))
                            (fun hb => nomatch hb)
                        · change (encGuardedHalf specL ((.LW, d) :: restL) <{{4}}
                              encGuardedHalf specR ((.R0, 4) :: restR))
                            [target_tm]⊢^{20 * (d + 1)}
                            (encGuardedHalf specL restL <{{4}}
                              encGuardedHalf specR ((.R0, 4) :: pushRW (d + 1) restR))
                          rw [encL_cons_LW, encR_cons_R0, encR_cons_R0, encR_pushRW]
                          exact (sweep_E_LW d _ _).2.1
                    | succ z =>
                        dsimp only [stepStack] at hstep; injection hstep with h; subst h
                        have hvr_z : validR ((.R0, 4) :: (.RW, d) :: (.R0, z) :: restR) = true := by
                          change validR ((.R0, z) :: restR) = true
                          exact validR_R0_change_d hvR
                        refine mk_sound_LL (20 * (d + 1)) rfl rfl
                          ((evalValid_iff _).mpr ⟨rfl, hvrL, hvr_z⟩) ?_ ?_
                        · have hR_upd : HalfUpd specR ([] ++ (.R0, z + 5) :: restR)
                              ([(.R0, 4), (.RW, d)] ++ (.R0, z) :: restR) 5 (6 * (d + 1) + 5) true := by
                            refine hu_weaken
                              (hu_caseB_peel specR [] [(.R0, 4), (.RW, d)] .R0 (z + 5) z restR
                                (by decide) (by omega))
                              ?_ ?_ (fun _ => rfl)
                            · rw [bitLenR_nil]; change 0 + (z + 5 - z) * 1 * 1 ≤ 5; omega
                            · rw [bitLenR_R0, bitLenR_RW, bitLenR_nil]; omega
                          exact jblu_LL rfl rfl (by omega) hL_pop hR_upd (by omega) (by omega)
                            (Or.inr (by rw [bitLenR_R0, bitLenR_R0, bitLenR_RW, bitLenR_R0]; omega))
                            (fun _ => by rw [bitLenR_R0, bitLenR_R0, bitLenR_RW, bitLenR_R0]; omega)
                        · change (encGuardedHalf specL ((.LW, d) :: restL) <{{4}}
                              encGuardedHalf specR ((.R0, z + 5) :: restR))
                            [target_tm]⊢^{20 * (d + 1)}
                            (encGuardedHalf specL restL <{{4}}
                              encGuardedHalf specR ((.R0, 4) :: (.RW, d) :: (.R0, z) :: restR))
                          rw [encL_cons_LW, encR_cons_R0, encR_cons_R0, encR_cons_RW, encR_cons_R0,
                            show z + 5 + 1 = 5 + (z + 1) by omega, lb_pow_add [0] 5 (z + 1)]
                          exact (sweep_E_LW d _ _).2.1

-- Mode `mFR` helper & `step_sound_mFR`

private lemma hu_mFR_R0_RW0 (r2 : List (TokR × ℕ)) :
    HalfUpd specR ((.R0, 0) :: (.RW, 0) :: r2) (pushR0 1 (pushR1 3 r2)) 9 6 true ∧
    guardedStackBitLen specR (pushR0 1 (pushR1 3 r2)) = 4 + guardedStackBitLen specR r2 := by
  have hne : pushR1 3 r2 ≠ [] := by
    cases r2 with
    | nil => decide
    | cons f r3 => rcases f with ⟨t, _⟩; cases t <;> intro h <;> nomatch h
  refine ⟨?_, by rw [bitLenR_pushR0_ne 1 hne, bitLenR_pushR1]; omega⟩
  cases r2 with
  | nil =>
      have h := hu_caseA specR [(.R0, 0), (.RW, 0)] [(.R0, 0), (.R1, 2)] []
      exact hu_weaken h (by rw [bitLenR_R0, bitLenR_RW, bitLenR_nil]; omega)
        (by rw [bitLenR_R0, bitLenR_R1, bitLenR_nil]; omega) (fun hb => nomatch hb)
  | cons f3 r3 =>
      rcases f3 with ⟨t3, c⟩
      cases t3 with
      | R0 =>
          have h := hu_caseA specR [(.R0, 0), (.RW, 0)] [(.R0, 0), (.R1, 2)] ((.R0, c) :: r3)
          exact hu_weaken h (by rw [bitLenR_R0, bitLenR_RW, bitLenR_nil]; omega)
            (by rw [bitLenR_R0, bitLenR_R1, bitLenR_nil]; omega) (fun hb => nomatch hb)
      | RW =>
          have h := hu_caseA specR [(.R0, 0), (.RW, 0)] [(.R0, 0), (.R1, 2)] ((.RW, c) :: r3)
          exact hu_weaken h (by rw [bitLenR_R0, bitLenR_RW, bitLenR_nil]; omega)
            (by rw [bitLenR_R0, bitLenR_R1, bitLenR_nil]; omega) (fun hb => nomatch hb)
      | R1 =>
          rcases c with _ | _ | c'
          · change HalfUpd specR ([(.R0, 0), (.RW, 0)] ++ (.R1, 0) :: r3)
              ([(.R0, 0)] ++ (.R1, 3) :: r3) 9 6 true
            refine hu_weaken
              (hu_caseB_grow specR [(.R0, 0), (.RW, 0)] [(.R0, 0)] .R1 0 3 r3 (by decide) (by omega))
              (by rw [bitLenR_R0, bitLenR_RW, bitLenR_nil]; omega) ?_ (fun hb => nomatch hb)
            rw [bitLenR_R0, bitLenR_nil]; change 1 + (3 - 0) * 1 * 1 ≤ 6; omega
          · change HalfUpd specR ([(.R0, 0), (.RW, 0), (.R1, 1)] ++ r3) (pushRW 1 r3) 9 6 true
            exact hu_weaken (hu_pop_pushRW1 [(.R0, 0), (.RW, 0), (.R1, 1)] r3)
              (by rw [bitLenR_R0, bitLenR_RW, bitLenR_R1, bitLenR_nil])
              (Nat.le_refl _) (fun hb => nomatch hb)
          · change HalfUpd specR ([(.R0, 0), (.RW, 0)] ++ (.R1, c' + 2) :: r3)
              ([(.RW, 0)] ++ (.R1, c') :: r3) 9 6 true
            refine hu_weaken
              (hu_caseB_peel specR [(.R0, 0), (.RW, 0)] [(.RW, 0)] .R1 (c' + 2) c' r3
                (by decide) (by omega))
              ?_ (by rw [bitLenR_RW, bitLenR_nil]) (fun _ => rfl)
            rw [bitLenR_R0, bitLenR_RW, bitLenR_nil]
            change 7 + (c' + 2 - c') * 1 * 1 ≤ 9; omega

private lemma step_sound_mFR {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hvL : validL L = true) (hvR : validR R = true)
    (hstep : stepStack ⟨.mFR, L, R⟩ = some s') :
    StepSoundConclusion ⟨.mFR, L, R⟩ s' := by
  cases R with
  | nil =>
      dsimp only [stepStack] at hstep; injection hstep with h; subst h
      refine mk_sound_RR 2 rfl rfl
        ((evalValid_iff _).mpr ⟨headL_pushL1 .mBR 1 L, validL_pushL1 2 hvL, rfl⟩) ?_ ?_
      · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 L) (hu_id specR [])
          (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega)) (fun hb => nomatch hb)
      · change (encGuardedHalf specL L {{5}}> default) [target_tm]⊢^{2}
          (encGuardedHalf specL (pushL1 2 L) {{1}}> default)
        rw [encL_pushL1]
        have h1 := sF0R (encGuardedHalf specL L) default
        rw [zero_cons_default] at h1
        have h2 := sA0R ((1 : Fin 2) >> encGuardedHalf specL L) default
        rw [zero_cons_default] at h2
        exact ms_step h1.1 (ms_step h2.1 rfl)
  | cons fr restR =>
      rcases fr with ⟨tr, dr⟩
      cases tr with
      | R1 => nomatch hstep
      | RW =>
          have hvrR : validR restR = true := validR_tail hvR
          cases dr with
          | zero =>
              dsimp only [stepStack] at hstep; injection hstep with h; subst h
              refine mk_sound_RL 2 rfl rfl
                ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 hvL, validR_pushR1 5 hvrR⟩) ?_ ?_
              · have hR : HalfUpd specR ((.RW, 0) :: restR) (pushR1 5 restR) 6 6 true := by
                  cases restR with
                  | nil =>
                      exact hu_weaken (hu_caseA specR [(.RW, 0)] [(.R1, 4)] [])
                        (by rw [bitLenR_RW, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil]; omega)
                        (fun hb => nomatch hb)
                  | cons f3 r3 =>
                      rcases f3 with ⟨t3, c⟩
                      cases t3 with
                      | RW => nomatch hvR
                      | R0 =>
                          exact hu_weaken (hu_caseA specR [(.RW, 0)] [(.R1, 4)] ((.R0, c) :: r3))
                            (by rw [bitLenR_RW, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil]; omega)
                            (fun hb => nomatch hb)
                      | R1 =>
                          refine hu_weaken
                            (hu_caseB_grow specR [(.RW, 0)] [] .R1 c (c + 5) r3 (by decide) (by omega))
                            (by rw [bitLenR_RW, bitLenR_nil]) ?_ (fun hb => nomatch hb)
                          rw [bitLenR_nil]; change 0 + (c + 5 - c) * 1 * 1 ≤ 6; omega
                exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 L) hR (by omega) (by omega)
                  (fun hb => nomatch hb)
                  (fun _ => by rw [bitLenL_pushL1, bitLenR_RW, bitLenR_pushR1]; omega)
              · change StepsDir 2 Dir.left
                  (encGuardedHalf specL L {{5}}> encGuardedHalf specR ((.RW, 0) :: restR))
                  (encGuardedHalf specL (pushL1 1 L) <{{0}} encGuardedHalf specR (pushR1 5 restR))
                rw [encR_cons_RW, lb_pow_RW_succ 0, list_pow_zero_eq, ListBlank.append,
                  encL_pushL1, encR_pushR1]
                exact sd_step (sF0R _ _) (sd_one (sA1R _ _))
          | succ d' =>
              dsimp only [stepStack] at hstep; injection hstep with h; subst h
              have hvr_d' : validR ((.R1, 4) :: (.RW, d') :: restR) = true := by
                change validR ((.RW, d') :: restR) = true
                rw [validR_RW_change_d d' (d' + 1) restR]; exact hvR
              refine mk_sound_RL 2 rfl rfl
                ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 hvL, hvr_d'⟩) ?_ ?_
              · have hR : HalfUpd specR ([] ++ (.RW, d' + 1) :: restR)
                    ([(.R1, 4)] ++ (.RW, d') :: restR) 6 5 true := by
                  refine hu_weaken
                    (hu_caseB_peel specR [] [(.R1, 4)] .RW (d' + 1) d' restR (by decide) (by omega))
                    ?_ (by rw [bitLenR_R1, bitLenR_nil]) (fun _ => rfl)
                  rw [bitLenR_nil]; change 0 + (d' + 1 - d') * 1 * 6 ≤ 6; omega
                exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 L) hR (by omega) (by omega)
                  (fun hb => nomatch hb)
                  (fun _ => by rw [bitLenL_pushL1, bitLenR_RW, bitLenR_R1, bitLenR_RW]; omega)
              · change StepsDir 2 Dir.left
                  (encGuardedHalf specL L {{5}}> encGuardedHalf specR ((.RW, d' + 1) :: restR))
                  (encGuardedHalf specL (pushL1 1 L) <{{0}}
                    encGuardedHalf specR ((.R1, 4) :: (.RW, d') :: restR))
                rw [encR_cons_RW, lb_pow_RW_succ (d' + 1), ← encR_cons_RW, encL_pushL1, encR_cons_R1]
                exact sd_step (sF0R _ _) (sd_one (sA1R _ _))
      | R0 =>
          have hvrR : validR restR = true := validR_tail hvR
          rcases dr with _ | _ | _ | _ | dm4
          · -- dr = 0
            cases restR with
            | nil => nomatch hstep
            | cons f2 r2 =>
                rcases f2 with ⟨t2, c2⟩
                cases t2 with
                | R0 => nomatch hstep
                | R1 =>
                    dsimp only [stepStack] at hstep; injection hstep with h; subst h
                    refine mk_sound_RL 2 rfl rfl
                      ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 hvL, hvrR⟩) ?_ ?_
                    · have hR : HalfUpd specR ([(.R0, 0)] ++ (.R1, c2) :: r2)
                          ([] ++ (.R1, c2) :: r2) 1 0 false := by
                        simpa [bitLenR_R0, bitLenR_nil] using
                          hu_caseA specR [(.R0, 0)] [] ((.R1, c2) :: r2)
                      exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 L) hR (by omega) (by omega)
                        (fun hb => nomatch hb) (fun hb => nomatch hb)
                    · change StepsDir 2 Dir.left
                        (encGuardedHalf specL L {{5}}>
                          encGuardedHalf specR ((.R0, 0) :: (.R1, c2) :: r2))
                        (encGuardedHalf specL (pushL1 1 L) <{{0}}
                          encGuardedHalf specR ((.R1, c2) :: r2))
                      rw [encR_cons_R0, lb_pow_0_succ 0, list_pow_zero_eq, ListBlank.append,
                        encR_cons_R1, lb_pow_1_succ c2, encL_pushL1]
                      exact sd_step (sF0R _ _) (sd_one (sA1R _ _))
                | RW =>
                    have hvr2 : validR r2 = true := validR_tail hvrR
                    cases c2 with
                    | zero =>
                        dsimp only [stepStack] at hstep; injection hstep with h; subst h
                        rcases hu_mFR_R0_RW0 r2 with ⟨hR, hlenR⟩
                        refine mk_sound_RL 4 rfl rfl
                          ((evalValid_iff _).mpr
                            ⟨rfl, validL_pushL1 3 hvL, validR_pushR0 1 (validR_pushR1 3 hvr2)⟩)
                          ?_ ?_
                        · exact jblu_RL rfl rfl (by omega) (hu_pushL1 3 L) hR (by omega) (by omega)
                            (fun hb => nomatch hb)
                            (fun _ => by rw [bitLenL_pushL1, bitLenR_R0, bitLenR_RW, hlenR]; omega)
                        · change StepsDir 4 Dir.left
                            (encGuardedHalf specL L {{5}}>
                              encGuardedHalf specR ((.R0, 0) :: (.RW, 0) :: r2))
                            (encGuardedHalf specL (pushL1 3 L) <{{4}}
                              encGuardedHalf specR (pushR0 1 (pushR1 3 r2)))
                          rw [encR_cons_R0, lb_pow_0_succ 0, list_pow_zero_eq, ListBlank.append,
                            encR_cons_RW, lb_pow_RW_succ 0, list_pow_zero_eq, ListBlank.append,
                            encL_pushL1, encR_pushR0, encR_pushR1]
                          exact sd_step (sF0R _ _) (sd_step (sA0R _ _)
                            (sd_step (sB1R _ _) (sd_one (sE1R _ _))))
                    | succ w =>
                        dsimp only [stepStack] at hstep; injection hstep with h; subst h
                        have hvr_w : validR ((.R0, 0) :: (.R1, 2) :: (.RW, w) :: r2) = true := by
                          change validR ((.RW, w) :: r2) = true
                          rw [validR_RW_change_d w (w + 1) r2]; exact hvrR
                        refine mk_sound_RL 4 rfl rfl
                          ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 3 hvL, hvr_w⟩) ?_ ?_
                        · have hR : HalfUpd specR ([(.R0, 0)] ++ (.RW, w + 1) :: r2)
                              ([(.R0, 0), (.R1, 2)] ++ (.RW, w) :: r2) 7 4 true := by
                            refine hu_weaken
                              (hu_caseB_peel specR [(.R0, 0)] [(.R0, 0), (.R1, 2)] .RW (w + 1) w r2
                                (by decide) (by omega))
                              ?_ (by rw [bitLenR_R0, bitLenR_R1, bitLenR_nil]) (fun _ => rfl)
                            rw [bitLenR_R0, bitLenR_nil]; change 1 + (w + 1 - w) * 1 * 6 ≤ 7; omega
                          exact jblu_RL rfl rfl (by omega) (hu_pushL1 3 L) hR (by omega) (by omega)
                            (fun hb => nomatch hb)
                            (fun _ => by
                              rw [bitLenL_pushL1, bitLenR_R0, bitLenR_RW, bitLenR_R0, bitLenR_R1,
                                bitLenR_RW]
                              omega)
                        · change StepsDir 4 Dir.left
                            (encGuardedHalf specL L {{5}}>
                              encGuardedHalf specR ((.R0, 0) :: (.RW, w + 1) :: r2))
                            (encGuardedHalf specL (pushL1 3 L) <{{4}}
                              encGuardedHalf specR ((.R0, 0) :: (.R1, 2) :: (.RW, w) :: r2))
                          rw [encR_cons_R0, lb_pow_0_succ 0, list_pow_zero_eq, ListBlank.append,
                            encR_cons_RW, lb_pow_RW_succ (w + 1), ← encR_cons_RW,
                            encL_pushL1, encR_cons_R0, encR_cons_R1]
                          exact sd_step (sF0R _ _) (sd_step (sA0R _ _)
                            (sd_step (sB1R _ _) (sd_one (sE1R _ _))))
          · -- dr = 1
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            refine mk_sound_RR 2 rfl rfl
              ((evalValid_iff _).mpr ⟨headL_pushL1 .mBR 1 L, validL_pushL1 2 hvL, hvrR⟩) ?_ ?_
            · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 L)
                (by simpa [bitLenR_R0, bitLenR_nil] using hu_caseA specR [(.R0, 1)] [] restR)
                (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega)) (fun hb => nomatch hb)
            · change (encGuardedHalf specL L {{5}}> encGuardedHalf specR ((.R0, 1) :: restR))
                [target_tm]⊢^{2}
                (encGuardedHalf specL (pushL1 2 L) {{1}}> encGuardedHalf specR restR)
              rw [encR_cons_R0, encL_pushL1]
              exact ms_step (sF0R _ _).1 (ms_step (sA0R _ _).1 rfl)
          · -- dr = 2
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            refine mk_sound_RR 2 rfl rfl
              ((evalValid_iff _).mpr
                ⟨headL_pushL1 .mBR 1 L, validL_pushL1 2 hvL, validR_R0_change_d hvR⟩) ?_ ?_
            · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 L)
                (by simpa [bitLenR_R0, bitLenR_nil] using
                  hu_caseA specR [(.R0, 2)] [(.R0, 0)] restR)
                (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega)) (fun hb => nomatch hb)
            · change (encGuardedHalf specL L {{5}}> encGuardedHalf specR ((.R0, 2) :: restR))
                [target_tm]⊢^{2}
                (encGuardedHalf specL (pushL1 2 L) {{1}}> encGuardedHalf specR ((.R0, 0) :: restR))
              rw [encR_cons_R0, encR_cons_R0, encL_pushL1]
              exact ms_step (sF0R _ _).1 (ms_step (sA0R _ _).1 rfl)
          · -- dr = 3
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            refine mk_sound_RR 2 rfl rfl
              ((evalValid_iff _).mpr
                ⟨headL_pushL1 .mBR 1 L, validL_pushL1 2 hvL, validR_R0_change_d hvR⟩) ?_ ?_
            · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 L)
                (by simpa [bitLenR_R0, bitLenR_nil] using
                  hu_caseA specR [(.R0, 3)] [(.R0, 1)] restR)
                (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega)) (fun hb => nomatch hb)
            · change (encGuardedHalf specL L {{5}}> encGuardedHalf specR ((.R0, 3) :: restR))
                [target_tm]⊢^{2}
                (encGuardedHalf specL (pushL1 2 L) {{1}}> encGuardedHalf specR ((.R0, 1) :: restR))
              rw [encR_cons_R0, encR_cons_R0, encL_pushL1]
              exact ms_step (sF0R _ _).1 (ms_step (sA0R _ _).1 rfl)
          · -- dr = dm4 + 4
            cases dm4 with
            | zero =>
                dsimp only [stepStack] at hstep; injection hstep with h; subst h
                refine mk_sound_RL 5 rfl rfl
                  ((evalValid_iff _).mpr
                    ⟨rfl, validL_pushL1 4 hvL, validR_pushR1 1 hvrR⟩) ?_ ?_
                · have hR : HalfUpd specR ((.R0, 4) :: restR) (pushR1 1 restR) 5 1 false := by
                    cases restR with
                    | nil =>
                        exact hu_weaken (hu_caseA specR [(.R0, 4)] [(.R1, 0)] [])
                          (by rw [bitLenR_R0, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                          (fun hb => nomatch hb)
                    | cons f3 r3 =>
                        rcases f3 with ⟨t3, c⟩
                        cases t3 with
                        | R0 => nomatch hvR
                        | RW =>
                            exact hu_weaken (hu_caseA specR [(.R0, 4)] [(.R1, 0)] ((.RW, c) :: r3))
                              (by rw [bitLenR_R0, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                              (fun hb => nomatch hb)
                        | R1 =>
                            refine hu_weaken
                              (hu_caseB_grow specR [(.R0, 4)] [] .R1 c (c + 1) r3
                                (by decide) (by omega))
                              (by rw [bitLenR_R0, bitLenR_nil]) ?_ (fun hb => nomatch hb)
                            rw [bitLenR_nil]; change 0 + (c + 1 - c) * 1 * 1 ≤ 1; omega
                  exact jblu_RL rfl rfl (by omega) (hu_pushL1 4 L) hR (by omega) (by omega)
                    (fun hb => nomatch hb) (fun hb => nomatch hb)
                · change StepsDir 5 Dir.left
                    (encGuardedHalf specL L {{5}}> encGuardedHalf specR ((.R0, 4) :: restR))
                    (encGuardedHalf specL (pushL1 4 L) <{{0}} encGuardedHalf specR (pushR1 1 restR))
                  rw [encR_cons_R0, encL_pushL1, encR_pushR1]
                  exact sd_step (sF0R _ _) (sd_step (sA0R _ _) (sd_step (sB0R _ _)
                    (sd_step (sC0R _ _) (sd_one (sD0R _ _)))))
            | succ d =>
                dsimp only [stepStack] at hstep; injection hstep with h; subst h
                have hvr_d : validR ((.R1, 0) :: (.R0, d) :: restR) = true :=
                  validR_R0_change_d hvR
                refine mk_sound_RL 5 rfl rfl
                  ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 4 hvL, hvr_d⟩) ?_ ?_
                · have hR : HalfUpd specR ([] ++ (.R0, d + 5) :: restR)
                      ([(.R1, 0)] ++ (.R0, d) :: restR) 5 1 true := by
                    refine hu_weaken
                      (hu_caseB_peel specR [] [(.R1, 0)] .R0 (d + 5) d restR (by decide) (by omega))
                      ?_ (by rw [bitLenR_R1, bitLenR_nil]) (fun _ => rfl)
                    rw [bitLenR_nil]; change 0 + (d + 5 - d) * 1 * 1 ≤ 5; omega
                  exact jblu_RL rfl rfl (by omega) (hu_pushL1 4 L) hR (by omega) (by omega)
                    (fun hb => nomatch hb)
                    (fun _ => by rw [bitLenL_pushL1, bitLenR_R0, bitLenR_R1, bitLenR_R0]; omega)
                · change StepsDir 5 Dir.left
                    (encGuardedHalf specL L {{5}}> encGuardedHalf specR ((.R0, d + 5) :: restR))
                    (encGuardedHalf specL (pushL1 4 L) <{{0}}
                      encGuardedHalf specR ((.R1, 0) :: (.R0, d) :: restR))
                  rw [encR_cons_R0, encL_pushL1, encR_cons_R1, encR_cons_R0,
                    show d + 5 + 1 = 5 + (d + 1) by omega, lb_pow_add [0] 5 (d + 1)]
                  exact sd_step (sF0R _ _) (sd_step (sA0R _ _) (sd_step (sB0R _ _)
                    (sd_step (sC0R _ _) (sd_one (sD0R _ _)))))

-- ============================================================================
-- Section 6b (Part 2): `sweepR1_sound`, Modes `mCR` & `mBR`, Halt, & Unbounded Sweep
-- ============================================================================

private lemma headL_right_shape {m : StackMode} {L : List (TokL × ℕ)}
    (hm : modeIsRight m = true) (hh : headL m L = true) :
    ∃ c restL, L = (.L1, c) :: restL := by
  cases m with
  | mAL => nomatch hm
  | mEL => nomatch hm
  | mCR | mBR | mFR =>
      cases L with
      | nil => nomatch hh
      | cons f r =>
          rcases f with ⟨t, c⟩
          cases t with
          | L0 => nomatch hh
          | LW => nomatch hh
          | L1 => exact ⟨c, r, rfl⟩

private lemma validR_after_R1 {d : ℕ} {restR : List (TokR × ℕ)}
    (hv : validR ((.R1, d) :: restR) = true) :
    ∀ c' r', restR ≠ (.R1, c') :: r' := by
  intro c' r' heq
  rw [heq] at hv
  nomatch hv

private lemma hu_drop_prefix {Tok : Type*} {spec : GuardedStackSpec (Fin 2) Tok}
    {xs ys : List (Tok × ℕ)} {rdMax wrMax : ℕ} {allowPeel : Bool}
    (uR : List (Tok × ℕ)) (h : HalfUpd spec xs ys rdMax wrMax allowPeel) :
    HalfUpd spec (uR ++ xs) ys (guardedStackBitLen spec uR + rdMax) wrMax allowPeel := by
  rcases h with ⟨rd, wr, peel, hupd, hrd, hwr, hp⟩
  rcases hupd with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨u, v, t, d, d', rest, rfl, rfl, hstr, rfl, rfl, rfl⟩
  · refine ⟨_, _, false, Or.inl ⟨uR ++ u, v, rest, by simp [List.append_assoc], rfl, rfl, rfl, rfl⟩,
      ?_, hwr, hp⟩
    rw [bitLen_append]; omega
  · refine ⟨_, _, _, Or.inr ⟨uR ++ u, v, t, d, d', rest, by simp [List.append_assoc], rfl,
      hstr, rfl, rfl, rfl⟩, ?_, hwr, hp⟩
    rw [bitLen_append]; omega

private lemma sweepR1_sound {m : StackMode} {c : ℕ} {restL : List (TokL × ℕ)}
    {uR restR : List (TokR × ℕ)} {k ones n_pre : ℕ}
    (hm : modeIsRight m = true)
    (hvL : validL ((.L1, c) :: restL) = true)
    (hvR_rest : validR restR = true)
    (hno_R1 : ∀ c' r', restR ≠ (.R1, c') :: r')
    (hk : k ≤ 3)
    (hpos : 1 ≤ n_pre + ones)
    (hk_pos : 1 ≤ k + ones)
    (huR_len : guardedStackBitLen specR uR = ones + k)
    (hk_le_n : k ≤ n_pre)
    (hms_pre : (evalStackCfg ⟨m, (.L1, c) :: restL, uR ++ restR⟩) [target_tm]⊢^{n_pre}
      (encGuardedHalf specL (pushL1 k ((.L1, c) :: restL)) {{2}}>
        ((([1] : List (Fin 2)) ^ ones) +> encGuardedHalf specR restR))) :
    StepSoundConclusion ⟨m, (.L1, c) :: restL, uR ++ restR⟩
      (sweepR1 ones (pushL1 k ((.L1, c) :: restL)) restR) := by
  have hpush_eq : pushL1 k ((.L1, c) :: restL) = (.L1, c + k) :: restL := by
    cases k <;> rfl
  have hvL_pre : validL ((.L1, c + k) :: restL) = true := by
    rw [← hpush_eq]; exact validL_pushL1 k hvL
  rcases hu_pushL10s_pushL1 hk (ones / 2) c restL with ⟨huL_even, huL_odd⟩
  unfold sweepR1 finishOdd
  dsimp only
  cases hmod : ones % 2 == 0
  · -- Odd case: `ones = 2 * (ones / 2) + 1`
    rw [if_neg (by decide)]
    have hones_eq : ones = 2 * (ones / 2) + 1 := by
      have hne : ones % 2 ≠ 0 := by
        intro h0
        have ht : (ones % 2 == 0) = true := beq_iff_eq.mpr h0
        rw [hmod] at ht; nomatch ht
      omega
    rcases spec_dropZeroPushR1One hvR_rest hno_R1 with
      ⟨tail_r, henc_rest, henc_drop, hvR_drop, hlen_drop, hu_drop⟩
    have hvL_fin : validL (pushL0One (pushL10s (ones / 2) (pushL1 k ((.L1, c) :: restL)))) = true := by
      rw [hpush_eq]; exact validL_pushL0One_pushL10s (ones / 2) hvL_pre
    refine mk_sound_RL ((n_pre + 2 * (ones / 2)) + 2) hm rfl
      ((evalValid_iff _).mpr ⟨rfl, hvL_fin, hvR_drop⟩) ?_ ?_
    · have hR : HalfUpd specR (uR ++ restR) (dropZeroPushR1One restR)
          (guardedStackBitLen specR uR + 6) 6 true :=
        hu_drop_prefix uR hu_drop
      refine jblu_RL hm rfl (by omega) huL_odd hR (by omega) (by omega) ?_ ?_
      · intro _
        rw [hpush_eq, bitLenL_pushL0One_pushL10s, bitLenL_L1, bitLenL_L1]; omega
      · intro _
        rw [hpush_eq, bitLenL_pushL0One_pushL10s, bitLen_append, huR_len, bitLenL_L1, bitLenL_L1]
        omega
    · have hms_mid :
          (evalStackCfg ⟨m, (.L1, c) :: restL, uR ++ restR⟩) [target_tm]⊢^{n_pre + 2 * (ones / 2)}
          (encGuardedHalf specL (pushL10s (ones / 2) (pushL1 k ((.L1, c) :: restL))) {{2}}>
            ((1 : Fin 2) >> encGuardedHalf specR restR)) := by
        have hp := hms_pre
        rw [hones_eq, lb_pow_add [1] (2 * (ones / 2)) 1 (encGuardedHalf specR restR)] at hp
        have hs := sweep_C_11s_ms (ones / 2)
          (encGuardedHalf specL (pushL1 k ((.L1, c) :: restL)))
          ((1 : Fin 2) >> encGuardedHalf specR restR)
        rw [hpush_eq, ← encL_pushL10s (ones / 2) (c + k) restL, ← hpush_eq] at hs
        exact ms_trans hp hs
      have hsd_end :
          StepsDir 2 Dir.left
            (encGuardedHalf specL (pushL10s (ones / 2) (pushL1 k ((.L1, c) :: restL))) {{2}}>
              ((1 : Fin 2) >> encGuardedHalf specR restR))
            (evalStackCfg (finishOdd (pushL10s (ones / 2) (pushL1 k ((.L1, c) :: restL))) restR)) := by
        change StepsDir 2 Dir.left _
          (encGuardedHalf specL (pushL0One (pushL10s (ones / 2) (pushL1 k ((.L1, c) :: restL)))) <{{0}}
            encGuardedHalf specR (dropZeroPushR1One restR))
        rw [henc_rest, henc_drop, hpush_eq, encL_pushL0One_pushL10s (ones / 2) (c + k) restL,
          ← encL_pushL10s (ones / 2) (c + k) restL, ← hpush_eq]
        exact sd_step (sC1R _ _) (sd_one (sD0R _ _))
      exact sd_prepend hms_mid hsd_end
  · -- Even case: `ones = 2 * (ones / 2)`
    rw [if_pos rfl]
    have hones_eq : ones = 2 * (ones / 2) := by
      have h0 : ones % 2 = 0 := beq_iff_eq.mp hmod
      omega
    have hvL_mid : validL (pushL10s (ones / 2) (pushL1 k ((.L1, c) :: restL))) = true := by
      rw [hpush_eq]; exact validL_pushL10s (ones / 2) hvL_pre
    have hhL_mid : headL .mCR (pushL10s (ones / 2) (pushL1 k ((.L1, c) :: restL))) = true := by
      rw [hpush_eq]; exact headL_pushL10s .mCR (ones / 2) (c + k) restL
    refine mk_sound_RR (n_pre + 2 * (ones / 2)) hm rfl
      ((evalValid_iff _).mpr ⟨hhL_mid, hvL_mid, hvR_rest⟩) ?_ ?_
    · have hR : HalfUpd specR (uR ++ restR) ([] ++ restR)
          (guardedStackBitLen specR uR) 0 false := by
        simpa [bitLenR_nil] using hu_caseA specR uR [] restR
      refine jblu_RR hm rfl (by omega) huL_even hR (by omega) (by omega)
        (Or.inr (by rw [hpush_eq, bitLenL_pushL10s, bitLenL_L1, bitLenL_L1]; omega)) ?_
      intro _
      rw [hpush_eq, bitLenL_pushL10s, bitLenL_L1, bitLenL_L1]; omega
    · change (evalStackCfg ⟨m, (.L1, c) :: restL, uR ++ restR⟩)
        [target_tm]⊢^{n_pre + 2 * (ones / 2)}
        (encGuardedHalf specL (pushL10s (ones / 2) (pushL1 k ((.L1, c) :: restL))) {{2}}>
          encGuardedHalf specR restR)
      have hp := hms_pre
      rw [hones_eq] at hp
      have hs := sweep_C_11s_ms (ones / 2)
        (encGuardedHalf specL (pushL1 k ((.L1, c) :: restL)))
        (encGuardedHalf specR restR)
      rw [hpush_eq, ← encL_pushL10s (ones / 2) (c + k) restL, ← hpush_eq] at hs
      exact ms_trans hp hs

-- Mode `mCR`

private lemma step_sound_mCR {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hhL : headL .mCR L = true) (hvL : validL L = true) (hvR : validR R = true)
    (hstep : stepStack ⟨.mCR, L, R⟩ = some s') :
    StepSoundConclusion ⟨.mCR, L, R⟩ s' := by
  rcases headL_right_shape (m := .mCR) rfl hhL with ⟨c, restL, rfl⟩
  cases R with
  | nil =>
      dsimp only [stepStack] at hstep; injection hstep with h; subst h
      refine mk_sound_RL 2 rfl rfl
        ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 hvL, rfl⟩) ?_ ?_
      · exact jblu_RL (apR := false) rfl rfl (by omega) (hu_pushL1 1 _)
          (hu_weaken (hu_caseA specR [] [(.R1, 0)] []) (by rw [bitLenR_nil])
            (by rw [bitLenR_R1, bitLenR_nil]) (fun hb => nomatch hb))
          (by omega) (by omega) (fun hb => nomatch hb) (fun hb => nomatch hb)
      · change StepsDir 2 Dir.left
          (encGuardedHalf specL ((.L1, c) :: restL) {{2}}> default)
          (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) <{{0}} encGuardedHalf specR [(.R1, 0)])
        rw [encL_pushL1, encR_cons_R1]
        have h1 := sC0R (encGuardedHalf specL ((.L1, c) :: restL)) default
        rw [zero_cons_default] at h1
        have h2 := sD0R ((1 : Fin 2) >> encGuardedHalf specL ((.L1, c) :: restL)) default
        rw [zero_cons_default] at h2
        exact sd_step h1 (sd_one h2)
  | cons fr restR =>
      rcases fr with ⟨tr, dr⟩
      cases tr with
      | RW =>
          dsimp only [stepStack] at hstep; injection hstep with h; subst h
          have hvrR : validR restR = true := validR_tail hvR
          refine mk_sound_RR (6 * (dr + 1)) rfl rfl
            ((evalValid_iff _).mpr
              ⟨headL_pushRWToL .mCR dr c restL, validL_pushRWToL dr hvL, hvrR⟩) ?_ ?_
          · have hR : HalfUpd specR ((.RW, dr) :: restR) restR (6 * (dr + 1)) 0 false := by
              simpa [bitLenR_RW, bitLenR_nil] using hu_caseA specR [(.RW, dr)] [] restR
            exact jblu_RR rfl rfl (by omega) (hu_pushRWToL dr c restL) hR (by omega) (by omega)
              (Or.inr (by rw [bitLenL_pushRWToL]; omega))
              (fun _ => by rw [bitLenL_pushRWToL]; omega)
          · change (encGuardedHalf specL ((.L1, c) :: restL) {{2}}>
                encGuardedHalf specR ((.RW, dr) :: restR))
              [target_tm]⊢^{6 * (dr + 1)}
              (encGuardedHalf specL (pushRWToL (dr + 1) ((.L1, c) :: restL)) {{2}}>
                encGuardedHalf specR restR)
            rw [encL_cons_L1, lb_pow_1_succ c, encR_cons_RW, encL_pushRWToL]
            exact (sweep_C_RW dr _ _).2.1
      | R1 =>
          dsimp only [stepStack] at hstep; injection hstep with h; subst h
          have hvrR : validR restR = true := validR_tail hvR
          have hno : ∀ c' r', restR ≠ (.R1, c') :: r' := validR_after_R1 hvR
          simpa [pushL1] using sweepR1_sound (m := .mCR) (uR := [(.R1, dr)]) (k := 0)
            (ones := dr + 1) (n_pre := 0) rfl hvL hvrR hno (by decide) (by omega) (by omega)
            (by rw [bitLenR_R1, bitLenR_nil]) (Nat.le_refl 0)
            (by dsimp only [evalStackCfg, pushL1, List.singleton_append]; rw [encR_cons_R1]; rfl)
      | R0 =>
          have hvrR : validR restR = true := validR_tail hvR
          rcases dr with _ | _ | d
          · -- dr = 0
            cases restR with
            | nil => nomatch hstep
            | cons f2 r2 =>
                rcases f2 with ⟨t2, b⟩
                cases t2 with
                | R0 => nomatch hstep
                | R1 =>
                    dsimp only [stepStack] at hstep; injection hstep with h; subst h
                    have hvr2 : validR r2 = true := validR_tail hvrR
                    have hno : ∀ c' r', r2 ≠ (.R1, c') :: r' := validR_after_R1 hvrR
                    have hpre : (evalStackCfg ⟨.mCR, (.L1, c) :: restL, [(.R0, 0), (.R1, b)] ++ r2⟩)
                        [target_tm]⊢^{2}
                        (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) {{2}}>
                          ((([1] : List (Fin 2)) ^ b) +> encGuardedHalf specR r2)) := by
                      change (encGuardedHalf specL ((.L1, c) :: restL) {{2}}>
                          encGuardedHalf specR ((.R0, 0) :: (.R1, b) :: r2))
                        [target_tm]⊢^{2} _
                      rw [encR_cons_R0, lb_pow_0_succ 0, list_pow_zero_eq, ListBlank.append,
                        encR_cons_R1, lb_pow_1_succ b, encL_pushL1]
                      exact ms_step (sC0R _ _).1 (ms_step (sD1R _ _).1 rfl)
                    exact sweepR1_sound (m := .mCR) (uR := [(.R0, 0), (.R1, b)]) (k := 2)
                      (ones := b) (n_pre := 2) rfl hvL hvr2 hno (by decide) (by omega) (by omega)
                      (by rw [bitLenR_R0, bitLenR_R1, bitLenR_nil]; omega) (Nat.le_refl 2) hpre
                | RW =>
                    have hvr2 : validR r2 = true := validR_tail hvrR
                    cases b with
                    | zero =>
                        dsimp only [stepStack] at hstep; injection hstep with h; subst h
                        rcases spec_dropZeroPushR1One (restR := (.RW, 0) :: r2) hvrR
                          (fun _ _ hc => nomatch hc) with ⟨_, _, _, hv_drop, hlen_drop, hu_drop⟩
                        refine mk_sound_RL 2 rfl rfl
                          ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 hvL, hv_drop⟩) ?_ ?_
                        · have hR := hu_drop_prefix [(.R0, 0)] hu_drop
                          exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 _)
                            (hu_weaken hR (by rw [bitLenR_R0, bitLenR_nil]) (Nat.le_refl _) (fun _ => rfl))
                            (by omega) (by omega) (fun hb => nomatch hb)
                            (fun _ => by
                              change _ ≤ guardedStackBitLen specL (pushL1 1 _) +
                                guardedStackBitLen specR (dropZeroPushR1One ((.RW, 0) :: r2))
                              rw [bitLenL_pushL1, bitLenR_R0]; omega)
                        · change StepsDir 2 Dir.left
                            (encGuardedHalf specL ((.L1, c) :: restL) {{2}}>
                              encGuardedHalf specR ((.R0, 0) :: (.RW, 0) :: r2))
                            (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) <{{0}}
                              encGuardedHalf specR (pushR1 6 r2))
                          rw [encR_cons_R0, lb_pow_0_succ 0, list_pow_zero_eq, ListBlank.append,
                            encR_cons_RW, lb_pow_RW_succ 0, list_pow_zero_eq, ListBlank.append,
                            encL_pushL1, encR_pushR1]
                          exact sd_step (sC0R _ _) (sd_one (sD0R _ _))
                    | succ w =>
                        dsimp only [stepStack] at hstep; injection hstep with h; subst h
                        rcases spec_dropZeroPushR1One (restR := (.RW, w + 1) :: r2) hvrR
                          (fun _ _ hc => nomatch hc) with ⟨_, _, _, hv_drop, hlen_drop, hu_drop⟩
                        refine mk_sound_RL 2 rfl rfl
                          ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 hvL, hv_drop⟩) ?_ ?_
                        · have hR := hu_drop_prefix [(.R0, 0)] hu_drop
                          exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 _)
                            (hu_weaken hR (by rw [bitLenR_R0, bitLenR_nil]) (Nat.le_refl _) (fun _ => rfl))
                            (by omega) (by omega) (fun hb => nomatch hb)
                            (fun _ => by
                              change _ ≤ guardedStackBitLen specL (pushL1 1 _) +
                                guardedStackBitLen specR (dropZeroPushR1One ((.RW, w + 1) :: r2))
                              rw [bitLenL_pushL1, bitLenR_R0]; omega)
                        · change StepsDir 2 Dir.left
                            (encGuardedHalf specL ((.L1, c) :: restL) {{2}}>
                              encGuardedHalf specR ((.R0, 0) :: (.RW, w + 1) :: r2))
                            (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) <{{0}}
                              encGuardedHalf specR ((.R1, 5) :: (.RW, w) :: r2))
                          rw [encR_cons_R0, lb_pow_0_succ 0, list_pow_zero_eq, ListBlank.append,
                            encR_cons_RW, lb_pow_RW_succ (w + 1), ← encR_cons_RW,
                            encL_pushL1, encR_cons_R1]
                          exact sd_step (sC0R _ _) (sd_one (sD0R _ _))
          · -- dr = 1
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            refine mk_sound_RL 2 rfl rfl
              ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 hvL, validR_pushR1 1 hvrR⟩) ?_ ?_
            · have hR : HalfUpd specR ((.R0, 1) :: restR) (pushR1 1 restR) 2 1 false := by
                cases restR with
                | nil =>
                    exact hu_weaken (hu_caseA specR [(.R0, 1)] [(.R1, 0)] [])
                      (by rw [bitLenR_R0, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                      (fun hb => nomatch hb)
                | cons f3 r3 =>
                    rcases f3 with ⟨t3, c3⟩
                    cases t3 with
                    | R0 => nomatch hvR
                    | RW =>
                        exact hu_weaken (hu_caseA specR [(.R0, 1)] [(.R1, 0)] ((.RW, c3) :: r3))
                          (by rw [bitLenR_R0, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                          (fun hb => nomatch hb)
                    | R1 =>
                        refine hu_weaken
                          (hu_caseB_grow specR [(.R0, 1)] [] .R1 c3 (c3 + 1) r3 (by decide) (by omega))
                          (by rw [bitLenR_R0, bitLenR_nil]) ?_ (fun hb => nomatch hb)
                        rw [bitLenR_nil]; change 0 + (c3 + 1 - c3) * 1 * 1 ≤ 1; omega
              exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 _) hR (by omega) (by omega)
                (fun hb => nomatch hb) (fun hb => nomatch hb)
            · change StepsDir 2 Dir.left
                (encGuardedHalf specL ((.L1, c) :: restL) {{2}}>
                  encGuardedHalf specR ((.R0, 1) :: restR))
                (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) <{{0}}
                  encGuardedHalf specR (pushR1 1 restR))
              rw [encR_cons_R0, encL_pushL1, encR_pushR1]
              exact sd_step (sC0R _ _) (sd_one (sD0R _ _))
          · -- dr = d + 2
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            have hvr_d : validR ((.R1, 0) :: (.R0, d) :: restR) = true := validR_R0_change_d hvR
            refine mk_sound_RL 2 rfl rfl
              ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 1 hvL, hvr_d⟩) ?_ ?_
            · have hR : HalfUpd specR ([] ++ (.R0, d + 2) :: restR)
                  ([(.R1, 0)] ++ (.R0, d) :: restR) 2 1 true := by
                refine hu_weaken
                  (hu_caseB_peel specR [] [(.R1, 0)] .R0 (d + 2) d restR (by decide) (by omega))
                  ?_ (by rw [bitLenR_R1, bitLenR_nil]) (fun _ => rfl)
                rw [bitLenR_nil]; change 0 + (d + 2 - d) * 1 * 1 ≤ 2; omega
              exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 _) hR (by omega) (by omega)
                (fun hb => nomatch hb)
                (fun _ => by rw [bitLenL_pushL1, bitLenR_R0, bitLenR_R1, bitLenR_R0]; omega)
            · change StepsDir 2 Dir.left
                (encGuardedHalf specL ((.L1, c) :: restL) {{2}}>
                  encGuardedHalf specR ((.R0, d + 2) :: restR))
                (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) <{{0}}
                  encGuardedHalf specR ((.R1, 0) :: (.R0, d) :: restR))
              rw [encR_cons_R0, encL_pushL1, encR_cons_R1, encR_cons_R0,
                show d + 2 + 1 = 2 + (d + 1) by omega, lb_pow_add [0] 2 (d + 1)]
              exact sd_step (sC0R _ _) (sd_one (sD0R _ _))

-- Mode `mBR` helpers & `step_sound_mBR`

private lemma hu_mBR_R1_1 {restR : List (TokR × ℕ)} (hv : validR ((.R1, 1) :: restR) = true) :
    HalfUpd specR ((.R1, 1) :: restR) (pushR0 1 restR) 2 1 false := by
  cases restR with
  | nil =>
      exact hu_weaken (hu_caseA specR [(.R1, 1)] [] [])
        (by rw [bitLenR_R1, bitLenR_nil]) (by rw [bitLenR_nil]; omega) (fun hb => nomatch hb)
  | cons f2 r2 =>
      rcases f2 with ⟨t2, z⟩
      cases t2 with
      | R1 => nomatch hv
      | RW =>
          exact hu_weaken (hu_caseA specR [(.R1, 1)] [(.R0, 0)] ((.RW, z) :: r2))
            (by rw [bitLenR_R1, bitLenR_nil]) (by rw [bitLenR_R0, bitLenR_nil]) (fun hb => nomatch hb)
      | R0 =>
          refine hu_weaken
            (hu_caseB_grow specR [(.R1, 1)] [] .R0 z (z + 1) r2 (by decide) (by omega))
            (by rw [bitLenR_R1, bitLenR_nil]) ?_ (fun hb => nomatch hb)
          rw [bitLenR_nil]; change 0 + (z + 1 - z) * 1 * 1 ≤ 1; omega

private lemma hu_mBR_R1_succ2 (d : ℕ) (restR : List (TokR × ℕ)) :
    HalfUpd specR ((.R1, d + 2) :: restR) (pushR0 1 ((.R1, d) :: restR)) 7 6 true ∧
    guardedStackBitLen specR (pushR0 1 ((.R1, d) :: restR)) =
      (d + 2) + guardedStackBitLen specR restR := by
  refine ⟨?_, by rw [bitLenR_pushR0_ne (xs := (.R1, d) :: restR) 1 (fun h => nomatch h), bitLenR_R1]; omega⟩
  rcases d with _ | _ | _ | _ | dm4
  · refine hu_weaken (hu_caseB_peel specR [] [(.R0, 0)] .R1 2 0 restR (by decide) (by omega))
      (by rw [bitLenR_nil]; change 0 + 2 * 1 * 1 ≤ 7; omega)
      (by rw [bitLenR_R0, bitLenR_nil]; omega) (fun _ => rfl)
  · refine hu_weaken (hu_caseB_peel specR [] [(.R0, 0)] .R1 3 1 restR (by decide) (by omega))
      (by rw [bitLenR_nil]; change 0 + 2 * 1 * 1 ≤ 7; omega)
      (by rw [bitLenR_R0, bitLenR_nil]; omega) (fun _ => rfl)
  · refine hu_weaken (hu_caseB_peel specR [] [(.R0, 0)] .R1 4 2 restR (by decide) (by omega))
      (by rw [bitLenR_nil]; change 0 + 2 * 1 * 1 ≤ 7; omega)
      (by rw [bitLenR_R0, bitLenR_nil]; omega) (fun _ => rfl)
  · refine hu_weaken (hu_caseB_peel specR [] [(.R0, 0)] .R1 5 3 restR (by decide) (by omega))
      (by rw [bitLenR_nil]; change 0 + 2 * 1 * 1 ≤ 7; omega)
      (by rw [bitLenR_R0, bitLenR_nil]; omega) (fun _ => rfl)
  · cases dm4 with
    | zero =>
        change HalfUpd specR ([(.R1, 6)] ++ restR) (pushRW 1 restR) 7 6 true
        exact hu_weaken (hu_pop_pushRW1 [(.R1, 6)] restR)
          (by rw [bitLenR_R1, bitLenR_nil]) (Nat.le_refl _) (fun hb => nomatch hb)
    | succ r' =>
        change HalfUpd specR ([] ++ (.R1, r' + 7) :: restR) ([(.RW, 0)] ++ (.R1, r') :: restR) 7 6 true
        refine hu_weaken
          (hu_caseB_peel specR [] [(.RW, 0)] .R1 (r' + 7) r' restR (by decide) (by omega))
          ?_ (by rw [bitLenR_RW, bitLenR_nil]) (fun _ => rfl)
        rw [bitLenR_nil]; change 0 + (r' + 7 - r') * 1 * 1 ≤ 7; omega

private lemma step_sound_mBR {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hhL : headL .mBR L = true) (hvL : validL L = true) (hvR : validR R = true)
    (hstep : stepStack ⟨.mBR, L, R⟩ = some s') :
    StepSoundConclusion ⟨.mBR, L, R⟩ s' := by
  rcases headL_right_shape (m := .mBR) rfl hhL with ⟨c, restL, rfl⟩
  cases R with
  | nil =>
      dsimp only [stepStack] at hstep; injection hstep with h; subst h
      refine mk_sound_RR 1 rfl rfl
        ((evalValid_iff _).mpr
          ⟨headL_pushL1 .mCR 0 ((.L1, c) :: restL), validL_pushL1 1 hvL, rfl⟩) ?_ ?_
      · exact jblu_RR rfl rfl (by omega) (hu_pushL1 1 _) (hu_id specR [])
          (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega)) (fun hb => nomatch hb)
      · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}> default) [target_tm]⊢^{1}
          (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) {{2}}> default)
        rw [encL_pushL1]
        have h1 := sB0R (encGuardedHalf specL ((.L1, c) :: restL)) default
        rw [zero_cons_default] at h1
        exact ms_step h1.1 rfl
  | cons fr restR =>
      rcases fr with ⟨tr, dr⟩
      cases tr with
      | RW =>
          have hvrR : validR restR = true := validR_tail hvR
          cases dr with
          | zero =>
              dsimp only [stepStack] at hstep; injection hstep with h; subst h
              refine mk_sound_RR 1 rfl rfl
                ((evalValid_iff _).mpr
                  ⟨headL_pushL1 .mCR 0 ((.L1, c) :: restL),
                   validL_pushL1 1 hvL, validR_pushR1 5 hvrR⟩) ?_ ?_
              · have hR : HalfUpd specR ((.RW, 0) :: restR) (pushR1 5 restR) 6 5 false := by
                  cases restR with
                  | nil =>
                      exact hu_weaken (hu_caseA specR [(.RW, 0)] [(.R1, 4)] [])
                        (by rw [bitLenR_RW, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                        (fun hb => nomatch hb)
                  | cons f3 r3 =>
                      rcases f3 with ⟨t3, c3⟩
                      cases t3 with
                      | RW => nomatch hvR
                      | R0 =>
                          exact hu_weaken (hu_caseA specR [(.RW, 0)] [(.R1, 4)] ((.R0, c3) :: r3))
                            (by rw [bitLenR_RW, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                            (fun hb => nomatch hb)
                      | R1 =>
                          refine hu_weaken
                            (hu_caseB_grow specR [(.RW, 0)] [] .R1 c3 (c3 + 5) r3
                              (by decide) (by omega))
                            (by rw [bitLenR_RW, bitLenR_nil]) ?_ (fun hb => nomatch hb)
                          rw [bitLenR_nil]; change 0 + (c3 + 5 - c3) * 1 * 1 ≤ 5; omega
                exact jblu_RR rfl rfl (by omega) (hu_pushL1 1 _) hR (by omega) (by omega)
                  (Or.inr (by rw [bitLenL_pushL1]; omega)) (fun hb => nomatch hb)
              · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                    encGuardedHalf specR ((.RW, 0) :: restR))
                  [target_tm]⊢^{1}
                  (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) {{2}}>
                    encGuardedHalf specR (pushR1 5 restR))
                rw [encR_cons_RW, lb_pow_RW_succ 0, list_pow_zero_eq, ListBlank.append,
                  encL_pushL1, encR_pushR1]
                exact ms_step (sB0R _ _).1 rfl
          | succ d =>
              -- `sweepR1 5 (pushL1 1 L) ((.RW, d) :: restR)` reduces to `finishOdd` in 7 steps!
              dsimp only [stepStack, sweepR1, finishOdd] at hstep; injection hstep with h; subst h
              have hvL1 : validL ((.L1, c + 1) :: restL) = true := validL_pushL1 1 hvL
              have hvL_fin : validL (pushL0One (pushL10s 2 (pushL1 1 ((.L1, c) :: restL)))) = true :=
                validL_pushL0One_pushL10s 2 hvL1
              have hvr_d : validR ((.RW, d) :: restR) = true := by
                rw [validR_RW_change_d d (d + 1) restR]; exact hvR
              rcases spec_dropZeroPushR1One (restR := (.RW, d) :: restR) hvr_d
                (fun _ _ hc => nomatch hc) with ⟨tail_r, henc_d, henc_drop, hv_drop, _, _⟩
              refine mk_sound_RL 7 rfl rfl
                ((evalValid_iff _).mpr ⟨rfl, hvL_fin, hv_drop⟩) ?_ ?_
              · have huL := (hu_pushL10s_pushL1 (k := 1) (by decide) 2 c restL).2
                have hR : HalfUpd specR ((.RW, d + 1) :: restR)
                    (dropZeroPushR1One ((.RW, d) :: restR)) 12 6 true := by
                  cases d with
                  | zero =>
                      -- ((.RW, 1) :: restR) -> pushR1 6 restR
                      cases restR with
                      | nil =>
                          exact hu_weaken (hu_caseA specR [(.RW, 1)] [(.R1, 5)] [])
                            (by rw [bitLenR_RW, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                            (fun hb => nomatch hb)
                      | cons f3 r3 =>
                          rcases f3 with ⟨t3, c3⟩
                          cases t3 with
                          | RW => nomatch hvR
                          | R0 =>
                              exact hu_weaken (hu_caseA specR [(.RW, 1)] [(.R1, 5)] ((.R0, c3) :: r3))
                                (by rw [bitLenR_RW, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                                (fun hb => nomatch hb)
                          | R1 =>
                              refine hu_weaken
                                (hu_caseB_grow specR [(.RW, 1)] [] .R1 c3 (c3 + 6) r3
                                  (by decide) (by omega))
                                (by rw [bitLenR_RW, bitLenR_nil]) ?_ (fun hb => nomatch hb)
                              rw [bitLenR_nil]; change 0 + (c3 + 6 - c3) * 1 * 1 ≤ 6; omega
                  | succ d' =>
                      -- ((.RW, d' + 2) :: restR) -> (.R1, 5) :: (.RW, d') :: restR
                      refine hu_weaken
                        (hu_caseB_peel specR [] [(.R1, 5)] .RW (d' + 2) d' restR
                          (by decide) (by omega))
                        ?_ (by rw [bitLenR_R1, bitLenR_nil]) (fun _ => rfl)
                      rw [bitLenR_nil]; change 0 + (d' + 2 - d') * 1 * 6 ≤ 12; omega
                refine jblu_RL rfl rfl (by omega) huL hR (by omega) (by omega)
                  (fun _ => by
                    change _ < guardedStackBitLen specL (pushL0One (pushL10s 2 ((.L1, c + 1) :: restL)))
                    rw [bitLenL_pushL0One_pushL10s, bitLenL_L1, bitLenL_L1]; omega)
                  (fun _ => by
                    change _ ≤ guardedStackBitLen specL (pushL0One (pushL10s 2 ((.L1, c + 1) :: restL))) +
                      guardedStackBitLen specR (dropZeroPushR1One ((.RW, d) :: restR))
                    rw [bitLenL_pushL0One_pushL10s, bitLenL_L1, bitLenL_L1]
                    cases d with
                    | zero =>
                        change _ ≤ _ + guardedStackBitLen specR (pushR1 6 restR)
                        rw [bitLenR_RW, bitLenR_pushR1]; omega
                    | succ d' =>
                        change _ ≤ _ + guardedStackBitLen specR ((.R1, 5) :: (.RW, d') :: restR)
                        rw [bitLenR_RW, bitLenR_R1, bitLenR_RW]; omega)
              · change StepsDir 7 Dir.left
                  (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                    encGuardedHalf specR ((.RW, d + 1) :: restR))
                  (encGuardedHalf specL (pushL0One (pushL10s 2 ((.L1, c + 1) :: restL))) <{{0}}
                    encGuardedHalf specR (dropZeroPushR1One ((.RW, d) :: restR)))
                rw [encR_cons_RW, lb_pow_RW_succ (d + 1), ← encR_cons_RW, henc_d, henc_drop,
                  encL_pushL0One_pushL10s 2 (c + 1) restL, encL_cons_L1, encL_cons_L1,
                  lb_pow_1_succ (c + 1)]
                exact sd_step (sB0R _ _) <|
                  sd_step (sC1R _ _) <|
                  sd_step (sD1R _ _) <|
                  sd_step (sC1R _ _) <|
                  sd_step (sD1R _ _) <|
                  sd_step (sC1R _ _) <|
                  sd_one (sD0R _ _)
      | R0 =>
          have hvrR : validR restR = true := validR_tail hvR
          rcases dr with _ | _ | _ | d
          · -- dr = 0
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            refine mk_sound_RR 1 rfl rfl
              ((evalValid_iff _).mpr
                ⟨headL_pushL1 .mCR 0 ((.L1, c) :: restL), validL_pushL1 1 hvL, hvrR⟩) ?_ ?_
            · exact jblu_RR rfl rfl (by omega) (hu_pushL1 1 _)
                (by simpa [bitLenR_R0, bitLenR_nil] using hu_caseA specR [(.R0, 0)] [] restR)
                (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega)) (fun hb => nomatch hb)
            · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                  encGuardedHalf specR ((.R0, 0) :: restR))
                [target_tm]⊢^{1}
                (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) {{2}}> encGuardedHalf specR restR)
              rw [encR_cons_R0, encL_pushL1]
              exact ms_step (sB0R _ _).1 rfl
          · -- dr = 1
            cases restR with
            | nil => nomatch hstep
            | cons f2 r2 =>
                rcases f2 with ⟨t2, b⟩
                cases t2 with
                | R0 => nomatch hstep
                | R1 =>
                    dsimp only [stepStack] at hstep; injection hstep with h; subst h
                    have hvr2 : validR r2 = true := validR_tail hvrR
                    have hno : ∀ c' r', r2 ≠ (.R1, c') :: r' := validR_after_R1 hvrR
                    have hpre : (evalStackCfg ⟨.mBR, (.L1, c) :: restL, [(.R0, 1), (.R1, b)] ++ r2⟩)
                        [target_tm]⊢^{3}
                        (encGuardedHalf specL (pushL1 3 ((.L1, c) :: restL)) {{2}}>
                          ((([1] : List (Fin 2)) ^ b) +> encGuardedHalf specR r2)) := by
                      change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                          encGuardedHalf specR ((.R0, 1) :: (.R1, b) :: r2))
                        [target_tm]⊢^{3} _
                      rw [encR_cons_R0, lb_pow_0_succ 1, lb_pow_0_succ 0, list_pow_zero_eq,
                        ListBlank.append, encR_cons_R1, lb_pow_1_succ b, encL_pushL1]
                      exact ms_step (sB0R _ _).1 (ms_step (sC0R _ _).1 (ms_step (sD1R _ _).1 rfl))
                    exact sweepR1_sound (m := .mBR) (uR := [(.R0, 1), (.R1, b)]) (k := 3)
                      (ones := b) (n_pre := 3) rfl hvL hvr2 hno (by decide) (by omega) (by omega)
                      (by rw [bitLenR_R0, bitLenR_R1, bitLenR_nil]; omega) (Nat.le_refl 3) hpre
                | RW =>
                    cases b with
                    | zero =>
                        dsimp only [stepStack] at hstep; injection hstep with h; subst h
                        rcases spec_dropZeroPushR1One (restR := (.RW, 0) :: r2) hvrR
                          (fun _ _ hc => nomatch hc) with ⟨_, _, _, hv_drop, hlen_drop, hu_drop⟩
                        refine mk_sound_RL 3 rfl rfl
                          ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 hvL, hv_drop⟩) ?_ ?_
                        · have hR := hu_drop_prefix [(.R0, 1)] hu_drop
                          exact jblu_RL rfl rfl (by omega) (hu_pushL1 2 _)
                            (hu_weaken hR (by rw [bitLenR_R0, bitLenR_nil]) (Nat.le_refl _) (fun _ => rfl))
                            (by omega) (by omega) (fun hb => nomatch hb)
                            (fun _ => by
                              change _ ≤ guardedStackBitLen specL (pushL1 2 _) +
                                guardedStackBitLen specR (dropZeroPushR1One ((.RW, 0) :: r2))
                              rw [bitLenL_pushL1, bitLenR_R0]; omega)
                        · change StepsDir 3 Dir.left
                            (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                              encGuardedHalf specR ((.R0, 1) :: (.RW, 0) :: r2))
                            (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) <{{0}}
                              encGuardedHalf specR (pushR1 6 r2))
                          rw [encR_cons_R0, lb_pow_0_succ 1, lb_pow_0_succ 0, list_pow_zero_eq,
                            ListBlank.append, encR_cons_RW, lb_pow_RW_succ 0, list_pow_zero_eq,
                            ListBlank.append, encL_pushL1, encR_pushR1]
                          exact sd_step (sB0R _ _) (sd_step (sC0R _ _) (sd_one (sD0R _ _)))
                    | succ w =>
                        dsimp only [stepStack] at hstep; injection hstep with h; subst h
                        rcases spec_dropZeroPushR1One (restR := (.RW, w + 1) :: r2) hvrR
                          (fun _ _ hc => nomatch hc) with ⟨_, _, _, hv_drop, hlen_drop, hu_drop⟩
                        refine mk_sound_RL 3 rfl rfl
                          ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 hvL, hv_drop⟩) ?_ ?_
                        · have hR := hu_drop_prefix [(.R0, 1)] hu_drop
                          exact jblu_RL rfl rfl (by omega) (hu_pushL1 2 _)
                            (hu_weaken hR (by rw [bitLenR_R0, bitLenR_nil]) (Nat.le_refl _) (fun _ => rfl))
                            (by omega) (by omega) (fun hb => nomatch hb)
                            (fun _ => by
                              change _ ≤ guardedStackBitLen specL (pushL1 2 _) +
                                guardedStackBitLen specR (dropZeroPushR1One ((.RW, w + 1) :: r2))
                              rw [bitLenL_pushL1, bitLenR_R0]; omega)
                        · change StepsDir 3 Dir.left
                            (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                              encGuardedHalf specR ((.R0, 1) :: (.RW, w + 1) :: r2))
                            (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) <{{0}}
                              encGuardedHalf specR ((.R1, 5) :: (.RW, w) :: r2))
                          rw [encR_cons_R0, lb_pow_0_succ 1, lb_pow_0_succ 0, list_pow_zero_eq,
                            ListBlank.append, encR_cons_RW, lb_pow_RW_succ (w + 1), ← encR_cons_RW,
                            encL_pushL1, encR_cons_R1]
                          exact sd_step (sB0R _ _) (sd_step (sC0R _ _) (sd_one (sD0R _ _)))
          · -- dr = 2
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            refine mk_sound_RL 3 rfl rfl
              ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 hvL, validR_pushR1 1 hvrR⟩) ?_ ?_
            · have hR : HalfUpd specR ((.R0, 2) :: restR) (pushR1 1 restR) 3 1 false := by
                cases restR with
                | nil =>
                    exact hu_weaken (hu_caseA specR [(.R0, 2)] [(.R1, 0)] [])
                      (by rw [bitLenR_R0, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                      (fun hb => nomatch hb)
                | cons f3 r3 =>
                    rcases f3 with ⟨t3, c3⟩
                    cases t3 with
                    | R0 => nomatch hvR
                    | RW =>
                        exact hu_weaken (hu_caseA specR [(.R0, 2)] [(.R1, 0)] ((.RW, c3) :: r3))
                          (by rw [bitLenR_R0, bitLenR_nil]) (by rw [bitLenR_R1, bitLenR_nil])
                          (fun hb => nomatch hb)
                    | R1 =>
                        refine hu_weaken
                          (hu_caseB_grow specR [(.R0, 2)] [] .R1 c3 (c3 + 1) r3 (by decide) (by omega))
                          (by rw [bitLenR_R0, bitLenR_nil]) ?_ (fun hb => nomatch hb)
                        rw [bitLenR_nil]; change 0 + (c3 + 1 - c3) * 1 * 1 ≤ 1; omega
              exact jblu_RL rfl rfl (by omega) (hu_pushL1 2 _) hR (by omega) (by omega)
                (fun hb => nomatch hb) (fun hb => nomatch hb)
            · change StepsDir 3 Dir.left
                (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                  encGuardedHalf specR ((.R0, 2) :: restR))
                (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) <{{0}}
                  encGuardedHalf specR (pushR1 1 restR))
              rw [encR_cons_R0, encL_pushL1, encR_pushR1]
              exact sd_step (sB0R _ _) (sd_step (sC0R _ _) (sd_one (sD0R _ _)))
          · -- dr = d + 3
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            have hvr_d : validR ((.R1, 0) :: (.R0, d) :: restR) = true := validR_R0_change_d hvR
            refine mk_sound_RL 3 rfl rfl
              ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 2 hvL, hvr_d⟩) ?_ ?_
            · have hR : HalfUpd specR ([] ++ (.R0, d + 3) :: restR)
                  ([(.R1, 0)] ++ (.R0, d) :: restR) 3 1 true := by
                refine hu_weaken
                  (hu_caseB_peel specR [] [(.R1, 0)] .R0 (d + 3) d restR (by decide) (by omega))
                  ?_ (by rw [bitLenR_R1, bitLenR_nil]) (fun _ => rfl)
                rw [bitLenR_nil]; change 0 + (d + 3 - d) * 1 * 1 ≤ 3; omega
              exact jblu_RL rfl rfl (by omega) (hu_pushL1 2 _) hR (by omega) (by omega)
                (fun hb => nomatch hb)
                (fun _ => by rw [bitLenL_pushL1, bitLenR_R0, bitLenR_R1, bitLenR_R0]; omega)
            · change StepsDir 3 Dir.left
                (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                  encGuardedHalf specR ((.R0, d + 3) :: restR))
                (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) <{{0}}
                  encGuardedHalf specR ((.R1, 0) :: (.R0, d) :: restR))
              rw [encR_cons_R0, encL_pushL1, encR_cons_R1, encR_cons_R0,
                show d + 3 + 1 = 3 + (d + 1) by omega, lb_pow_add [0] 3 (d + 1)]
              exact sd_step (sB0R _ _) (sd_step (sC0R _ _) (sd_one (sD0R _ _)))
      | R1 =>
          have hvrR : validR restR = true := validR_tail hvR
          rcases dr with _ | _ | d
          · -- dr = 0
            cases restR with
            | nil =>
                dsimp only [stepStack] at hstep; injection hstep with h; subst h
                refine mk_sound_RR 2 rfl rfl
                  ((evalValid_iff _).mpr
                    ⟨headL_pushL1 .mFR 1 ((.L1, c) :: restL), validL_pushL1 2 hvL, rfl⟩) ?_ ?_
                · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 _)
                    (by simpa [bitLenR_R1, bitLenR_nil] using hu_caseA specR [(.R1, 0)] [] [])
                    (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega)) (fun hb => nomatch hb)
                · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}> encGuardedHalf specR [(.R1, 0)])
                    [target_tm]⊢^{2}
                    (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) {{5}}> default)
                  rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append, encR_nil,
                    encL_pushL1]
                  have h1 := sB1R (encGuardedHalf specL ((.L1, c) :: restL)) default
                  have h2 := sE0R ((1 : Fin 2) >> encGuardedHalf specL ((.L1, c) :: restL)) default
                  rw [zero_cons_default] at h2
                  exact ms_step h1.1 (ms_step h2.1 rfl)
            | cons f2 r2 =>
                rcases f2 with ⟨t2, rd⟩
                cases t2 with
                | RW => nomatch hstep
                | R1 => nomatch hstep
                | R0 =>
                    have hvr2 : validR r2 = true := validR_tail hvrR
                    rcases rd with _ | _ | _ | _ | _ | rdm5
                    · -- rd = 0
                      dsimp only [stepStack] at hstep; injection hstep with h; subst h
                      refine mk_sound_RR 2 rfl rfl
                        ((evalValid_iff _).mpr
                          ⟨headL_pushL1 .mFR 1 ((.L1, c) :: restL), validL_pushL1 2 hvL, hvr2⟩) ?_ ?_
                      · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 _)
                          (by simpa [bitLenR_R1, bitLenR_R0, bitLenR_nil] using
                            hu_caseA specR [(.R1, 0), (.R0, 0)] [] r2)
                          (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega))
                          (fun hb => nomatch hb)
                      · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                            encGuardedHalf specR ((.R1, 0) :: (.R0, 0) :: r2))
                          [target_tm]⊢^{2}
                          (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) {{5}}>
                            encGuardedHalf specR r2)
                        rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append,
                          encR_cons_R0, encL_pushL1]
                        exact ms_step (sB1R _ _).1 (ms_step (sE0R _ _).1 rfl)
                    · -- rd = 1 (fixed constant -> Case A)
                      dsimp only [stepStack] at hstep; injection hstep with h; subst h
                      refine mk_sound_RR 2 rfl rfl
                        ((evalValid_iff _).mpr
                          ⟨headL_pushL1 .mFR 1 ((.L1, c) :: restL),
                           validL_pushL1 2 hvL, validR_R0_change_d hvrR⟩) ?_ ?_
                      · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 _)
                          (by simpa [bitLenR_R1, bitLenR_R0, bitLenR_nil] using
                            hu_caseA specR [(.R1, 0), (.R0, 1)] [(.R0, 0)] r2)
                          (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega))
                          (fun hb => nomatch hb)
                      · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                            encGuardedHalf specR ((.R1, 0) :: (.R0, 1) :: r2))
                          [target_tm]⊢^{2}
                          (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) {{5}}>
                            encGuardedHalf specR ((.R0, 0) :: r2))
                        rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append,
                          encR_cons_R0, encR_cons_R0, encL_pushL1]
                        exact ms_step (sB1R _ _).1 (ms_step (sE0R _ _).1 rfl)
                    · -- rd = 2 (fixed constant -> Case A)
                      dsimp only [stepStack] at hstep; injection hstep with h; subst h
                      refine mk_sound_RR 2 rfl rfl
                        ((evalValid_iff _).mpr
                          ⟨headL_pushL1 .mFR 1 ((.L1, c) :: restL),
                           validL_pushL1 2 hvL, validR_R0_change_d hvrR⟩) ?_ ?_
                      · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 _)
                          (by simpa [bitLenR_R1, bitLenR_R0, bitLenR_nil] using
                            hu_caseA specR [(.R1, 0), (.R0, 2)] [(.R0, 1)] r2)
                          (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega))
                          (fun hb => nomatch hb)
                      · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                            encGuardedHalf specR ((.R1, 0) :: (.R0, 2) :: r2))
                          [target_tm]⊢^{2}
                          (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) {{5}}>
                            encGuardedHalf specR ((.R0, 1) :: r2))
                        rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append,
                          encR_cons_R0, encR_cons_R0, encL_pushL1]
                        exact ms_step (sB1R _ _).1 (ms_step (sE0R _ _).1 rfl)
                    · -- rd = 3 (fixed constant -> Case A)
                      dsimp only [stepStack] at hstep; injection hstep with h; subst h
                      refine mk_sound_RR 2 rfl rfl
                        ((evalValid_iff _).mpr
                          ⟨headL_pushL1 .mFR 1 ((.L1, c) :: restL),
                           validL_pushL1 2 hvL, validR_R0_change_d hvrR⟩) ?_ ?_
                      · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 _)
                          (by simpa [bitLenR_R1, bitLenR_R0, bitLenR_nil] using
                            hu_caseA specR [(.R1, 0), (.R0, 3)] [(.R0, 2)] r2)
                          (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega))
                          (fun hb => nomatch hb)
                      · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                            encGuardedHalf specR ((.R1, 0) :: (.R0, 3) :: r2))
                          [target_tm]⊢^{2}
                          (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) {{5}}>
                            encGuardedHalf specR ((.R0, 2) :: r2))
                        rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append,
                          encR_cons_R0, encR_cons_R0, encL_pushL1]
                        exact ms_step (sB1R _ _).1 (ms_step (sE0R _ _).1 rfl)
                    · -- rd = 4 (fixed constant -> Case A)
                      dsimp only [stepStack] at hstep; injection hstep with h; subst h
                      refine mk_sound_RR 2 rfl rfl
                        ((evalValid_iff _).mpr
                          ⟨headL_pushL1 .mFR 1 ((.L1, c) :: restL),
                           validL_pushL1 2 hvL, validR_R0_change_d hvrR⟩) ?_ ?_
                      · exact jblu_RR rfl rfl (by omega) (hu_pushL1 2 _)
                          (by simpa [bitLenR_R1, bitLenR_R0, bitLenR_nil] using
                            hu_caseA specR [(.R1, 0), (.R0, 4)] [(.R0, 3)] r2)
                          (by omega) (by omega) (Or.inr (by rw [bitLenL_pushL1]; omega))
                          (fun hb => nomatch hb)
                      · change (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                            encGuardedHalf specR ((.R1, 0) :: (.R0, 4) :: r2))
                          [target_tm]⊢^{2}
                          (encGuardedHalf specL (pushL1 2 ((.L1, c) :: restL)) {{5}}>
                            encGuardedHalf specR ((.R0, 3) :: r2))
                        rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append,
                          encR_cons_R0, encR_cons_R0, encL_pushL1]
                        exact ms_step (sB1R _ _).1 (ms_step (sE0R _ _).1 rfl)
                    · -- rd = rdm5 + 5
                      cases rdm5 with
                      | zero =>
                          dsimp only [stepStack] at hstep; injection hstep with h; subst h
                          refine mk_sound_RL 7 rfl rfl
                            ((evalValid_iff _).mpr
                              ⟨rfl, validL_pushL1 6 hvL, validR_pushR1 1 hvr2⟩) ?_ ?_
                          · have hR : HalfUpd specR ((.R1, 0) :: (.R0, 5) :: r2) (pushR1 1 r2)
                                7 1 false := by
                              cases r2 with
                              | nil =>
                                  exact hu_weaken (hu_caseA specR [(.R1, 0), (.R0, 5)] [(.R1, 0)] [])
                                    (by rw [bitLenR_R1, bitLenR_R0, bitLenR_nil])
                                    (by rw [bitLenR_R1, bitLenR_nil]) (fun hb => nomatch hb)
                              | cons f3 r3 =>
                                  rcases f3 with ⟨t3, c3⟩
                                  cases t3 with
                                  | R0 => nomatch hvrR
                                  | RW =>
                                      exact hu_weaken
                                        (hu_caseA specR [(.R1, 0), (.R0, 5)] [(.R1, 0)] ((.RW, c3) :: r3))
                                        (by rw [bitLenR_R1, bitLenR_R0, bitLenR_nil])
                                        (by rw [bitLenR_R1, bitLenR_nil]) (fun hb => nomatch hb)
                                  | R1 =>
                                      refine hu_weaken
                                        (hu_caseB_grow specR [(.R1, 0), (.R0, 5)] [] .R1 c3 (c3 + 1) r3
                                          (by decide) (by omega))
                                        (by rw [bitLenR_R1, bitLenR_R0, bitLenR_nil]) ?_
                                        (fun hb => nomatch hb)
                                      rw [bitLenR_nil]; change 0 + (c3 + 1 - c3) * 1 * 1 ≤ 1; omega
                            exact jblu_RL rfl rfl (by omega) (hu_pushL1 6 _) hR (by omega) (by omega)
                              (fun hb => nomatch hb) (fun hb => nomatch hb)
                          · change StepsDir 7 Dir.left
                              (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                                encGuardedHalf specR ((.R1, 0) :: (.R0, 5) :: r2))
                              (encGuardedHalf specL (pushL1 6 ((.L1, c) :: restL)) <{{0}}
                                encGuardedHalf specR (pushR1 1 r2))
                            rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append,
                              encR_cons_R0, encL_pushL1, encR_pushR1]
                            exact sd_step (sB1R _ _) (sd_step (sE0R _ _) (sd_step (sF0R _ _)
                              (sd_step (sA0R _ _) (sd_step (sB0R _ _) (sd_step (sC0R _ _)
                                (sd_one (sD0R _ _)))))))
                      | succ rd' =>
                          dsimp only [stepStack] at hstep; injection hstep with h; subst h
                          have hvr_rd : validR ((.R1, 0) :: (.R0, rd') :: r2) = true :=
                            validR_R0_change_d hvrR
                          refine mk_sound_RL 7 rfl rfl
                            ((evalValid_iff _).mpr ⟨rfl, validL_pushL1 6 hvL, hvr_rd⟩) ?_ ?_
                          · have hR : HalfUpd specR ([(.R1, 0)] ++ (.R0, rd' + 6) :: r2)
                                ([(.R1, 0)] ++ (.R0, rd') :: r2) 7 1 true := by
                              refine hu_weaken
                                (hu_caseB_peel specR [(.R1, 0)] [(.R1, 0)] .R0 (rd' + 6) rd' r2
                                  (by decide) (by omega))
                                ?_ (by rw [bitLenR_R1, bitLenR_nil]) (fun _ => rfl)
                              rw [bitLenR_R1, bitLenR_nil]
                              change 1 + (rd' + 6 - rd') * 1 * 1 ≤ 7; omega
                            exact jblu_RL rfl rfl (by omega) (hu_pushL1 6 _) hR (by omega) (by omega)
                              (fun hb => nomatch hb)
                              (fun _ => by
                                rw [bitLenL_pushL1, bitLenR_R1, bitLenR_R0, bitLenR_R1, bitLenR_R0]
                                omega)
                          · change StepsDir 7 Dir.left
                              (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                                encGuardedHalf specR ((.R1, 0) :: (.R0, rd' + 6) :: r2))
                              (encGuardedHalf specL (pushL1 6 ((.L1, c) :: restL)) <{{0}}
                                encGuardedHalf specR ((.R1, 0) :: (.R0, rd') :: r2))
                            rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append,
                              encR_cons_R0, encL_pushL1, encR_cons_R1, encR_cons_R0,
                              show rd' + 6 + 1 = 6 + (rd' + 1) by omega, lb_pow_add [0] 6 (rd' + 1)]
                            exact sd_step (sB1R _ _) (sd_step (sE0R _ _) (sd_step (sF0R _ _)
                              (sd_step (sA0R _ _) (sd_step (sB0R _ _) (sd_step (sC0R _ _)
                                (sd_one (sD0R _ _)))))))
          · -- dr = 1
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            refine mk_sound_RL 2 rfl rfl
              ((evalValid_iff _).mpr
                ⟨rfl, validL_pushL1 1 hvL, validR_pushR0 1 hvrR⟩) ?_ ?_
            · exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 _) (hu_mBR_R1_1 hvR)
                (by omega) (by omega) (fun hb => nomatch hb) (fun hb => nomatch hb)
            · change StepsDir 2 Dir.left
                (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                  encGuardedHalf specR ((.R1, 1) :: restR))
                (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) <{{4}}
                  encGuardedHalf specR (pushR0 1 restR))
              rw [encR_cons_R1, encL_pushL1, encR_pushR0]
              exact sd_step (sB1R _ _) (sd_one (sE1R _ _))
          · -- dr = d + 2
            dsimp only [stepStack] at hstep; injection hstep with h; subst h
            have hvr_d : validR ((.R1, d) :: restR) = true := by
              rw [validR_R1_change_d d (d + 2) restR]; exact hvR
            rcases hu_mBR_R1_succ2 d restR with ⟨hR, hlenR⟩
            refine mk_sound_RL 2 rfl rfl
              ((evalValid_iff _).mpr
                ⟨rfl, validL_pushL1 1 hvL, validR_pushR0 1 hvr_d⟩) ?_ ?_
            · exact jblu_RL rfl rfl (by omega) (hu_pushL1 1 _) hR (by omega) (by omega)
                (fun hb => nomatch hb)
                (fun _ => by rw [bitLenL_pushL1, bitLenR_R1, hlenR]; omega)
            · change StepsDir 2 Dir.left
                (encGuardedHalf specL ((.L1, c) :: restL) {{1}}>
                  encGuardedHalf specR ((.R1, d + 2) :: restR))
                (encGuardedHalf specL (pushL1 1 ((.L1, c) :: restL)) <{{4}}
                  encGuardedHalf specR (pushR0 1 ((.R1, d) :: restR)))
              rw [encR_cons_R1, lb_pow_1_succ (d + 2), lb_pow_1_succ (d + 1), ← encR_cons_R1,
                encL_pushL1, encR_pushR0]
              exact sd_step (sB1R _ _) (sd_one (sE1R _ _))

-- Top-Level Section 6 Theorems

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
  rintro ⟨m, L, R⟩ s' hv hstep
  rcases (evalValid_iff ⟨m, L, R⟩).mp hv with ⟨hhL, hvL, hvR⟩
  cases m with
  | mAL => exact step_sound_mAL hvL hvR hstep
  | mEL => exact step_sound_mEL hvL hvR hstep
  | mFR => exact step_sound_mFR hvL hvR hstep
  | mCR => exact step_sound_mCR hhL hvL hvR hstep
  | mBR => exact step_sound_mBR hhL hvL hvR hstep

private lemma step_F1_isNone (l r : ListBlank (Fin 2)) :
    (step target_tm (l {{5}}> ((1 : Fin 2) >> r))).isNone = true := by
  simp only [ListBlank.head_cons, ListBlank.tail_cons, step, target_tm]
  rfl

theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  rintro ⟨m, L, R⟩ hv hnone
  rcases (evalValid_iff ⟨m, L, R⟩).mp hv with ⟨_, _, hvR⟩
  cases m with
  | mAL =>
      cases L with
      | nil => nomatch hnone
      | cons f r =>
          rcases f with ⟨t, d⟩
          cases t <;> cases d <;> nomatch hnone
  | mEL =>
      cases L with
      | nil => nomatch hnone
      | cons f restL =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 => nomatch hnone
          | L1 => nomatch hnone
          | LW =>
              cases R with
              | nil => cases d <;> nomatch hnone
              | cons fr restR =>
                  rcases fr with ⟨tr, zr⟩
                  cases tr with
                  | R1 => cases d <;> nomatch hnone
                  | RW => cases d <;> nomatch hnone
                  | R0 =>
                      rcases zr with _ | _ | _ | _ | zm4
                      · cases d <;> nomatch hnone
                      · cases d <;> nomatch hnone
                      · cases d <;> nomatch hnone
                      · cases d <;> nomatch hnone
                      · cases zm4 <;> nomatch hnone
  | mFR =>
      cases R with
      | nil => nomatch hnone
      | cons fr restR =>
          rcases fr with ⟨tr, dr⟩
          cases tr with
          | R1 =>
              refine ⟨0, evalStackCfg ⟨.mFR, L, (.R1, dr) :: restR⟩, by decide, rfl, ?_⟩
              change (step target_tm
                (encGuardedHalf specL L {{5}}> encGuardedHalf specR ((.R1, dr) :: restR))).isNone = true
              rw [encR_cons_R1, lb_pow_1_succ dr]
              exact step_F1_isNone _ _
          | RW => cases dr <;> nomatch hnone
          | R0 =>
              rcases dr with _ | _ | _ | _ | dm4
              · cases restR with
                | nil => nomatch hvR
                | cons f2 r2 =>
                    rcases f2 with ⟨t2, w⟩
                    cases t2 with
                    | R0 => nomatch hvR
                    | R1 => nomatch hnone
                    | RW => cases w <;> nomatch hnone
              · nomatch hnone
              · nomatch hnone
              · nomatch hnone
              · cases dm4 <;> nomatch hnone
  | mCR =>
      cases R with
      | nil => nomatch hnone
      | cons fr restR =>
          rcases fr with ⟨tr, dr⟩
          cases tr with
          | RW => nomatch hnone
          | R1 => nomatch hnone
          | R0 =>
              rcases dr with _ | _ | d
              · cases restR with
                | nil => nomatch hvR
                | cons f2 r2 =>
                    rcases f2 with ⟨t2, b⟩
                    cases t2 with
                    | R0 => nomatch hvR
                    | R1 => nomatch hnone
                    | RW => cases b <;> nomatch hnone
              · nomatch hnone
              · nomatch hnone
  | mBR =>
      cases R with
      | nil => nomatch hnone
      | cons fr restR =>
          rcases fr with ⟨tr, dr⟩
          cases tr with
          | RW => cases dr <;> nomatch hnone
          | R0 =>
              rcases dr with _ | _ | _ | d
              · nomatch hnone
              · cases restR with
                | nil => nomatch hvR
                | cons f2 r2 =>
                    rcases f2 with ⟨t2, b⟩
                    cases t2 with
                    | R0 => nomatch hvR
                    | R1 => nomatch hnone
                    | RW => cases b <;> nomatch hnone
              · nomatch hnone
              · nomatch hnone
          | R1 =>
              rcases dr with _ | _ | d
              · cases restR with
                | nil => nomatch hnone
                | cons f2 r2 =>
                    rcases f2 with ⟨t2, rd⟩
                    cases t2 with
                    | R1 => nomatch hvR
                    | R0 =>
                        rcases rd with _ | _ | _ | _ | _ | rdm5
                        · nomatch hnone
                        · nomatch hnone
                        · nomatch hnone
                        · nomatch hnone
                        · nomatch hnone
                        · cases rdm5 <;> nomatch hnone
                    | RW =>
                        refine ⟨2,
                          (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL L) {{5}}>
                            ((1 : Fin 2) >> (([1, 1, 1, 1] : List (Fin 2)) +>
                              ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ rd) +>
                                encGuardedHalf specR r2)))),
                          by decide, ?_, step_F1_isNone _ _⟩
                        change (encGuardedHalf specL L {{1}}>
                            encGuardedHalf specR ((.R1, 0) :: (.RW, rd) :: r2))
                          [target_tm]⊢^{2} _
                        rw [encR_cons_R1, lb_pow_1_succ 0, list_pow_zero_eq, ListBlank.append,
                          encR_cons_RW, lb_pow_RW_succ rd]
                        exact ms_step (sB1R _ _).1 (ms_step (sE0R _ _).1 rfl)
              · nomatch hnone
              · nomatch hnone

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
  refine ⟨fun D => ⟨.mAL, [(.L1, D)], []⟩, ?_⟩
  intro D
  dsimp only
  have hv : evalOneSidedValid guardSpec ⟨.mAL, [(.L1, D)], []⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, validL_pushL1 (D + 1) (xs := []) rfl, rfl⟩
  refine ⟨hv, ?_⟩
  refine ⟨⟨.mAL, [], [(.R1, D)]⟩, ?_⟩
  refine ⟨D + 1, rfl, Nat.le_refl _, ?_, ?_, ?_, ?_,
    Or.inl ⟨[(.L1, D)], [], [], rfl, rfl, by rw [bitLenL_nil, bitLenL_L1, bitLenL_nil]; omega⟩⟩
  · exact jblu_LL (m := .mAL) (m' := .mAL) rfl rfl (by omega)
      (by simpa [bitLenL_L1, bitLenL_nil] using hu_caseA specL [(.L1, D)] [] [])
      (hu_pushR1 (D + 1) []) (by omega) (by omega)
      (Or.inr (by rw [bitLenR_nil, bitLenR_R1, bitLenR_nil]; omega)) (fun hb => nomatch hb)
  · intro h; nomatch h
  · intro _ h; nomatch h
  · change (encGuardedHalf specL [(.L1, D)] <{{0}} default) [target_tm]⊢^{D + 1}
      (default <{{0}} encGuardedHalf specR [(.R1, D)])
    rw [encL_cons_L1, encL_nil, encR_cons_R1, encR_nil]
    exact (sweep_A_1s D default default).2.1

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 4, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .LW, .RW,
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


-- END GOAL STATEMENT


/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` admits a verified `HasOneSidedWordStackReduction`. -/
theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target :=
  target_eq_target_tm ▸ has_one_sided_word_stack_reduction_tm

end BusyBeaver.M_1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RAHHH
