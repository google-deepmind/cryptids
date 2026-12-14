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
# Busy Beaver Machine `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LBHHH_1LA0LA

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 5, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 1, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 4, 1 => none
  | 5, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 5, 1 => some (some 0, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- ============================================================================

inductive StackMode
  | mBR0
  | mBR1
  | mDR
  | mFL
  | mCL
  | mEL
  deriving DecidableEq, Repr

inductive TokL
  | z
  | o
  | w
  deriving DecidableEq, Repr

inductive TokR
  | o
  | r10
  | rw
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | .mBR0, [] => false
  | _, _ => true

def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | .mBR1, [] => false
  | .mFL, [] => false
  | .mCL, [] => false
  | .mEL, [] => false
  | _, _ => true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.z, _), (.z, _), _ => false
  | (.o, _), (.o, _), _ => false
  | (.w, _), (.w, _), _ => false
  | (.z, _), (.w, _), _ => false
  | (.z, (⟨0, _⟩, _)), (.o, (⟨4, _⟩, _)), _ => false
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.z, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.o, _), (.o, _), _ => false
  | (.r10, _), (.r10, _), _ => false
  | (.rw, _), (.rw, _), _ => false
  | (.o, (⟨_ + 1, _⟩, _)), (.r10, (⟨_ + 1, _⟩, _)), _ => false
  | _, _, _ => true

def tailOkR : (TokR × WordStackCountTag) → Bool
  | (.o, _) => false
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

def pushO (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.o, d) :: rest => (.o, d + k + 1) :: rest
  | xs => (.o, k) :: xs

def pushW (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.w, d) :: rest => (.w, d + k + 1) :: rest
  | xs => (.w, k) :: xs

def pushZ (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.z, d) :: rest => (.z, d + k + 1) :: rest
  | (.w, 0) :: rest => (.z, k + 1) :: pushO 4 rest
  | (.w, d + 1) :: rest => (.z, k + 1) :: (.o, 4) :: (.w, d) :: rest
  | (.o, d) :: rest =>
      match k with
      | 0 =>
          match d with
          | 4 => pushW 0 rest
          | d' + 5 => (.w, 0) :: (.o, d') :: rest
          | _ => (.z, 0) :: (.o, d) :: rest
      | k' + 1 => (.z, k' + 1) :: (.o, d) :: rest

def pushR10 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.r10, d) :: rest => (.r10, d + k + 1) :: rest
  | xs => (.r10, k) :: xs

def pushRW (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.rw, d) :: rest => (.rw, d + k + 1) :: rest
  | xs => (.rw, k) :: xs

def bumpR (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] =>
      match k with
      | 0 => [(.r10, 0)]
      | k' + 1 => [(.o, k'), (.r10, 0)]
  | (.o, d0) :: rest =>
      match rest with
      | (.r10, e + 1) :: rest2 =>
          let tail_rw :=
            match e with
            | 0 => pushRW 0 rest2
            | e' + 1 => (.rw, 0) :: (.r10, e') :: rest2
          match d0 + k with
          | 0 => tail_rw
          | m + 1 => (.o, m) :: tail_rw
      | _ => (.o, d0 + k + 1) :: rest
  | (.r10, d0) :: rest =>
      match k, d0 with
      | k' + 1, e + 1 =>
          let tail_rw :=
            match e with
            | 0 => pushRW 0 rest
            | e' + 1 => (.rw, 0) :: (.r10, e') :: rest
          match k' with
          | 0 => tail_rw
          | m + 1 => (.o, m) :: tail_rw
      | _, _ => (.o, k) :: (.r10, d0) :: rest
  | (.rw, d0) :: rest => (.o, k) :: (.rw, d0) :: rest

def sweepOnesFL (ones : ℕ) (restL : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  let q := ones / 2
  let rMid :=
    match q with
    | 0 => R
    | q' + 1 => pushR10 q' R
  if ones % 2 == 0 then
    ⟨.mFL, restL, rMid⟩
  else
    match restL with
    | [] => ⟨.mBR0, [(.o, 0)], rMid⟩
    | (.z, 0) :: rest2 => ⟨.mBR0, pushO 0 rest2, rMid⟩
    | (.z, d1 + 1) :: rest2 => ⟨.mBR0, pushO 0 (pushZ d1 rest2), rMid⟩
    | (.w, 0) :: rest2 => ⟨.mBR0, pushO 5 rest2, rMid⟩
    | (.w, d1 + 1) :: rest2 => ⟨.mBR0, (.o, 5) :: (.w, d1) :: rest2, rMid⟩
    | (.o, d1) :: rest2 => ⟨.mBR0, pushO 0 ((.o, d1) :: rest2), rMid⟩

def stepEL (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match L with
  | [] => some ⟨.mBR1, [(.o, 0)], bumpR 3 R⟩
  | (.o, _) :: _ => none
  | (.w, 0) :: restL => some ⟨.mBR1, pushO 4 restL, bumpR 0 R⟩
  | (.w, d0 + 1) :: restL => some ⟨.mBR1, (.o, 4) :: (.w, d0) :: restL, bumpR 0 R⟩
  | (.z, 0) :: [] => none
  | (.z, 0) :: f :: rest2 => some ⟨.mBR1, f :: rest2, bumpR 0 R⟩
  | (.z, 1) :: restL => some ⟨.mCL, restL, bumpR 1 R⟩
  | (.z, 2) :: restL => some ⟨.mFL, restL, bumpR 2 R⟩
  | (.z, 3) :: (.o, a) :: rest2 => some (sweepOnesFL a rest2 (bumpR 4 R))
  | (.z, 3) :: _ => none
  | (.z, 4) :: restL => some ⟨.mBR1, pushO 0 restL, bumpR 3 R⟩
  | (.z, d0 + 5) :: restL => some ⟨.mBR1, pushO 0 (pushZ d0 restL), bumpR 3 R⟩

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mBR0 =>
      match s.L, s.R with
      | (.o, a + 1) :: restL, (.rw, d) :: restR =>
          let baseL :=
            match a with
            | 0 => restL
            | a' + 1 => (.o, a') :: restL
          let l1 := pushZ 0 baseL
          let l2 :=
            match d with
            | 0 => l1
            | d' + 1 => pushW d' l1
          some ⟨.mBR0, pushO 6 l2, restR⟩
      | _, _ => some ⟨.mCL, s.L, bumpR 0 s.R⟩
  | .mBR1 =>
      match s.R with
      | (.r10, 0) :: restR => some ⟨.mBR0, pushO 0 s.L, restR⟩
      | (.r10, d0 + 1) :: restR => some ⟨.mCL, pushO 0 s.L, bumpR 0 ((.r10, d0) :: restR)⟩
      | (.o, d0) :: (.r10, 0) :: rest2 => some ⟨.mBR0, pushO (d0 + 1) s.L, rest2⟩
      | (.o, d0) :: (.r10, d1 + 1) :: rest2 =>
          some ⟨.mCL, pushO (d0 + 1) s.L, bumpR 0 ((.r10, d1) :: rest2)⟩
      | (.o, d0) :: (.rw, 0) :: rest2 =>
          some ⟨.mCL, pushO (d0 + 3) s.L, bumpR 0 (pushR10 0 rest2)⟩
      | (.o, d0) :: (.rw, d1 + 1) :: rest2 =>
          some ⟨.mCL, pushO (d0 + 3) s.L, bumpR 0 ((.r10, 0) :: (.rw, d1) :: rest2)⟩
      | (.rw, 0) :: restR =>
          some ⟨.mCL, pushO 2 s.L, bumpR 0 (pushR10 0 restR)⟩
      | (.rw, d0 + 1) :: restR =>
          some ⟨.mCL, pushO 2 s.L, bumpR 0 ((.r10, 0) :: (.rw, d0) :: restR)⟩
      | _ => none
  | .mDR =>
      match s.L with
      | [] =>
          match s.R with
          | [] => some ⟨.mEL, [], [(.r10, 0)]⟩
          | (.o, _) :: restR => some ⟨.mDR, [], restR⟩
          | (.r10, 0) :: restR => some ⟨.mCL, [], bumpR 2 restR⟩
          | (.r10, d0 + 1) :: restR => some ⟨.mCL, [], bumpR 2 ((.r10, d0) :: restR)⟩
          | (.rw, 0) :: restR => some ⟨.mFL, [], bumpR 3 (pushR10 0 restR)⟩
          | (.rw, d0 + 1) :: restR => some ⟨.mFL, [], bumpR 3 ((.r10, 0) :: (.rw, d0) :: restR)⟩
      | l0 :: lRest =>
          let L := l0 :: lRest
          match s.R with
          | [] => some ⟨.mEL, L, [(.r10, 0)]⟩
          | (.r10, 0) :: restR => some ⟨.mEL, pushZ 0 L, bumpR 0 restR⟩
          | (.r10, d0 + 1) :: restR => some ⟨.mEL, pushZ 0 L, bumpR 0 ((.r10, d0) :: restR)⟩
          | (.o, d0) :: (.r10, 0) :: rest2 => some ⟨.mEL, pushZ (d0 + 1) L, bumpR 0 rest2⟩
          | (.o, d0) :: (.r10, d1 + 1) :: rest2 =>
              some ⟨.mEL, pushZ (d0 + 1) L, bumpR 0 ((.r10, d1) :: rest2)⟩
          | (.o, d0) :: (.rw, 0) :: rest2 =>
              some ⟨.mEL, pushZ (d0 + 3) L, bumpR 0 (pushR10 0 rest2)⟩
          | (.o, d0) :: (.rw, d1 + 1) :: rest2 =>
              some ⟨.mEL, pushZ (d0 + 3) L, bumpR 0 ((.r10, 0) :: (.rw, d1) :: rest2)⟩
          | (.rw, 0) :: restR =>
              some ⟨.mEL, pushZ 2 L, bumpR 0 (pushR10 0 restR)⟩
          | (.rw, d0 + 1) :: restR =>
              some ⟨.mEL, pushZ 2 L, bumpR 0 ((.r10, 0) :: (.rw, d0) :: restR)⟩
          | _ => none
  | .mEL => stepEL s.L s.R
  | .mFL =>
      match s.L with
      | [] => some ⟨.mBR1, [(.o, 0)], bumpR 0 s.R⟩
      | (.w, d0) :: restL =>
          let r1 := bumpR 1 s.R
          let r2 :=
            match d0 with
            | 0 => r1
            | d0' + 1 => pushRW d0' r1
          some ⟨.mFL, restL, pushR10 1 r2⟩
      | (.o, d0) :: restL => some (sweepOnesFL (d0 + 1) restL s.R)
      | (.z, 0) :: (.o, b) :: rest2 => some (sweepOnesFL b rest2 (bumpR 1 s.R))
      | (.z, 0) :: _ => none
      | (.z, 1) :: restL => some ⟨.mBR1, pushO 0 restL, bumpR 0 s.R⟩
      | (.z, d0 + 2) :: restL => some ⟨.mBR1, pushO 0 (pushZ d0 restL), bumpR 0 s.R⟩
  | .mCL =>
      match s.L with
      | [] => some ⟨.mFL, [], bumpR 0 s.R⟩
      | (.w, d0 + 1) :: restL => some (sweepOnesFL 5 ((.w, d0) :: restL) (bumpR 0 s.R))
      | (.w, 0) :: (.o, a) :: rest2 => some (sweepOnesFL (a + 6) rest2 (bumpR 0 s.R))
      | (.w, 0) :: restL => some (sweepOnesFL 5 restL (bumpR 0 s.R))
      | (.z, 0) :: restL => some ⟨.mFL, restL, bumpR 0 s.R⟩
      | (.z, 1) :: (.o, b) :: rest2 => some (sweepOnesFL b rest2 (bumpR 2 s.R))
      | (.z, 1) :: _ => none
      | (.z, 2) :: restL => some ⟨.mBR1, pushO 0 restL, bumpR 1 s.R⟩
      | (.z, d0 + 3) :: restL => some ⟨.mBR1, pushO 0 (pushZ d0 restL), bumpR 1 s.R⟩
      | (.o, 0) :: [] => some ⟨.mEL, [], bumpR 1 s.R⟩
      | (.o, 0) :: (.w, _) :: _ => none
      | (.o, 0) :: (.z, 0) :: rest2 => some ⟨.mEL, rest2, bumpR 1 s.R⟩
      | (.o, 0) :: (.z, z + 1) :: rest2 => stepEL (pushZ z rest2) (bumpR 1 s.R)
      | (.o, 0) :: (.o, _) :: _ => none
      | (.o, 1) :: [] =>
          match s.R with
          | (.r10, 0) :: restR => some ⟨.mBR1, [(.o, 0)], bumpR 4 restR⟩
          | (.r10, rd0 + 1) :: restR => some ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, rd0) :: restR)⟩
          | (.rw, 0) :: restR => some ⟨.mBR1, [(.o, 0)], bumpR 4 (pushR10 0 restR)⟩
          | (.rw, rd0 + 1) :: restR =>
              some ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, 0) :: (.rw, rd0) :: restR)⟩
          | (.o, _) :: (.r10, 0) :: rest2 => some ⟨.mDR, [], (.r10, 0) :: rest2⟩
          | (.o, _) :: (.r10, rd1 + 1) :: rest2 =>
              some ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, rd1) :: rest2)⟩
          | (.o, _) :: (.rw, 0) :: rest2 => some ⟨.mBR0, [(.o, 6)], rest2⟩
          | (.o, _) :: (.rw, rd1 + 1) :: rest2 => some ⟨.mBR0, [(.o, 6), (.w, rd1)], rest2⟩
          | _ => none
      | (.o, 1) :: f :: rest2 => some ⟨.mDR, pushZ 0 (f :: rest2), bumpR 0 s.R⟩
      | (.o, d0 + 2) :: restL => some ⟨.mDR, pushZ 0 ((.o, d0) :: restL), bumpR 0 s.R⟩

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .z => [0]
    | .o => [1]
    | .w => [0, 1, 1, 1, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .o => [1]
    | .r10 => [1, 0]
    | .rw => [1, 1, 1, 0, 1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mBR0 => true
  | .mBR1 => true
  | .mDR => true
  | .mFL => false
  | .mCL => false
  | .mEL => false

def modePfxL (_ : StackMode) : List (Fin 2) := []

def modePfxR : StackMode → List (Fin 2)
  | .mBR0 => [0]
  | _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mBR0 => l {{1}}> ((0 : Fin 2) >> r)
  | .mBR1 => l {{1}}> r
  | .mDR  => l {{3}}> r
  | .mFL  => l <{{5}} r
  | .mCL  => l <{{2}} r
  | .mEL  => l <{{4}} r

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Structural Validity Mirrors & `ListBlank` / `^` Algebra
-- ============================================================================

private def headL : StackMode → List (TokL × ℕ) → Bool
  | .mBR0, [] => false
  | _, _ => true

private def headR : StackMode → List (TokR × ℕ) → Bool
  | .mBR1, [] => false
  | .mFL, [] => false
  | .mCL, [] => false
  | .mEL, [] => false
  | _, _ => true

private def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.z, _)] => false
  | [(.o, _)] => true
  | [(.w, _)] => true
  | (.z, _) :: (.z, _) :: _ => false
  | (.o, _) :: (.o, _) :: _ => false
  | (.w, _) :: (.w, _) :: _ => false
  | (.z, _) :: (.w, _) :: _ => false
  | (.z, 0) :: (.o, _ + 4) :: _ => false
  | _ :: f :: rest => validL (f :: rest)

private def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.o, _)] => false
  | [(.r10, _)] => true
  | [(.rw, _)] => true
  | (.o, _) :: (.o, _) :: _ => false
  | (.r10, _) :: (.r10, _) :: _ => false
  | (.rw, _) :: (.rw, _) :: _ => false
  | (.o, _ + 1) :: (.r10, _ + 1) :: _ => false
  | _ :: f :: rest => validR (f :: rest)

private lemma validL_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validL (f :: rest) = true → validL rest = true
  | _, [], _ => rfl
  | (.z, _), (.z, _) :: _, hv => by nomatch hv
  | (.z, _), (.w, _) :: _, hv => by nomatch hv
  | (.z, 0), (.o, 0) :: _, hv => hv
  | (.z, 0), (.o, 1) :: _, hv => hv
  | (.z, 0), (.o, 2) :: _, hv => hv
  | (.z, 0), (.o, 3) :: _, hv => hv
  | (.z, 0), (.o, _ + 4) :: _, hv => by nomatch hv
  | (.z, _ + 1), (.o, 0) :: _, hv => hv
  | (.z, _ + 1), (.o, 1) :: _, hv => hv
  | (.z, _ + 1), (.o, 2) :: _, hv => hv
  | (.z, _ + 1), (.o, 3) :: _, hv => hv
  | (.z, _ + 1), (.o, _ + 4) :: _, hv => hv
  | (.o, _), (.o, _) :: _, hv => by nomatch hv
  | (.o, _), (.z, _) :: _, hv => hv
  | (.o, _), (.w, _) :: _, hv => hv
  | (.w, _), (.w, _) :: _, hv => by nomatch hv
  | (.w, _), (.z, _) :: _, hv => hv
  | (.w, _), (.o, _) :: _, hv => hv

private lemma validR_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validR (f :: rest) = true → validR rest = true
  | _, [], _ => rfl
  | (.o, _), (.o, _) :: _, hv => by nomatch hv
  | (.o, 0), (.r10, 0) :: _, hv => hv
  | (.o, 0), (.r10, _ + 1) :: _, hv => hv
  | (.o, _ + 1), (.r10, 0) :: _, hv => hv
  | (.o, _ + 1), (.r10, _ + 1) :: _, hv => by nomatch hv
  | (.o, _), (.rw, _) :: _, hv => hv
  | (.r10, _), (.r10, _) :: _, hv => by nomatch hv
  | (.r10, _), (.o, _) :: _, hv => hv
  | (.r10, _), (.rw, _) :: _, hv => hv
  | (.rw, _), (.rw, _) :: _, hv => by nomatch hv
  | (.rw, _), (.o, _) :: _, hv => hv
  | (.rw, _), (.r10, _) :: _, hv => hv

private lemma winOkL_pair (t₁ : TokL) (d₁ : ℕ) (t₂ : TokL) (d₂ : ℕ)
    (opt : Option (TokL × WordStackCountTag)) :
    winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt =
      match t₁, d₁, t₂, d₂ with
      | .z, _, .z, _ => false
      | .o, _, .o, _ => false
      | .w, _, .w, _ => false
      | .z, _, .w, _ => false
      | .z, 0, .o, _ + 4 => false
      | _, _, _, _ => true := by
  cases t₁ with
  | o => cases t₂ <;> rfl
  | w => cases t₂ <;> rfl
  | z =>
      cases t₂ with
      | z => rfl
      | w => rfl
      | o =>
          match d₁ with
          | 0 =>
              match d₂ with
              | 0 | 1 | 2 | 3 => rfl
              | d₂' + 4 =>
                  have hmin : min (d₂' + 4) 4 = 4 := by omega
                  unfold tagWordStackCount
                  simp only [hmin]
                  rfl
          | d₁' + 1 =>
              cases hd : min (d₁' + 1) 4 with
              | zero => omega
              | succ m =>
                  match d₂ with
                  | 0 | 1 | 2 | 3 =>
                      unfold tagWordStackCount
                      simp only [hd]
                      rfl
                  | d₂' + 4 =>
                      have hmin : min (d₂' + 4) 4 = 4 := by omega
                      unfold tagWordStackCount
                      simp only [hd, hmin]
                      rfl

private lemma winOkR_pair (t₁ : TokR) (d₁ : ℕ) (t₂ : TokR) (d₂ : ℕ)
    (opt : Option (TokR × WordStackCountTag)) :
    winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) opt =
      match t₁, d₁, t₂, d₂ with
      | .o, _, .o, _ => false
      | .r10, _, .r10, _ => false
      | .rw, _, .rw, _ => false
      | .o, _ + 1, .r10, _ + 1 => false
      | _, _, _, _ => true := by
  cases t₁ with
  | r10 => cases t₂ <;> rfl
  | rw => cases t₂ <;> rfl
  | o =>
      cases t₂ with
      | o => rfl
      | rw => rfl
      | r10 =>
          match d₁ with
          | 0 =>
              match d₂ with
              | 0 => rfl
              | d₂' + 1 =>
                  cases hd2 : min (d₂' + 1) 4 with
                  | zero => omega
                  | succ m2 =>
                      unfold tagWordStackCount
                      simp only [hd2]
                      rfl
          | d₁' + 1 =>
              cases hd1 : min (d₁' + 1) 4 with
              | zero => omega
              | succ m1 =>
                  match d₂ with
                  | 0 =>
                      unfold tagWordStackCount
                      simp only [hd1]
                      rfl
                  | d₂' + 1 =>
                      cases hd2 : min (d₂' + 1) 4 with
                      | zero => omega
                      | succ m2 =>
                          unfold tagWordStackCount
                          simp only [hd1, hd2]
                          rfl

private lemma checkWinTailL_eq : ∀ xs : List (TokL × ℕ),
    (checkWordStackWindows winOkL xs && checkWordStackTail tailOkL xs) = validL xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      change (winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
        tailOkL (t₂, tagWordStackCount d₂)) = _
      rw [winOkL_pair]
      cases t₁ <;> cases t₂ <;> (try rfl)
      match d₁, d₂ with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, _ + 4
      | _ + 1, 0 | _ + 1, 1 | _ + 1, 2 | _ + 1, 3 | _ + 1, _ + 4 => rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailL_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkL_pair]
      cases t₁ <;> cases t₂ <;> (try rfl)
      match d₁, d₂ with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, _ + 4
      | _ + 1, 0 | _ + 1, 1 | _ + 1, 2 | _ + 1, 3 | _ + 1, _ + 4 => rfl

private lemma checkWinTailR_eq : ∀ xs : List (TokR × ℕ),
    (checkWordStackWindows winOkR xs && checkWordStackTail tailOkR xs) = validR xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      change (winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂) none &&
        tailOkR (t₂, tagWordStackCount d₂)) = _
      rw [winOkR_pair]
      cases t₁ <;> cases t₂ <;> (try rfl)
      match d₁, d₂ with
      | 0, 0 | 0, _ + 1 | _ + 1, 0 | _ + 1, _ + 1 => rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailR_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih, winOkR_pair]
      cases t₁ <;> cases t₂ <;> (try rfl)
      match d₁, d₂ with
      | 0, 0 | 0, _ + 1 | _ + 1, 0 | _ + 1, _ + 1 => rfl

private lemma evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s =
      (headL s.mode s.L && headR s.mode s.R && validL s.L && validR s.R) := by
  have hL := checkWinTailL_eq s.L
  have hR := checkWinTailR_eq s.R
  have hdfa : evalOneSidedDfa trivialDfa s.mode s.R s.L = true := rfl
  have hhdL : headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = headL s.mode s.L := by
    cases s.mode <;> cases s.L <;> rfl
  have hhdR : headOkR s.mode (s.R.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = headR s.mode s.R := by
    cases s.mode <;> cases s.R <;> rfl
  change (headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) &&
    headOkR s.mode (s.R.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) &&
    checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R &&
    checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R &&
    evalOneSidedDfa trivialDfa s.mode s.R s.L) =
      (headL s.mode s.L && headR s.mode s.R && validL s.L && validR s.R)
  rw [hhdL, hhdR, hdfa, ← hL, ← hR]
  cases headL s.mode s.L <;> cases headR s.mode s.R <;>
    cases checkWordStackWindows winOkL s.L <;> cases checkWordStackTail tailOkL s.L <;>
    cases checkWordStackWindows winOkR s.R <;> cases checkWordStackTail tailOkR s.R <;> rfl

private lemma evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      headL s.mode s.L = true ∧ headR s.mode s.R = true ∧ validL s.L = true ∧ validR s.R = true := by
  rw [evalOneSidedValid_eq]
  simp only [Bool.and_eq_true, and_assoc]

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
private lemma lb_pow_w_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
        ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_10_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_rw_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (d + 1)) +> t =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ d) +> t) := rfl

private lemma encL_nil : encGuardedHalf specL [] = default := rfl
private lemma encR_nil : encGuardedHalf specR [] = default := rfl

private lemma encL_cons_z (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.z, d) :: xs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encL_cons_o (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.o, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encL_cons_w (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.w, d) :: xs) = (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encR_cons_o (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.o, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encR_cons_r10 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.r10, d) :: xs) = (([1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encR_cons_rw (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.rw, d) :: xs) = (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

-- ============================================================================
-- Section 4: Nowhere-Density (`NoFactor [0, 0, 1]` on `R`) & Frame Hygiene
-- ============================================================================

private def No001LB (t : ListBlank (Fin 2)) : Prop :=
  ∀ pos : ℕ, ¬ (t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)

private def IsRStream (t : ListBlank (Fin 2)) : Prop :=
  t = default ∨ ∃ t', t = (1 : Fin 2) >> t'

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

private lemma no001LB_cons0_stream {t : ListBlank (Fin 2)} (hs : IsRStream t) (h : No001LB t) :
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

private lemma no001LB_pow1 (n : ℕ) {t : ListBlank (Fin 2)} (h : No001LB t) :
    No001LB ((([1] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ _ ih => rw [lb_pow_1_succ]; exact no001LB_cons1 ih

private lemma no001LB_pow10 (n : ℕ) {t : ListBlank (Fin 2)} (hs : IsRStream t) (h : No001LB t) :
    No001LB ((([1, 0] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      have hs' : IsRStream ((([1, 0] : List (Fin 2)) ^ n) +> t) := by
        cases n with
        | zero => exact hs
        | succ _ => exact Or.inr ⟨_, rfl⟩
      rw [lb_pow_10_succ]
      exact no001LB_cons1 (no001LB_cons0_stream hs' ih)

private lemma no001LB_powRW (n : ℕ) {t : ListBlank (Fin 2)} (hs : IsRStream t) (h : No001LB t) :
    No001LB ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ n) +> t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      have hs' : IsRStream ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ n) +> t) := by
        cases n with
        | zero => exact hs
        | succ _ => exact Or.inr ⟨_, rfl⟩
      rw [lb_pow_rw_succ]
      have h0 : No001LB ((0 : Fin 2) >> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ n) +> t)) :=
        no001LB_cons0_stream hs' ih
      have h10 : No001LB ((1 : Fin 2) >> (0 : Fin 2) >> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ n) +> t)) :=
        no001LB_cons1 h0
      have h010 : No001LB ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ n) +> t)) :=
        no001LB_cons0_stream (Or.inr ⟨_, rfl⟩) h10
      exact no001LB_cons1 (no001LB_cons1 (no001LB_cons1 h010))

private lemma isRStream_encR (xs : List (TokR × ℕ)) : IsRStream (encGuardedHalf specR xs) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o => exact Or.inr ⟨_, by rw [encR_cons_o, lb_pow_1_succ]⟩
      | r10 => exact Or.inr ⟨_, by rw [encR_cons_r10, lb_pow_10_succ]⟩
      | rw => exact Or.inr ⟨_, by rw [encR_cons_rw, lb_pow_rw_succ]⟩

private lemma no001LB_encR : ∀ xs : List (TokR × ℕ), No001LB (encGuardedHalf specR xs)
  | [] => no001LB_default
  | (.o, d) :: rs => by rw [encR_cons_o]; exact no001LB_pow1 (d + 1) (no001LB_encR rs)
  | (.r10, d) :: rs => by rw [encR_cons_r10]; exact no001LB_pow10 (d + 1) (isRStream_encR rs) (no001LB_encR rs)
  | (.rw, d) :: rs => by rw [encR_cons_rw]; exact no001LB_powRW (d + 1) (isRStream_encR rs) (no001LB_encR rs)

theorem right_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specR s.R) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 : (encGuardedHalf specR s.R).nth pos = 0 := hmatch 0 (by decide)
  have h1 : (encGuardedHalf specR s.R).nth (pos + 1) = 0 := hmatch 1 (by decide)
  have h2 : (encGuardedHalf specR s.R).nth (pos + 2) = 1 := hmatch 2 (by decide)
  exact no001LB_encR s.R pos ⟨h0, h1, h2⟩

-- Basic frame hygiene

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
  | (t₁, d₁) :: (t₂, d₂) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_L (validL_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | z =>
          cases t₂ with
          | z => nomatch hv
          | w => nomatch hv
          | o => exact absurd h12 (by decide)
      | o =>
          cases t₂ with
          | o => nomatch hv
          | z => exact absurd h12 (by decide)
          | w => exact absurd h12 (by decide)
      | w =>
          cases t₂ with
          | w => nomatch hv
          | z => exact absurd h12 (by decide)
          | o => exact absurd h12 (by decide)

private lemma noTripleCommute_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → NoTripleCommute specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_R (validR_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | o =>
          cases t₂ with
          | o => nomatch hv
          | r10 => exact absurd h12 (by decide)
          | rw => exact absurd h12 (by decide)
      | r10 =>
          cases t₂ with
          | r10 => nomatch hv
          | o => exact absurd h12 (by decide)
          | rw => exact absurd h12 (by decide)
      | rw =>
          cases t₂ with
          | rw => nomatch hv
          | o => exact absurd h12 (by decide)
          | r10 => exact absurd h12 (by decide)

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

private lemma anchored_L : ∀ {xs : List (TokL × ℕ)}, validL xs = true → GuardedAnchoredFrames specL xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | z => nomatch hv
      | o => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | w => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_L (validL_tail hv)

private lemma anchored_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → GuardedAnchoredFrames specR xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | o => nomatch hv
      | r10 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | rw => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_R (validR_tail hv)

-- ============================================================================
-- Section 4b: `NoAdjNonPrimRawNonComm`, `GuardedCoalescedWord`, `evalStackCfg_inj`
-- ============================================================================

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

private lemma getElem_pow10 (n i : ℕ) (hi : i < 2 * n) :
    (([1, 0] : List (Fin 2)) ^ n)[i]? = some (if i % 2 = 0 then (1 : Fin 2) else 0) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 =>
          change (([1, 0] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 2) % 2 = i % 2 by omega]

private lemma getElem_pow_w (n i : ℕ) (hi : i < 6 * n) :
    (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ n)[i]? = some (if i % 6 = 0 then (0 : Fin 2) else 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | i + 6 =>
          change (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 6) % 6 = i % 6 by omega]

private lemma getElem_pow_rw (n i : ℕ) (hi : i < 6 * n) :
    (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ n)[i]? =
      some (if i % 6 = 3 ∨ i % 6 = 5 then (0 : Fin 2) else 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | i + 6 =>
          change (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 6) % 6 = i % 6 by omega]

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
      have hdiv2 : u.length % 2 = 0 := Nat.mod_eq_zero_of_dvd h2dvd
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

private lemma not_pp_0_1 (a b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_1_0 b a)

private lemma not_pp_10_1 (a b : ℕ) :
    gsIsProperPower (([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_rot 1 (by simp [list_pow_length]; omega) ?_ (not_pp_01_1 a b)
  have h10 : ∀ k : ℕ, (([1, 0] : List (Fin 2)) ^ (k + 1)) =
      (1 : Fin 2) :: (([0, 1] : List (Fin 2)) ^ k ++ [(0 : Fin 2)]) := by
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

private lemma not_pp_1_10 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_10_1 b a)

private lemma not_pp_w_0 (a b : ℕ) :
    gsIsProperPower (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 6 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have h1p : 1 + p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 6 * (a + 1) then (if i % 6 = 0 then (0 : Fin 2) else 1) else 0) := by
    intro i hi
    by_cases hlt : i < 6 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 6; omega),
        getElem_pow_w (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 6 ≤ i; omega),
        list_pow_length, getElem_pow_bit 0 (b + 1) _ (by change i - (a + 1) * 6 < b + 1; omega), if_neg hlt]
  have h_u1p : u[1 + p]? = some 1 := by
    have hr := rot_getElem hp (i := 1) (by omega) hrot
    rw [Nat.mod_eq_of_lt h1p, hget 1 (by omega), if_pos (by omega), if_neg (by omega)] at hr
    exact hr.symm
  rw [hget (1 + p) h1p] at h_u1p
  have h1p_lt : 1 + p < 6 * (a + 1) := by
    by_cases hlt : 1 + p < 6 * (a + 1)
    · exact hlt
    · rw [if_neg hlt] at h_u1p; nomatch h_u1p
  have h_up : u[p]? = some 0 := by
    have hr := rot_getElem hp (i := 0) (by omega) hrot
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp, hget 0 (by omega), if_pos (by omega), if_pos (by omega)] at hr
    exact hr.symm
  rw [hget p hp, if_pos (by omega)] at h_up
  have hp6 : p % 6 = 0 := by
    by_cases he : p % 6 = 0
    · exact he
    · rw [if_neg he] at h_up; nomatch h_up
  have h_last : u[u.length - 1]? = some 0 := by rw [hget (u.length - 1) (by omega), if_neg (by omega)]
  have hr_last := rot_getElem hp (i := u.length - 1) (by omega) hrot
  rw [h_last, show (u.length - 1 + p) % u.length = p - 1 by
    have : u.length - 1 + p = (p - 1) + u.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
    hget (p - 1) (by omega), if_pos (by omega), if_neg (by omega)] at hr_last
  nomatch hr_last

private lemma not_pp_w_1 (a b : ℕ) :
    gsIsProperPower (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 6 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 6 * (a + 1) then (if i % 6 = 0 then (0 : Fin 2) else 1) else 1) := by
    intro i hi
    by_cases hlt : i < 6 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 6; omega),
        getElem_pow_w (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 6 ≤ i; omega),
        list_pow_length, getElem_pow_bit 1 (b + 1) _ (by change i - (a + 1) * 6 < b + 1; omega), if_neg hlt]
  have h_up : u[p]? = some 0 := by
    have hr := rot_getElem hp (i := 0) (by omega) hrot
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp, hget 0 (by omega), if_pos (by omega), if_pos (by omega)] at hr
    exact hr.symm
  rw [hget p hp] at h_up
  have hp_lt : p < 6 * (a + 1) := by
    by_cases hlt : p < 6 * (a + 1)
    · exact hlt
    · rw [if_neg hlt] at h_up; nomatch h_up
  rw [if_pos hp_lt] at h_up
  have hp6 : p % 6 = 0 := by
    by_cases he : p % 6 = 0
    · exact he
    · rw [if_neg he] at h_up; nomatch h_up
  have h6a : u[6 * a]? = some 0 := by rw [hget (6 * a) (by omega), if_pos (by omega), if_pos (by omega)]
  have hr_6a := rot_getElem hp (i := 6 * a) (by omega) hrot
  rw [h6a] at hr_6a
  by_cases hwrap : 6 * a + p < u.length
  · rw [Nat.mod_eq_of_lt hwrap, hget (6 * a + p) hwrap, if_neg (by omega)] at hr_6a; nomatch hr_6a
  · have h6dvd : 6 ∣ u.length := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp6) hdvd
    have hu_mod6 : u.length % 6 = 0 := Nat.mod_eq_zero_of_dvd h6dvd
    have hb6 : 6 ≤ b + 1 := by omega
    have h_u6 : u[u.length - 6]? = some 1 := by rw [hget (u.length - 6) (by omega), if_neg (by omega)]
    have hr_u6 := rot_getElem hp (i := u.length - 6) (by omega) hrot
    rw [h_u6, show (u.length - 6 + p) % u.length = p - 6 by
      have : u.length - 6 + p = (p - 6) + u.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
      hget (p - 6) (by omega), if_pos (by omega), if_pos (by omega)] at hr_u6
    nomatch hr_u6

private lemma not_pp_1_w (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_w_1 b a)

private lemma not_pp_rw_1 (a b : ℕ) :
    gsIsProperPower (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 6 * (a + 1) + (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have h3p : 3 + p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 6 * (a + 1) then (if i % 6 = 3 ∨ i % 6 = 5 then (0 : Fin 2) else 1) else 1) := by
    intro i hi
    by_cases hlt : i < 6 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 6; omega),
        getElem_pow_rw (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 6 ≤ i; omega),
        list_pow_length, getElem_pow_bit 1 (b + 1) _ (by change i - (a + 1) * 6 < b + 1; omega), if_neg hlt]
  have h_3p : u[3 + p]? = some 0 := by
    have hr := rot_getElem hp (i := 3) (by omega) hrot
    rw [Nat.mod_eq_of_lt h3p, hget 3 (by omega), if_pos (by omega), if_pos (by omega)] at hr
    exact hr.symm
  rw [hget (3 + p) h3p] at h_3p
  have h3p_lt : 3 + p < 6 * (a + 1) := by
    by_cases hlt : 3 + p < 6 * (a + 1)
    · exact hlt
    · rw [if_neg hlt] at h_3p; nomatch h_3p
  rw [if_pos h3p_lt] at h_3p
  have h3p_mod : (3 + p) % 6 = 3 ∨ (3 + p) % 6 = 5 := by
    by_cases hc : (3 + p) % 6 = 3 ∨ (3 + p) % 6 = 5
    · exact hc
    · rw [if_neg hc] at h_3p; nomatch h_3p
  have h_1p : u[1 + p]? = some 1 := by
    have hr := rot_getElem hp (i := 1) (by omega) hrot
    rw [Nat.mod_eq_of_lt (by omega), hget 1 (by omega), if_pos (by omega), if_neg (by omega)] at hr
    exact hr.symm
  rw [hget (1 + p) (by omega), if_pos (by omega)] at h_1p
  have h1p_mod : ¬ ((1 + p) % 6 = 3 ∨ (1 + p) % 6 = 5) := by
    intro hc; rw [if_pos hc] at h_1p; nomatch h_1p
  have hp6 : p % 6 = 0 := by omega
  have h_last : u[u.length - 1]? = some 1 := by rw [hget (u.length - 1) (by omega), if_neg (by omega)]
  have hr_last := rot_getElem hp (i := u.length - 1) (by omega) hrot
  rw [h_last, show (u.length - 1 + p) % u.length = p - 1 by
    have : u.length - 1 + p = (p - 1) + u.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
    hget (p - 1) (by omega), if_pos (by omega), if_pos (by omega)] at hr_last
  nomatch hr_last

private lemma not_pp_1_rw (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_rw_1 b a)

private lemma not_pp_rw_10 (a b : ℕ) :
    gsIsProperPower (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p hdvd hrot => ?_
  set u := ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = 6 * (a + 1) + 2 * (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have h2p_lt : 2 + p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < 6 * (a + 1) then (if i % 6 = 3 ∨ i % 6 = 5 then (0 : Fin 2) else 1)
            else (if (i - 6 * (a + 1)) % 2 = 0 then (1 : Fin 2) else 0)) := by
    intro i hi
    by_cases hlt : i < 6 * (a + 1)
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 6; omega),
        getElem_pow_rw (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 6 ≤ i; omega),
        list_pow_length, show (a + 1) * ([1, 1, 1, 0, 1, 0] : List (Fin 2)).length = 6 * (a + 1) by
          change (a + 1) * 6 = 6 * (a + 1); omega,
        getElem_pow10 (b + 1) _ (by omega), if_neg hlt]
  have h_0p : u[p]? = some 1 := by
    have hr := rot_getElem hp (i := 0) (by omega) hrot
    rw [Nat.zero_add, Nat.mod_eq_of_lt hp, hget 0 (by omega), if_pos (by omega), if_neg (by omega)] at hr
    exact hr.symm
  have h_1p : u[1 + p]? = some 1 := by
    have hr := rot_getElem hp (i := 1) (by omega) hrot
    rw [Nat.mod_eq_of_lt (by omega), hget 1 (by omega), if_pos (by omega), if_neg (by omega)] at hr
    exact hr.symm
  have h_2p : u[2 + p]? = some 1 := by
    have hr := rot_getElem hp (i := 2) (by omega) hrot
    rw [Nat.mod_eq_of_lt h2p_lt, hget 2 (by omega), if_pos (by omega), if_neg (by omega)] at hr
    exact hr.symm
  have h2p_in : 2 + p < 6 * (a + 1) := by
    by_cases hlt2 : 2 + p < 6 * (a + 1)
    · exact hlt2
    · by_cases hlt1 : 1 + p < 6 * (a + 1)
      · rw [hget (1 + p) (by omega), if_pos hlt1, if_pos (by omega)] at h_1p; nomatch h_1p
      · by_cases hlt0 : p < 6 * (a + 1)
        · rw [hget p hp, if_pos hlt0, if_pos (by omega)] at h_0p; nomatch h_0p
        · rw [hget p hp, if_neg hlt0] at h_0p
          rw [hget (1 + p) (by omega), if_neg hlt1] at h_1p
          by_cases he : (p - 6 * (a + 1)) % 2 = 0
          · rw [if_neg (by omega)] at h_1p; nomatch h_1p
          · rw [if_neg he] at h_0p; nomatch h_0p
  rw [hget p hp, if_pos (by omega)] at h_0p
  rw [hget (1 + p) (by omega), if_pos (by omega)] at h_1p
  rw [hget (2 + p) h2p_lt, if_pos h2p_in] at h_2p
  have hc0 : ¬ (p % 6 = 3 ∨ p % 6 = 5) := fun hc => by rw [if_pos hc] at h_0p; nomatch h_0p
  have hc1 : ¬ ((1 + p) % 6 = 3 ∨ (1 + p) % 6 = 5) := fun hc => by rw [if_pos hc] at h_1p; nomatch h_1p
  have hc2 : ¬ ((2 + p) % 6 = 3 ∨ (2 + p) % 6 = 5) := fun hc => by rw [if_pos hc] at h_2p; nomatch h_2p
  have hp6 : p % 6 = 0 := by omega
  have h6dvd : 6 ∣ u.length := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hp6) hdvd
  have hu_mod6 : u.length % 6 = 0 := Nat.mod_eq_zero_of_dvd h6dvd
  have hb6 : 6 ≤ 2 * (b + 1) := by omega
  have h_u5 : u[u.length - 5]? = some 0 := by
    rw [hget (u.length - 5) (by omega), if_neg (by omega), if_neg (by omega)]
  have hr_u5 := rot_getElem hp (i := u.length - 5) (by omega) hrot
  rw [h_u5, show (u.length - 5 + p) % u.length = p - 5 by
    have : u.length - 5 + p = (p - 5) + u.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
    hget (p - 5) (by omega), if_pos (by omega), if_neg (by omega)] at hr_u5
  nomatch hr_u5

private lemma not_pp_10_rw (a b : ℕ) :
    gsIsProperPower (([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1, 0] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_rw_10 b a)

private lemma noAdjNonPrim_L : ∀ {xs : List (TokL × ℕ)}, validL xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.z, _) :: (.z, _) :: _, hv => by nomatch hv
  | (.o, _) :: (.o, _) :: _, hv => by nomatch hv
  | (.w, _) :: (.w, _) :: _, hv => by nomatch hv
  | (.z, _) :: (.w, _) :: _, hv => by nomatch hv
  | (.z, a) :: (.o, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .z ^ (specL.stride .z * a + specL.offset .z) ++
          specL.word .o ^ (specL.stride .o * b + specL.offset .o) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_1 a b hp
  | (.o, a) :: (.z, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .o ^ (specL.stride .o * a + specL.offset .o) ++
          specL.word .z ^ (specL.stride .z * b + specL.offset .z) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_0 a b hp
  | (.o, a) :: (.w, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .o ^ (specL.stride .o * a + specL.offset .o) ++
          specL.word .w ^ (specL.stride .w * b + specL.offset .w) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_w a b hp
  | (.w, a) :: (.z, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .w ^ (specL.stride .w * a + specL.offset .w) ++
          specL.word .z ^ (specL.stride .z * b + specL.offset .z) =
          ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_w_0 a b hp
  | (.w, a) :: (.o, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_L (validL_tail hv)⟩
      have h1 : specL.word .w ^ (specL.stride .w * a + specL.offset .w) ++
          specL.word .o ^ (specL.stride .o * b + specL.offset .o) =
          ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_w_1 a b hp

private lemma noAdjNonPrim_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.o, _) :: (.o, _) :: _, hv => by nomatch hv
  | (.r10, _) :: (.r10, _) :: _, hv => by nomatch hv
  | (.rw, _) :: (.rw, _) :: _, hv => by nomatch hv
  | (.o, a) :: (.r10, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .o ^ (specR.stride .o * a + specR.offset .o) ++
          specR.word .r10 ^ (specR.stride .r10 * b + specR.offset .r10) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_10 a b hp
  | (.r10, a) :: (.o, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .r10 ^ (specR.stride .r10 * a + specR.offset .r10) ++
          specR.word .o ^ (specR.stride .o * b + specR.offset .o) =
          ([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_10_1 a b hp
  | (.o, a) :: (.rw, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .o ^ (specR.stride .o * a + specR.offset .o) ++
          specR.word .rw ^ (specR.stride .rw * b + specR.offset .rw) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_rw a b hp
  | (.rw, a) :: (.o, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .rw ^ (specR.stride .rw * a + specR.offset .rw) ++
          specR.word .o ^ (specR.stride .o * b + specR.offset .o) =
          ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_rw_1 a b hp
  | (.r10, a) :: (.rw, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .r10 ^ (specR.stride .r10 * a + specR.offset .r10) ++
          specR.word .rw ^ (specR.stride .rw * b + specR.offset .rw) =
          ([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_10_rw a b hp
  | (.rw, a) :: (.r10, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_R (validR_tail hv)⟩
      have h1 : specR.word .rw ^ (specR.stride .rw * a + specR.offset .rw) ++
          specR.word .r10 ^ (specR.stride .r10 * b + specR.offset .r10) =
          ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_rw_10 a b hp

-- `GuardedCoalescedWord` on `L` (`.w = [0,1,1,1,1,1]`) and `R` (`.rw = [1,1,1,0,1,0]`)

private lemma take_append_sub {α : Type*} : ∀ (a b : List α) (fuel : ℕ),
    a.take fuel ++ b.take (fuel - (a.take fuel).length) = (a ++ b).take fuel
  | [], b, fuel => by simp
  | _ :: _, _, 0 => rfl
  | x :: as, b, f + 1 => by
      change x :: (as.take f ++ b.take (f + 1 - ((as.take f).length + 1))) = x :: (as ++ b).take f
      rw [Nat.add_sub_add_right, take_append_sub as b f]

private def fullNonTw {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok) (tw : Tok) :
    List (Tok × ℕ) → List (Fin 2)
  | [] => []
  | (t, d) :: rest =>
      if spec.word t ≠ spec.word tw then
        ((spec.word t) ^ (spec.stride t * d + spec.offset t)) ++ fullNonTw spec tw rest
      else []

private lemma takeNonTwPrefix_eq_take {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) : ∀ (xs : List (Tok × ℕ)) (fuel : ℕ),
    takeNonTwPrefix spec tw xs fuel = (fullNonTw spec tw xs).take fuel
  | [], fuel => by cases fuel <;> rfl
  | _ :: _, 0 => rfl
  | (t, d) :: rest, f + 1 => by
      change (if spec.word t ≠ spec.word tw then
          ((spec.word t ^ (spec.stride t * d + spec.offset t)).take (f + 1)) ++
            takeNonTwPrefix spec tw rest
              (f + 1 - ((spec.word t ^ (spec.stride t * d + spec.offset t)).take (f + 1)).length)
        else []) =
        (if spec.word t ≠ spec.word tw then
          ((spec.word t) ^ (spec.stride t * d + spec.offset t)) ++ fullNonTw spec tw rest
        else []).take (f + 1)
      by_cases hne : spec.word t ≠ spec.word tw
      · rw [if_pos hne, if_pos hne, takeNonTwPrefix_eq_take spec tw rest, take_append_sub]
      · rw [if_neg hne, if_neg hne]; rfl

private lemma getElem?_take_some {α : Type*} {xs : List α} {n i : ℕ} {b : α}
    (h : (xs.take n)[i]? = some b) : xs[i]? = some b := by
  by_cases hi : i < n
  · rwa [List.getElem?_take_of_lt hi] at h
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega)] at h; nomatch h

private def No1011111 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some 1 ∧ xs[i + 1]? = some 0 ∧ xs[i + 2]? = some 1 ∧
    xs[i + 3]? = some 1 ∧ xs[i + 4]? = some 1 ∧ xs[i + 5]? = some 1 ∧ xs[i + 6]? = some 1)

private def SafeAfterOnes (xs : List (Fin 2)) : Prop :=
  ¬ (xs[0]? = some 0 ∧ xs[1]? = some 1 ∧ xs[2]? = some 1 ∧
     xs[3]? = some 1 ∧ xs[4]? = some 1 ∧ xs[5]? = some 1)

private lemma fullL_w (d : ℕ) (rest : List (TokL × ℕ)) :
    fullNonTw specL .w ((.w, d) :: rest) = [] := by
  change (if specL.word .w ≠ specL.word .w then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma fullL_z (d : ℕ) (rest : List (TokL × ℕ)) :
    fullNonTw specL .w ((.z, d) :: rest) = (([0] : List (Fin 2)) ^ (d + 1)) ++ fullNonTw specL .w rest := by
  have he : specL.stride .z * d + specL.offset .z = d + 1 := by change 1 * d + 1 = d + 1; omega
  change (if specL.word .z ≠ specL.word .w then _ else []) = _
  rw [if_pos (by decide : specL.word .z ≠ specL.word .w), he]; rfl

private lemma fullL_o (d : ℕ) (rest : List (TokL × ℕ)) :
    fullNonTw specL .w ((.o, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) ++ fullNonTw specL .w rest := by
  have he : specL.stride .o * d + specL.offset .o = d + 1 := by change 1 * d + 1 = d + 1; omega
  change (if specL.word .o ≠ specL.word .w then _ else []) = _
  rw [if_pos (by decide : specL.word .o ≠ specL.word .w), he]; rfl

private lemma fullL_not_o_head0 : ∀ {xs : List (TokL × ℕ)},
    (∀ d rest, xs ≠ (.o, d) :: rest) → (fullNonTw specL .w xs)[0]? ≠ some 1
  | [], _ => by intro h; nomatch h
  | (.w, d) :: rest, _ => by rw [fullL_w]; intro h; nomatch h
  | (.z, d) :: rest, _ => by
      rw [fullL_z, list_pow_succ_left, List.append_assoc]; intro h; nomatch h
  | (.o, d) :: rest, hno => False.elim (hno d rest rfl)

private lemma fullL_inv : ∀ (xs : List (TokL × ℕ)),
    validL xs = true → No1011111 (fullNonTw specL .w xs) ∧ SafeAfterOnes (fullNonTw specL .w xs)
  | [], _ => ⟨fun i ⟨h, _⟩ => (by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h),
      fun ⟨h, _⟩ => (by nomatch h)⟩
  | (.w, d) :: rest, _ => by
      rw [fullL_w]
      exact ⟨fun i ⟨h, _⟩ => (by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h),
        fun ⟨h, _⟩ => (by nomatch h)⟩
  | (.o, d) :: rest, hv => by
      rw [fullL_o]
      have ⟨hno, hsafe⟩ := fullL_inv rest (validL_tail hv)
      refine ⟨?_, ?_⟩
      · intro i ⟨h0, h1, h2, h3, h4, h5, h6⟩
        have hlen1 : (([1] : List (Fin 2)) ^ (d + 1)).length = d + 1 := by
          rw [list_pow_length]; change (d + 1) * 1 = d + 1; omega
        by_cases hi1 : i + 1 < d + 1
        · rw [List.getElem?_append_left (by omega), getElem_pow_bit 1 (d + 1) (i + 1) hi1] at h1
          nomatch h1
        · by_cases hi0 : i < d + 1
          · have hid : i = d := by omega
            subst hid
            rw [List.getElem?_append_right (by omega), hlen1, show i + 1 - (i + 1) = 0 by omega] at h1
            rw [List.getElem?_append_right (by omega), hlen1, show i + 2 - (i + 1) = 1 by omega] at h2
            rw [List.getElem?_append_right (by omega), hlen1, show i + 3 - (i + 1) = 2 by omega] at h3
            rw [List.getElem?_append_right (by omega), hlen1, show i + 4 - (i + 1) = 3 by omega] at h4
            rw [List.getElem?_append_right (by omega), hlen1, show i + 5 - (i + 1) = 4 by omega] at h5
            rw [List.getElem?_append_right (by omega), hlen1, show i + 6 - (i + 1) = 5 by omega] at h6
            exact hsafe ⟨h1, h2, h3, h4, h5, h6⟩
          · rw [List.getElem?_append_right (by omega), hlen1] at h0 h1 h2 h3 h4 h5 h6
            exact hno (i - (d + 1)) ⟨h0,
              by rwa [show (i - (d + 1)) + 1 = i + 1 - (d + 1) by omega],
              by rwa [show (i - (d + 1)) + 2 = i + 2 - (d + 1) by omega],
              by rwa [show (i - (d + 1)) + 3 = i + 3 - (d + 1) by omega],
              by rwa [show (i - (d + 1)) + 4 = i + 4 - (d + 1) by omega],
              by rwa [show (i - (d + 1)) + 5 = i + 5 - (d + 1) by omega],
              by rwa [show (i - (d + 1)) + 6 = i + 6 - (d + 1) by omega]⟩
      · intro ⟨h0, _⟩
        rw [List.getElem?_append_left (by rw [list_pow_length]; change 0 < (d + 1) * 1; omega),
          getElem_pow_bit 1 (d + 1) 0 (by omega)] at h0
        nomatch h0
  | (.z, d) :: rest, hv => by
      rw [fullL_z]
      have ⟨hno, _⟩ := fullL_inv rest (validL_tail hv)
      have hlen0 : (([0] : List (Fin 2)) ^ (d + 1)).length = d + 1 := by
        rw [list_pow_length]; change (d + 1) * 1 = d + 1; omega
      have hno' : No1011111 ((([0] : List (Fin 2)) ^ (d + 1)) ++ fullNonTw specL .w rest) := by
        intro i ⟨h0, h1, h2, h3, h4, h5, h6⟩
        by_cases hi : i < d + 1
        · rw [List.getElem?_append_left (by omega), getElem_pow_bit 0 (d + 1) i hi] at h0; nomatch h0
        · rw [List.getElem?_append_right (by omega), hlen0] at h0 h1 h2 h3 h4 h5 h6
          exact hno (i - (d + 1)) ⟨h0,
            by rwa [show (i - (d + 1)) + 1 = i + 1 - (d + 1) by omega],
            by rwa [show (i - (d + 1)) + 2 = i + 2 - (d + 1) by omega],
            by rwa [show (i - (d + 1)) + 3 = i + 3 - (d + 1) by omega],
            by rwa [show (i - (d + 1)) + 4 = i + 4 - (d + 1) by omega],
            by rwa [show (i - (d + 1)) + 5 = i + 5 - (d + 1) by omega],
            by rwa [show (i - (d + 1)) + 6 = i + 6 - (d + 1) by omega]⟩
      refine ⟨hno', ?_⟩
      cases d with
      | succ d' =>
          intro ⟨_, h1, _⟩
          rw [List.getElem?_append_left (by omega), getElem_pow_bit 0 (d' + 2) 1 (by omega)] at h1
          nomatch h1
      | zero =>
          cases rest with
          | nil => nomatch hv
          | cons g rest₂ =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | z => nomatch hv
              | w => nomatch hv
              | o =>
                  have hno_o : ∀ d' r', rest₂ ≠ (.o, d') :: r' := by
                    intro d' r' hr; subst hr
                    have hv' := validL_tail hv; nomatch hv'
                  have hg0 := fullL_not_o_head0 hno_o
                  rw [fullL_o]
                  match dg with
                  | 0 =>
                      intro ⟨_, _, h2, _⟩
                      exact hg0 h2
                  | 1 =>
                      intro ⟨_, _, _, h3, _⟩
                      exact hg0 h3
                  | 2 =>
                      intro ⟨_, _, _, _, h4, _⟩
                      exact hg0 h4
                  | 3 =>
                      intro ⟨_, _, _, _, _, h5⟩
                      exact hg0 h5
                  | _ + 4 => nomatch hv

private lemma coalesced_L : ∀ {xs : List (TokL × ℕ)}, validL xs = true → GuardedCoalescedWord specL .w xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_L (validL_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have ⟨hno, _⟩ := fullL_inv (f :: rest) hv
      have hpow : (specL.word .w ^ 2) = [(0 : Fin 2), 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] := rfl
      have get_eq : ∀ (k : ℕ) (b : Fin 2), k < 7 →
          ([(0 : Fin 2), 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1])[5 + k]? = some b →
          (fullNonTw specL .w (f :: rest))[p.length + 5 + k]? = some b := by
        intro k b hk hb
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + 5 + k]?) hpq
        rw [takeNonTwPrefix_eq_take] at hq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + 5 + k - p.length = 5 + k by omega, hpow,
          List.getElem?_append_left (by change 5 + k < 12; omega), hb] at hq
        exact getElem?_take_some hq.symm
      exact hno (p.length + 5)
        ⟨get_eq 0 1 (by omega) rfl, get_eq 1 0 (by omega) rfl, get_eq 2 1 (by omega) rfl,
         get_eq 3 1 (by omega) rfl, get_eq 4 1 (by omega) rfl, get_eq 5 1 (by omega) rfl,
         get_eq 6 1 (by omega) rfl⟩

-- `GuardedCoalescedWord` on `R` (`No111010`)

private def No111010 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some 1 ∧ xs[i + 1]? = some 1 ∧ xs[i + 2]? = some 1 ∧
    xs[i + 3]? = some 0 ∧ xs[i + 4]? = some 1 ∧ xs[i + 5]? = some 0)

private lemma fullR_rw (d : ℕ) (rest : List (TokR × ℕ)) :
    fullNonTw specR .rw ((.rw, d) :: rest) = [] := by
  change (if specR.word .rw ≠ specR.word .rw then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma fullR_o (d : ℕ) (rest : List (TokR × ℕ)) :
    fullNonTw specR .rw ((.o, d) :: rest) = (([1] : List (Fin 2)) ^ (d + 1)) ++ fullNonTw specR .rw rest := by
  have he : specR.stride .o * d + specR.offset .o = d + 1 := by change 1 * d + 1 = d + 1; omega
  change (if specR.word .o ≠ specR.word .rw then _ else []) = _
  rw [if_pos (by decide : specR.word .o ≠ specR.word .rw), he]; rfl

private lemma fullR_r10 (d : ℕ) (rest : List (TokR × ℕ)) :
    fullNonTw specR .rw ((.r10, d) :: rest) = (([1, 0] : List (Fin 2)) ^ (d + 1)) ++ fullNonTw specR .rw rest := by
  have he : specR.stride .r10 * d + specR.offset .r10 = d + 1 := by change 1 * d + 1 = d + 1; omega
  change (if specR.word .r10 ≠ specR.word .rw then _ else []) = _
  rw [if_pos (by decide : specR.word .r10 ≠ specR.word .rw), he]; rfl

private lemma no111010_pow10 (n : ℕ) {gs : List (Fin 2)} (hg : No111010 gs) :
    No111010 ((([1, 0] : List (Fin 2)) ^ n) ++ gs) := by
  intro i ⟨h0, h1, h2, h3, h4, h5⟩
  have hlen : (([1, 0] : List (Fin 2)) ^ n).length = 2 * n := by
    rw [list_pow_length]; change n * 2 = 2 * n; omega
  by_cases hi : i < 2 * n
  · by_cases he : i % 2 = 0
    · rw [List.getElem?_append_left (by omega), getElem_pow10 n (i + 1) (by omega),
        if_neg (by omega)] at h1
      nomatch h1
    · rw [List.getElem?_append_left (by omega), getElem_pow10 n i hi, if_neg he] at h0
      nomatch h0
  · rw [List.getElem?_append_right (by omega), hlen] at h0 h1 h2 h3 h4 h5
    exact hg (i - 2 * n) ⟨h0,
      by rwa [show (i - 2 * n) + 1 = i + 1 - 2 * n by omega],
      by rwa [show (i - 2 * n) + 2 = i + 2 - 2 * n by omega],
      by rwa [show (i - 2 * n) + 3 = i + 3 - 2 * n by omega],
      by rwa [show (i - 2 * n) + 4 = i + 4 - 2 * n by omega],
      by rwa [show (i - 2 * n) + 5 = i + 5 - 2 * n by omega]⟩

private lemma fullR_inv : ∀ (xs : List (TokR × ℕ)),
    validR xs = true → No111010 (fullNonTw specR .rw xs)
  | [], _ => fun i ⟨h, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h
  | (.rw, d) :: rest, _ => by
      rw [fullR_rw]
      exact fun i ⟨h, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h
  | (.r10, d) :: rest, hv => by
      rw [fullR_r10]
      exact no111010_pow10 (d + 1) (fullR_inv rest (validR_tail hv))
  | [(.o, _)], hv => by nomatch hv
  | (.o, d) :: (tg, dg) :: rest₂, hv => by
      rw [fullR_o]
      cases tg with
      | o => nomatch hv
      | rw =>
          rw [fullR_rw, List.append_nil]
          intro i ⟨_, _, _, h3, _⟩
          by_cases hlt : i + 3 < d + 1
          · rw [getElem_pow_bit 1 (d + 1) (i + 3) hlt] at h3; nomatch h3
          · rw [List.getElem?_eq_none (by rw [list_pow_length]; change (d + 1) * 1 ≤ i + 3; omega)] at h3
            nomatch h3
      | r10 =>
          cases d with
          | zero =>
              have htail := fullR_inv ((.r10, dg) :: rest₂) (validR_tail hv)
              change No111010 ((1 : Fin 2) :: fullNonTw specR .rw ((.r10, dg) :: rest₂))
              intro i ⟨h0, h1, h2, h3, h4, h5⟩
              cases i with
              | zero =>
                  rw [fullR_r10, list_pow_succ_left, List.append_assoc] at h2
                  nomatch h2
              | succ j => exact htail j ⟨h0, h1, h2, h3, h4, h5⟩
          | succ d' =>
              cases dg with
              | succ _ => nomatch hv
              | zero =>
                  have hv2 : validR ((.r10, 0) :: rest₂) = true := validR_tail hv
                  have hv3 : validR rest₂ = true := validR_tail hv2
                  have hg_inv : No111010 (fullNonTw specR .rw rest₂) := fullR_inv rest₂ hv3
                  have hg_cases : (∀ (j : ℕ), (fullNonTw specR .rw rest₂)[j]? ≠ some 0) ∨
                      ((fullNonTw specR .rw rest₂)[0]? = some 1 ∧
                       (fullNonTw specR .rw rest₂)[1]? = some 1) := by
                    cases rest₂ with
                    | nil => exact Or.inl (fun j h => by rw [List.getElem?_eq_none (Nat.zero_le j)] at h; nomatch h)
                    | cons g₂ rest₃ =>
                        rcases g₂ with ⟨tg₂, dg₂⟩
                        cases tg₂ with
                        | r10 => nomatch hv2
                        | rw =>
                            rw [fullR_rw]
                            exact Or.inl (fun j h => by rw [List.getElem?_eq_none (Nat.zero_le j)] at h; nomatch h)
                        | o =>
                            cases rest₃ with
                            | nil => nomatch hv3
                            | cons g₃ rest₄ =>
                                rcases g₃ with ⟨tg₃, dg₃⟩
                                cases tg₃ with
                                | o => nomatch hv3
                                | rw =>
                                    rw [fullR_o, fullR_rw, List.append_nil]
                                    refine Or.inl fun j hj => ?_
                                    by_cases hlt : j < dg₂ + 1
                                    · rw [getElem_pow_bit 1 (dg₂ + 1) j hlt] at hj; nomatch hj
                                    · rw [List.getElem?_eq_none (by rw [list_pow_length]; change (dg₂ + 1) * 1 ≤ j; omega)] at hj
                                      nomatch hj
                                | r10 =>
                                    rw [fullR_o, fullR_r10]
                                    cases dg₂ with
                                    | zero => exact Or.inr ⟨rfl, rfl⟩
                                    | succ dg₂' => exact Or.inr ⟨rfl, rfl⟩
                  rw [fullR_r10, ← List.append_assoc]
                  change No111010 (((([1] : List (Fin 2)) ^ (d' + 2)) ++ [(1 : Fin 2), 0]) ++ fullNonTw specR .rw rest₂)
                  set pfx := (([1] : List (Fin 2)) ^ (d' + 2)) ++ [(1 : Fin 2), 0]
                  have hpfx_len : pfx.length = d' + 4 := by
                    simp [pfx, list_pow_length]
                  have hpfx_get : ∀ j : ℕ, j < d' + 4 →
                      pfx[j]? = some (if j = d' + 3 then (0 : Fin 2) else 1) := by
                    intro j hj
                    by_cases hj1 : j < d' + 2
                    · rw [List.getElem?_append_left (by rw [list_pow_length]; change j < (d' + 2) * 1; omega),
                        getElem_pow_bit 1 (d' + 2) j hj1, if_neg (by omega)]
                    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (d' + 2) * 1 ≤ j; omega),
                        list_pow_length, show (d' + 2) * ([1] : List (Fin 2)).length = d' + 2 by
                          change (d' + 2) * 1 = d' + 2; omega]
                      by_cases hj2 : j = d' + 2
                      · subst hj2; simp
                      · have hj3 : j = d' + 3 := by omega
                        subst hj3; simp
                  intro i ⟨h0, h1, h2, h3, h4, h5⟩
                  by_cases hi3_lt : i + 3 < d' + 3
                  · rw [List.getElem?_append_left (by rw [hpfx_len]; omega), hpfx_get (i + 3) (by omega),
                      if_neg (by omega)] at h3
                    nomatch h3
                  · by_cases hi0 : i = d'
                    · subst hi0
                      rw [List.getElem?_append_right (by rw [hpfx_len]; omega), hpfx_len,
                        show i + 5 - (i + 4) = 1 by omega] at h5
                      rcases hg_cases with hno0 | ⟨_, hg1⟩
                      · exact hno0 1 h5
                      · rw [hg1] at h5; nomatch h5
                    · by_cases hi1 : i = d' + 1
                      · subst hi1
                        rw [List.getElem?_append_right (by rw [hpfx_len]), hpfx_len,
                          Nat.sub_self] at h3
                        rcases hg_cases with hno0 | ⟨hg0, _⟩
                        · exact hno0 0 h3
                        · rw [hg0] at h3; nomatch h3
                      · by_cases hi2 : i = d' + 2
                        · subst hi2
                          rw [List.getElem?_append_left (by rw [hpfx_len]; omega), hpfx_get (d' + 2 + 1) (by omega),
                            if_pos (by omega)] at h1
                          nomatch h1
                        · by_cases hi3 : i = d' + 3
                          · subst hi3
                            rw [List.getElem?_append_left (by rw [hpfx_len]; omega), hpfx_get (d' + 3) (by omega),
                              if_pos rfl] at h0
                            nomatch h0
                          · have hige : d' + 4 ≤ i := by omega
                            rw [List.getElem?_append_right (by rw [hpfx_len]; omega), hpfx_len] at h0 h1 h2 h3 h4 h5
                            exact hg_inv (i - (d' + 4)) ⟨h0,
                              by rwa [show (i - (d' + 4)) + 1 = i + 1 - (d' + 4) by omega],
                              by rwa [show (i - (d' + 4)) + 2 = i + 2 - (d' + 4) by omega],
                              by rwa [show (i - (d' + 4)) + 3 = i + 3 - (d' + 4) by omega],
                              by rwa [show (i - (d' + 4)) + 4 = i + 4 - (d' + 4) by omega],
                              by rwa [show (i - (d' + 4)) + 5 = i + 5 - (d' + 4) by omega]⟩

private lemma coalesced_R : ∀ {xs : List (TokR × ℕ)}, validR xs = true → GuardedCoalescedWord specR .rw xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_R (validR_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := fullR_inv (f :: rest) hv
      have hpow : (specR.word .rw ^ 2) = [(1 : Fin 2), 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0] := rfl
      have get_eq : ∀ (k : ℕ) (b : Fin 2), k < 6 →
          ([(1 : Fin 2), 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0])[k]? = some b →
          (fullNonTw specR .rw (f :: rest))[p.length + k]? = some b := by
        intro k b hk hb
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [takeNonTwPrefix_eq_take] at hq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 12; omega), hb] at hq
        exact getElem?_take_some hq.symm
      exact hno p.length
        ⟨get_eq 0 1 (by omega) rfl, get_eq 1 1 (by omega) rfl, get_eq 2 1 (by omega) rfl,
         get_eq 3 0 (by omega) rfl, get_eq 4 1 (by omega) rfl, get_eq 5 0 (by omega) rfl⟩

-- Global Injectivity (`encL_inj`, `encR_inj`, `evalStackCfg_inj`)

private lemma lb_cons_inj {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ :=
  ⟨by have h0 := congrArg ListBlank.head h; rwa [ListBlank.head_cons, ListBlank.head_cons] at h0,
   by have ht := congrArg ListBlank.tail h; rwa [ListBlank.tail_cons, ListBlank.tail_cons] at ht⟩

private lemma listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private def notHeadL (t : TokL) : List (TokL × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private def notHeadR (t : TokR) : List (TokR × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private lemma encL_head_zero_of_z (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.z, d) :: xs)).head = 0 := by
  rw [encL_cons_z, lb_pow_0_succ, ListBlank.head_cons]

private lemma encL_head_one_of_o (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.o, d) :: xs)).head = 1 := by
  rw [encL_cons_o, lb_pow_1_succ, ListBlank.head_cons]

private lemma encL_head_zero_of_w (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.w, d) :: xs)).head = 0 := by
  rw [encL_cons_w, lb_pow_w_succ, ListBlank.head_cons]

private lemma encL_head_zero_of_not_o {xs : List (TokL × ℕ)} (h : notHeadL .o xs) :
    (encGuardedHalf specL xs).head = 0 := by
  cases xs with
  | nil => exact head_default
  | cons g rest =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | o => exact False.elim (h rfl)
      | z => exact encL_head_zero_of_z dg rest
      | w => exact encL_head_zero_of_w dg rest

private lemma encL_ne_default_of_valid_cons : ∀ {f : TokL × ℕ} {xs : List (TokL × ℕ)},
    validL (f :: xs) = true → encGuardedHalf specL (f :: xs) ≠ default
  | (.o, d), xs, _ => by
      intro heq
      have h0 := congrArg ListBlank.head heq
      rw [encL_head_one_of_o, head_default] at h0; nomatch h0
  | (.w, d), xs, _ => by
      intro heq
      rw [encL_cons_w, lb_pow_w_succ] at heq
      have h1 := congrArg (fun t : ListBlank (Fin 2) => t.tail.head) heq
      rw [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at h1; nomatch h1
  | (.z, _), [], hv => by nomatch hv
  | (.z, d), f₂ :: rest, hv => by
      intro heq
      rw [encL_cons_z] at heq
      have hstrip : ∀ (k : ℕ) (t : ListBlank (Fin 2)),
          (([0] : List (Fin 2)) ^ k) +> t = default → t = default := by
        intro k t hk
        induction k with
        | zero => exact hk
        | succ k ih =>
            rw [lb_pow_0_succ] at hk
            have ht := congrArg ListBlank.tail hk
            rw [ListBlank.tail_cons, tail_default] at ht; exact ih ht
      exact encL_ne_default_of_valid_cons (validL_tail hv) (hstrip (d + 1) _ heq)

private lemma encL_z_vs_011111_absurd {d₁ : ℕ} {xs₁ : List (TokL × ℕ)} {t : ListBlank (Fin 2)}
    (hv1 : validL ((.z, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specL ((.z, d₁) :: xs₁) =
      (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t) :
    False := by
  cases d₁ with
  | succ d₁' =>
      rw [encL_cons_z, lb_pow_0_succ, lb_pow_0_succ] at heq
      have ht1 := (lb_cons_inj heq).2
      have hhd := congrArg ListBlank.head ht1
      rw [ListBlank.head_cons, ListBlank.head_cons] at hhd; nomatch hhd
  | zero =>
      cases xs₁ with
      | nil => nomatch hv1
      | cons g rest₁ =>
          rcases g with ⟨tg, k⟩
          cases tg with
          | z => nomatch hv1
          | w => nomatch hv1
          | o =>
              have hvo : validL ((.o, k) :: rest₁) = true := validL_tail hv1
              have hnot_o : notHeadL .o rest₁ := by
                cases rest₁ with
                | nil => trivial
                | cons g2 _ =>
                    rcases g2 with ⟨tg2, _⟩
                    cases tg2 with
                    | o => nomatch hvo
                    | z => exact fun h => nomatch h
                    | w => exact fun h => nomatch h
              have hr0 := encL_head_zero_of_not_o hnot_o
              rw [encL_cons_z] at heq
              change (0 : Fin 2) >> encGuardedHalf specL ((.o, k) :: rest₁) = _ at heq
              have ht1 := (lb_cons_inj heq).2
              match k with
              | 0 =>
                  rw [encL_cons_o] at ht1
                  change (1 : Fin 2) >> encGuardedHalf specL rest₁ = _ at ht1
                  have h := congrArg ListBlank.head (lb_cons_inj ht1).2
                  rw [hr0, ListBlank.head_cons] at h; nomatch h
              | 1 =>
                  rw [encL_cons_o] at ht1
                  change (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₁ = _ at ht1
                  have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj ht1).2).2
                  rw [hr0, ListBlank.head_cons] at h; nomatch h
              | 2 =>
                  rw [encL_cons_o] at ht1
                  change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₁ = _ at ht1
                  have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj (lb_cons_inj ht1).2).2).2
                  rw [hr0, ListBlank.head_cons] at h; nomatch h
              | 3 =>
                  rw [encL_cons_o] at ht1
                  change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                    encGuardedHalf specL rest₁ = _ at ht1
                  have h := congrArg ListBlank.head
                    (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj ht1).2).2).2).2
                  rw [hr0, ListBlank.head_cons] at h; nomatch h
              | _ + 4 => nomatch hv1

private lemma encL_o_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (h1 : notHeadL .o xs₁) (h2 : notHeadL .o xs₂)
    (heq : encGuardedHalf specL ((.o, d₁) :: xs₁) = encGuardedHalf specL ((.o, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encL_cons_o, encL_cons_o] at heq
          change (1 : Fin 2) >> encGuardedHalf specL xs₁ = (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encL_cons_o, encL_cons_o] at heq
          change (1 : Fin 2) >> encGuardedHalf specL xs₁ =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons, encL_head_zero_of_not_o h1] at hhd
          nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encL_cons_o, encL_cons_o] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons, encL_head_zero_of_not_o h2] at hhd
          nomatch hhd
      | succ d₂' =>
          rw [encL_cons_o, encL_cons_o] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encL_cons_o, ← encL_cons_o] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encL_w_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (h1 : notHeadL .w xs₁) (h2 : notHeadL .w xs₂)
    (hv1 : validL xs₁ = true) (hv2 : validL xs₂ = true)
    (heq : encGuardedHalf specL ((.w, d₁) :: xs₁) = encGuardedHalf specL ((.w, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  have hnotw : ∀ {xs : List (TokL × ℕ)}, validL xs = true → notHeadL .w xs →
      ∀ t, encGuardedHalf specL xs =
        (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> t → False := by
    intro xs hv hnt t h
    cases xs with
    | nil =>
        rw [encL_nil] at h
        have h1' := congrArg (fun x : ListBlank (Fin 2) => x.tail.head) h
        rw [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h1'; nomatch h1'
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | w => exact False.elim (hnt rfl)
        | o =>
            have h0 := congrArg ListBlank.head h
            rw [encL_head_one_of_o, ListBlank.head_cons] at h0; nomatch h0
        | z => exact encL_z_vs_011111_absurd hv h
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encL_cons_w, encL_cons_w] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2).2).2⟩
      | succ d₂' =>
          rw [encL_cons_w, encL_cons_w] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2).2).2
          rw [lb_pow_w_succ] at htail
          exact False.elim (hnotw hv1 h1 _ htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encL_cons_w, encL_cons_w] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              encGuardedHalf specL xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2).2).2
          rw [lb_pow_w_succ] at htail
          exact False.elim (hnotw hv2 h2 _ htail.symm)
      | succ d₂' =>
          rw [encL_cons_w, encL_cons_w] at heq
          change (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
              ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2).2).2
          rw [← encL_cons_w, ← encL_cons_w] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encL_z_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validL ((.z, d₁) :: xs₁) = true) (hv2 : validL ((.z, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specL ((.z, d₁) :: xs₁) = encGuardedHalf specL ((.z, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  have hh1 : (encGuardedHalf specL xs₁).head = 1 := by
    cases xs₁ with
    | nil => nomatch hv1
    | cons g rest₁ =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | z => nomatch hv1
        | w => nomatch hv1
        | o => exact encL_head_one_of_o dg rest₁
  have hh2 : (encGuardedHalf specL xs₂).head = 1 := by
    cases xs₂ with
    | nil => nomatch hv2
    | cons g rest₂ =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | z => nomatch hv2
        | w => nomatch hv2
        | o => exact encL_head_one_of_o dg rest₂
  clear hv1 hv2
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encL_cons_z, encL_cons_z] at heq
          change (0 : Fin 2) >> encGuardedHalf specL xs₁ = (0 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encL_cons_z, encL_cons_z] at heq
          change (0 : Fin 2) >> encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [hh1, lb_pow_0_succ, ListBlank.head_cons] at hhd; nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encL_cons_z, encL_cons_z] at heq
          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [hh2, lb_pow_0_succ, ListBlank.head_cons] at hhd; nomatch hhd
      | succ d₂' =>
          rw [encL_cons_z, encL_cons_z] at heq
          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encL_cons_z, ← encL_cons_z] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encL_inj : ∀ {xs₁ xs₂ : List (TokL × ℕ)},
    validL xs₁ = true → validL xs₂ = true →
    encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, hv2, heq => absurd heq.symm (encL_ne_default_of_valid_cons hv2)
  | f :: _, [], hv1, _, heq => absurd heq (encL_ne_default_of_valid_cons hv1)
  | (.o, _) :: _, (.z, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq
      rw [encL_head_one_of_o, encL_head_zero_of_z] at h; nomatch h
  | (.o, _) :: _, (.w, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq
      rw [encL_head_one_of_o, encL_head_zero_of_w] at h; nomatch h
  | (.z, _) :: _, (.o, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq
      rw [encL_head_zero_of_z, encL_head_one_of_o] at h; nomatch h
  | (.w, _) :: _, (.o, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq
      rw [encL_head_zero_of_w, encL_head_one_of_o] at h; nomatch h
  | (.z, _) :: _, (.w, d₂) :: rest₂, hv1, _, heq => by
      rw [encL_cons_w, lb_pow_w_succ] at heq
      exact False.elim (encL_z_vs_011111_absurd hv1 heq)
  | (.w, d₁) :: rest₁, (.z, _) :: _, _, hv2, heq => by
      have hs := heq.symm
      rw [encL_cons_w, lb_pow_w_succ] at hs
      exact False.elim (encL_z_vs_011111_absurd hv2 hs)
  | (.o, d₁) :: rest₁, (.o, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadL .o rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg with | o => nomatch hv1 | z => exact fun h => nomatch h | w => exact fun h => nomatch h
      have h2 : notHeadL .o rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg with | o => nomatch hv2 | z => exact fun h => nomatch h | w => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encL_o_cancel d₁ d₂ h1 h2 heq
      rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]
  | (.w, d₁) :: rest₁, (.w, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadL .w rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg with | w => nomatch hv1 | z => exact fun h => nomatch h | o => exact fun h => nomatch h
      have h2 : notHeadL .w rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg with | w => nomatch hv2 | z => exact fun h => nomatch h | o => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encL_w_cancel d₁ d₂ h1 h2 (validL_tail hv1) (validL_tail hv2) heq
      rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]
  | (.z, d₁) :: rest₁, (.z, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encL_z_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encL_inj (validL_tail hv1) (validL_tail hv2) hr]

-- Right-side injectivity (`encR_inj`)

private lemma encR_head_one (f : TokR × ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR (f :: xs)).head = 1 := by
  rcases f with ⟨t, d⟩
  cases t with
  | o => rw [encR_cons_o, lb_pow_1_succ, ListBlank.head_cons]
  | r10 => rw [encR_cons_r10, lb_pow_10_succ, ListBlank.head_cons]
  | rw => rw [encR_cons_rw, lb_pow_rw_succ, ListBlank.head_cons]

private lemma encR_ne_default_of_cons (f : TokR × ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (f :: xs) ≠ default := by
  intro heq
  have h0 := congrArg ListBlank.head heq
  rw [encR_head_one, head_default] at h0; nomatch h0

private lemma encR_o_vs_10_absurd {d₁ : ℕ} {xs₁ : List (TokR × ℕ)} {t : ListBlank (Fin 2)}
    (hv1 : validR ((.o, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specR ((.o, d₁) :: xs₁) = (1 : Fin 2) >> (0 : Fin 2) >> t) :
    False := by
  cases xs₁ with
  | nil => nomatch hv1
  | cons g rest₁ =>
      rcases g with ⟨tg, dg⟩
      by_cases htg : tg = .o
      · subst htg; nomatch hv1
      · rw [encR_cons_o, lb_pow_1_succ] at heq
        have ht1 := (lb_cons_inj heq).2
        have h1 : ((([1] : List (Fin 2)) ^ d₁) +> encGuardedHalf specR ((tg, dg) :: rest₁)).head = 1 := by
          cases d₁ with
          | zero => exact encR_head_one _ _
          | succ _ => rw [lb_pow_1_succ, ListBlank.head_cons]
        have hhd := congrArg ListBlank.head ht1
        rw [h1, ListBlank.head_cons] at hhd; nomatch hhd

private lemma encR_r10_vs_11_absurd {d₁ : ℕ} {xs₁ : List (TokR × ℕ)} {t : ListBlank (Fin 2)}
    (heq : encGuardedHalf specR ((.r10, d₁) :: xs₁) = (1 : Fin 2) >> (1 : Fin 2) >> t) :
    False := by
  rw [encR_cons_r10, lb_pow_10_succ] at heq
  have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
  rw [ListBlank.head_cons, ListBlank.head_cons] at hhd; nomatch hhd

private lemma encR_o_vs_111010_absurd {d₁ : ℕ} {xs₁ : List (TokR × ℕ)} {t : ListBlank (Fin 2)}
    (hv1 : validR ((.o, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specR ((.o, d₁) :: xs₁) =
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t) :
    False := by
  cases xs₁ with
  | nil => nomatch hv1
  | cons g rest₁ =>
      rcases g with ⟨tg, k⟩
      cases tg with
      | o => nomatch hv1
      | rw =>
          match d₁ with
          | 0 =>
              rw [encR_cons_o, encR_cons_rw, lb_pow_rw_succ] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> _ = _ at heq
              have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
              rw [ListBlank.head_cons, ListBlank.head_cons] at h; nomatch h
          | 1 =>
              rw [encR_cons_o, encR_cons_rw, lb_pow_rw_succ] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> _ = _ at heq
              have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
              rw [ListBlank.head_cons, ListBlank.head_cons] at h; nomatch h
          | 2 =>
              rw [encR_cons_o, encR_cons_rw, lb_pow_rw_succ] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> _ = _ at heq
              have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
              rw [ListBlank.head_cons, ListBlank.head_cons] at h; nomatch h
          | d₁' + 3 =>
              rw [encR_cons_o, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ] at heq
              have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
              rw [ListBlank.head_cons, ListBlank.head_cons] at h; nomatch h
      | r10 =>
          match d₁ with
          | 0 =>
              rw [encR_cons_o, encR_cons_r10, lb_pow_10_succ] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> _ = _ at heq
              have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj heq).2).2
              rw [ListBlank.head_cons, ListBlank.head_cons] at h; nomatch h
          | 1 =>
              cases k with
              | succ _ => nomatch hv1
              | zero =>
                  have hvr : validR ((.r10, 0) :: rest₁) = true := validR_tail hv1
                  rw [encR_cons_o, encR_cons_r10] at heq
                  change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                    encGuardedHalf specR rest₁ = _ at heq
                  have ht4 := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
                  cases rest₁ with
                  | nil =>
                      rw [encR_nil] at ht4
                      have h := congrArg ListBlank.head ht4
                      rw [head_default, ListBlank.head_cons] at h; nomatch h
                  | cons g2 rest₂ =>
                      rcases g2 with ⟨tg2, dg2⟩
                      cases tg2 with
                      | r10 => nomatch hvr
                      | rw =>
                          rw [encR_cons_rw, lb_pow_rw_succ] at ht4
                          have h := congrArg ListBlank.head (lb_cons_inj ht4).2
                          rw [ListBlank.head_cons, ListBlank.head_cons] at h; nomatch h
                      | o => exact encR_o_vs_10_absurd (validR_tail hvr) ht4
          | 2 =>
              rw [encR_cons_o, encR_cons_r10, lb_pow_10_succ] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> _ = _ at heq
              have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
              rw [ListBlank.head_cons, ListBlank.head_cons] at h; nomatch h
          | d₁' + 3 =>
              rw [encR_cons_o, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ, lb_pow_1_succ] at heq
              have h := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
              rw [ListBlank.head_cons, ListBlank.head_cons] at h; nomatch h

private lemma encR_r10_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (h1 : notHeadR .r10 xs₁) (h2 : notHeadR .r10 xs₂)
    (hv1 : validR xs₁ = true) (hv2 : validR xs₂ = true)
    (heq : encGuardedHalf specR ((.r10, d₁) :: xs₁) = encGuardedHalf specR ((.r10, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  have hnot10 : ∀ {xs : List (TokR × ℕ)}, validR xs = true → notHeadR .r10 xs →
      ∀ t, encGuardedHalf specR xs = (1 : Fin 2) >> (0 : Fin 2) >> t → False := by
    intro xs hv hnt t h
    cases xs with
    | nil =>
        rw [encR_nil] at h
        have h0 := congrArg ListBlank.head h
        rw [head_default, ListBlank.head_cons] at h0; nomatch h0
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | r10 => exact False.elim (hnt rfl)
        | rw =>
            rw [encR_cons_rw, lb_pow_rw_succ] at h
            have h1' := congrArg ListBlank.head (lb_cons_inj h).2
            rw [ListBlank.head_cons, ListBlank.head_cons] at h1'; nomatch h1'
        | o => exact encR_o_vs_10_absurd hv h
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encR_cons_r10, encR_cons_r10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj heq).2).2⟩
      | succ d₂' =>
          rw [encR_cons_r10, encR_cons_r10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_10_succ] at htail
          exact False.elim (hnot10 hv1 h1 _ htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encR_cons_r10, encR_cons_r10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_10_succ] at htail
          exact False.elim (hnot10 hv2 h2 _ htail.symm)
      | succ d₂' =>
          rw [encR_cons_r10, encR_cons_r10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encR_cons_r10, ← encR_cons_r10] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encR_rw_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (h1 : notHeadR .rw xs₁) (h2 : notHeadR .rw xs₂)
    (hv1 : validR xs₁ = true) (hv2 : validR xs₂ = true)
    (heq : encGuardedHalf specR ((.rw, d₁) :: xs₁) = encGuardedHalf specR ((.rw, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  have hnotrw : ∀ {xs : List (TokR × ℕ)}, validR xs = true → notHeadR .rw xs →
      ∀ t, encGuardedHalf specR xs =
        (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> t → False := by
    intro xs hv hnt t h
    cases xs with
    | nil =>
        rw [encR_nil] at h
        have h0 := congrArg ListBlank.head h
        rw [head_default, ListBlank.head_cons] at h0; nomatch h0
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | rw => exact False.elim (hnt rfl)
        | r10 => exact encR_r10_vs_11_absurd h
        | o => exact encR_o_vs_111010_absurd hv h
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encR_cons_rw, encR_cons_rw] at heq
          change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              encGuardedHalf specR xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2).2).2⟩
      | succ d₂' =>
          rw [encR_cons_rw, encR_cons_rw] at heq
          change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2).2).2
          rw [lb_pow_rw_succ] at htail
          exact False.elim (hnotrw hv1 h1 _ htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encR_cons_rw, encR_cons_rw] at heq
          change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              encGuardedHalf specR xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2).2).2
          rw [lb_pow_rw_succ] at htail
          exact False.elim (hnotrw hv2 h2 _ htail.symm)
      | succ d₂' =>
          rw [encR_cons_rw, encR_cons_rw] at heq
          change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
              ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2).2).2
          rw [← encR_cons_rw, ← encR_cons_rw] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma validR_o_dec {d : ℕ} {xs : List (TokR × ℕ)}
    (hv : validR ((.o, d + 1) :: xs) = true) : validR ((.o, d) :: xs) = true := by
  cases xs with
  | nil => nomatch hv
  | cons g rest =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | o => nomatch hv
      | rw => exact hv
      | r10 =>
          cases dg with
          | succ _ => nomatch hv
          | zero => cases d <;> exact hv

private lemma encR_o_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (hv1 : validR ((.o, d₁) :: xs₁) = true) (hv2 : validR ((.o, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specR ((.o, d₁) :: xs₁) = encGuardedHalf specR ((.o, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encR_cons_o, encR_cons_o] at heq
          change (1 : Fin 2) >> encGuardedHalf specR xs₁ = (1 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encR_cons_o, encR_cons_o] at heq
          change (1 : Fin 2) >> encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have ht := (lb_cons_inj heq).2
          rw [← encR_cons_o] at ht
          have hv2' := validR_o_dec hv2
          cases xs₁ with
          | nil => nomatch hv1
          | cons g rest₁ =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | o => nomatch hv1
              | r10 =>
                  rw [encR_cons_r10, lb_pow_10_succ] at ht
                  exact False.elim (encR_o_vs_10_absurd hv2' ht.symm)
              | rw =>
                  rw [encR_cons_rw, lb_pow_rw_succ] at ht
                  exact False.elim (encR_o_vs_111010_absurd hv2' ht.symm)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encR_cons_o, encR_cons_o] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          have ht := (lb_cons_inj heq).2
          rw [← encR_cons_o] at ht
          have hv1' := validR_o_dec hv1
          cases xs₂ with
          | nil => nomatch hv2
          | cons g rest₂ =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | o => nomatch hv2
              | r10 =>
                  rw [encR_cons_r10, lb_pow_10_succ] at ht
                  exact False.elim (encR_o_vs_10_absurd hv1' ht)
              | rw =>
                  rw [encR_cons_rw, lb_pow_rw_succ] at ht
                  exact False.elim (encR_o_vs_111010_absurd hv1' ht)
      | succ d₂' =>
          rw [encR_cons_o, encR_cons_o] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have ht := (lb_cons_inj heq).2
          rw [← encR_cons_o, ← encR_cons_o] at ht
          have ⟨hd, hr⟩ := ih d₂' (validR_o_dec hv1) (validR_o_dec hv2) ht
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encR_inj : ∀ {xs₁ xs₂ : List (TokR × ℕ)},
    validR xs₁ = true → validR xs₂ = true →
    encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, _, heq => absurd heq.symm (encR_ne_default_of_cons f _)
  | f :: _, [], _, _, heq => absurd heq (encR_ne_default_of_cons f _)
  | (.o, _) :: _, (.r10, d₂) :: rest₂, hv1, _, heq => by
      rw [encR_cons_r10, lb_pow_10_succ] at heq
      exact False.elim (encR_o_vs_10_absurd hv1 heq)
  | (.r10, d₁) :: rest₁, (.o, _) :: _, _, hv2, heq => by
      have hs := heq.symm; rw [encR_cons_r10, lb_pow_10_succ] at hs
      exact False.elim (encR_o_vs_10_absurd hv2 hs)
  | (.o, _) :: _, (.rw, d₂) :: rest₂, hv1, _, heq => by
      rw [encR_cons_rw, lb_pow_rw_succ] at heq
      exact False.elim (encR_o_vs_111010_absurd hv1 heq)
  | (.rw, d₁) :: rest₁, (.o, _) :: _, _, hv2, heq => by
      have hs := heq.symm; rw [encR_cons_rw, lb_pow_rw_succ] at hs
      exact False.elim (encR_o_vs_111010_absurd hv2 hs)
  | (.r10, _) :: _, (.rw, d₂) :: rest₂, _, _, heq => by
      rw [encR_cons_rw, lb_pow_rw_succ] at heq
      exact False.elim (encR_r10_vs_11_absurd heq)
  | (.rw, d₁) :: rest₁, (.r10, _) :: _, _, _, heq => by
      have hs := heq.symm; rw [encR_cons_rw, lb_pow_rw_succ] at hs
      exact False.elim (encR_r10_vs_11_absurd hs)
  | (.o, d₁) :: rest₁, (.o, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encR_o_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]
  | (.r10, d₁) :: rest₁, (.r10, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadR .r10 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg with | r10 => nomatch hv1 | o => exact fun h => nomatch h | rw => exact fun h => nomatch h
      have h2 : notHeadR .r10 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg with | r10 => nomatch hv2 | o => exact fun h => nomatch h | rw => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encR_r10_cancel d₁ d₂ h1 h2 (validR_tail hv1) (validR_tail hv2) heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]
  | (.rw, d₁) :: rest₁, (.rw, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadR .rw rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg with | rw => nomatch hv1 | o => exact fun h => nomatch h | r10 => exact fun h => nomatch h
      have h2 : notHeadR .rw rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ =>
            rcases g with ⟨tg, _⟩
            cases tg with | rw => nomatch hv2 | o => exact fun h => nomatch h | r10 => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encR_rw_cancel d₁ d₂ h1 h2 (validR_tail hv1) (validR_tail hv2) heq
      rw [hd, encR_inj (validR_tail hv1) (validR_tail hv2) hr]

private lemma evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro ⟨m₁, L₁, R₁⟩ ⟨m₂, L₂, R₂⟩ hv1 hv2 heq
  have ⟨_, hhdR1, hvL1, hvR1⟩ := (evalValid_iff _).mp hv1
  have ⟨_, hhdR2, hvL2, hvR2⟩ := (evalValid_iff _).mp hv2
  dsimp only at hhdR1 hhdR2 hvL1 hvR1 hvL2 hvR2
  cases m₁ with
  | mBR0 =>
      cases m₂ with
      | mBR0 =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            congrArg (fun c => c.tape.left) heq
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ := by
            have ht := congrArg (fun c => c.tape.right) heq
            simpa [ListBlank.tail_cons] using ht
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mBR1 =>
          cases R₂ with
          | nil => nomatch hhdR2
          | cons f₂ rest₂ =>
              have hh := congrArg (fun c => c.tape.head) heq
              simp only [evalStackCfg] at hh
              rw [ListBlank.head_cons, encR_head_one] at hh; nomatch hh
      | mDR | mFL | mCL | mEL =>
          have hq := congrArg Cfg.q heq; nomatch hq
  | mBR1 =>
      cases m₂ with
      | mBR0 =>
          cases R₁ with
          | nil => nomatch hhdR1
          | cons f₁ rest₁ =>
              have hh := congrArg (fun c => c.tape.head) heq
              simp only [evalStackCfg] at hh
              rw [ListBlank.head_cons, encR_head_one] at hh; nomatch hh
      | mBR1 =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            congrArg (fun c => c.tape.left) heq
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.right) heq)
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mDR | mFL | mCL | mEL =>
          have hq := congrArg Cfg.q heq; nomatch hq
  | mDR =>
      cases m₂ with
      | mDR =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            congrArg (fun c => c.tape.left) heq
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.right) heq)
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mBR0 | mBR1 | mFL | mCL | mEL =>
          have hq := congrArg Cfg.q heq; nomatch hq
  | mFL =>
      cases m₂ with
      | mFL =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.left) heq)
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            congrArg (fun c => c.tape.right) heq
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mBR0 | mBR1 | mDR | mCL | mEL =>
          have hq := congrArg Cfg.q heq; nomatch hq
  | mCL =>
      cases m₂ with
      | mCL =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.left) heq)
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            congrArg (fun c => c.tape.right) heq
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mBR0 | mBR1 | mDR | mFL | mEL =>
          have hq := congrArg Cfg.q heq; nomatch hq
  | mEL =>
      cases m₂ with
      | mEL =>
          simp only [evalStackCfg] at heq
          have hL : encGuardedHalf specL L₁ = encGuardedHalf specL L₂ :=
            listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq)
              (congrArg (fun c => c.tape.left) heq)
          have hR : encGuardedHalf specR R₁ = encGuardedHalf specR R₂ :=
            congrArg (fun c => c.tape.right) heq
          rw [encL_inj hvL1 hvL2 hL, encR_inj hvR1 hvR2 hR]
      | mBR0 | mBR1 | mDR | mFL | mCL =>
          have hq := congrArg Cfg.q heq; nomatch hq

-- ============================================================================
-- Section 5: Soundness Theorems & Structural Audits
-- ============================================================================

-- ============================================================================
-- Section 5a: Stack Operator Validity, Encoding, Bit-Length, & JBLU Combinators
-- ============================================================================

private def notHeadO : List (TokL × ℕ) → Prop
  | (.o, _) :: _ => False
  | _ => True

private def notHeadR10 : List (TokR × ℕ) → Prop
  | (.r10, _) :: _ => False
  | _ => True

private lemma validL_cons_z_inv {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.z, d) :: rest) = true) :
    ∃ a rest2, rest = (.o, a) :: rest2 ∧ validL ((.o, a) :: rest2) = true := by
  cases rest with
  | nil => nomatch hv
  | cons f rest2 =>
      rcases f with ⟨t, a⟩
      cases t with
      | z => nomatch hv
      | w => nomatch hv
      | o => exact ⟨a, rest2, rfl, validL_tail hv⟩

private lemma validL_cons_o_notHeadO {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validL ((.o, d) :: rest) = true) : notHeadO rest := by
  cases rest with
  | nil => trivial
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | o => nomatch hv
      | z => trivial
      | w => trivial

private lemma validL_o_any (k d : ℕ) {rest : List (TokL × ℕ)}
    (hv : validL ((.o, d) :: rest) = true) : validL ((.o, k) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | o => nomatch hv
      | z => exact hv
      | w => exact hv

private lemma validL_w_any (k d : ℕ) {rest : List (TokL × ℕ)}
    (hv : validL ((.w, d) :: rest) = true) : validL ((.w, k) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | w => nomatch hv
      | z => exact hv
      | o => exact hv

private lemma validR_r10_any (k d : ℕ) {rest : List (TokR × ℕ)}
    (hv : validR ((.r10, d) :: rest) = true) : validR ((.r10, k) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | r10 => nomatch hv
      | o => exact hv
      | rw => exact hv

private lemma validR_rw_any (k d : ℕ) {rest : List (TokR × ℕ)}
    (hv : validR ((.rw, d) :: rest) = true) : validR ((.rw, k) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | rw => nomatch hv
      | o => exact hv
      | r10 => exact hv

-- `pushO`
private lemma headL_pushO (m : StackMode) (k : ℕ) (xs : List (TokL × ℕ)) :
    headL m (pushO k xs) = true := by
  cases xs with
  | nil => cases m <;> rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> cases m <;> rfl

private lemma validL_pushO (k : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    validL (pushO k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o => exact validL_o_any (d + k + 1) d hv
      | z => exact hv
      | w => exact hv

private lemma pushO_of_notHeadO (k : ℕ) {xs : List (TokL × ℕ)} (hno : notHeadO xs) :
    pushO k xs = (.o, k) :: xs := by
  cases xs with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | o => exact False.elim hno
      | z => rfl
      | w => rfl

private lemma encL_pushO (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushO k xs) = (([1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specL xs := by
  cases xs with
  | nil => change encGuardedHalf specL [(.o, k)] = _; rw [encL_cons_o]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o =>
          change encGuardedHalf specL ((.o, d + k + 1) :: rest) = _
          rw [encL_cons_o (d + k + 1), encL_cons_o d, ← append_assoc_lb, ← list_pow_add,
            show d + k + 1 + 1 = (k + 1) + (d + 1) by omega]
      | z => change encGuardedHalf specL ((.o, k) :: (.z, d) :: rest) = _; rw [encL_cons_o]
      | w => change encGuardedHalf specL ((.o, k) :: (.w, d) :: rest) = _; rw [encL_cons_o]

private lemma blL_z (d : ℕ) : guardedFrameBitLen specL (.z, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blL_o (d : ℕ) : guardedFrameBitLen specL (.o, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blL_w (d : ℕ) : guardedFrameBitLen specL (.w, d) = 6 * (d + 1) := by
  change 6 * (1 * d + 1) = 6 * (d + 1); omega
private lemma blR_o (d : ℕ) : guardedFrameBitLen specR (.o, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blR_r10 (d : ℕ) : guardedFrameBitLen specR (.r10, d) = 2 * (d + 1) := by
  change 2 * (1 * d + 1) = 2 * (d + 1); omega
private lemma blR_rw (d : ℕ) : guardedFrameBitLen specR (.rw, d) = 6 * (d + 1) := by
  change 6 * (1 * d + 1) = 6 * (d + 1); omega

private lemma bl_cons {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) (xs : List (Tok × ℕ)) :
    guardedStackBitLen spec (f :: xs) = guardedFrameBitLen spec f + guardedStackBitLen spec xs := rfl

private lemma bl_append {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (a b : List (Tok × ℕ)) :
    guardedStackBitLen spec (a ++ b) = guardedStackBitLen spec a + guardedStackBitLen spec b := by
  induction a with
  | nil => simp [guardedStackBitLen_nil, guardedStackBitLen_cons]
  | cons f xs ih =>
      change guardedFrameBitLen spec f + guardedStackBitLen spec (xs ++ b) =
        (guardedFrameBitLen spec f + guardedStackBitLen spec xs) + guardedStackBitLen spec b
      rw [ih]; omega

private lemma blL_pushO (k : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushO k xs) = (k + 1) + guardedStackBitLen specL xs := by
  cases xs with
  | nil => change guardedFrameBitLen specL (.o, k) + 0 = (k + 1) + 0; rw [blL_o]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o =>
          change guardedFrameBitLen specL (.o, d + k + 1) + guardedStackBitLen specL rest =
            (k + 1) + (guardedFrameBitLen specL (.o, d) + guardedStackBitLen specL rest)
          rw [blL_o, blL_o]; omega
      | z => dsimp [pushO]; simp only [guardedStackBitLen_cons, blL_z, blL_o]
      | w => dsimp [pushO]; simp only [guardedStackBitLen_cons, blL_w, blL_o]

-- `pushW`
private lemma notHeadO_pushW (k : ℕ) (xs : List (TokL × ℕ)) : notHeadO (pushW k xs) := by
  cases xs with
  | nil => trivial
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> trivial

private lemma validL_pushW (k : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    validL (pushW k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | w => exact validL_w_any (d + k + 1) d hv
      | z => exact hv
      | o => exact hv

private lemma encL_pushW (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushW k xs) =
      (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specL xs := by
  cases xs with
  | nil => change encGuardedHalf specL [(.w, k)] = _; rw [encL_cons_w]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | w =>
          change encGuardedHalf specL ((.w, d + k + 1) :: rest) = _
          rw [encL_cons_w (d + k + 1), encL_cons_w d, ← append_assoc_lb, ← list_pow_add,
            show d + k + 1 + 1 = (k + 1) + (d + 1) by omega]
      | z => change encGuardedHalf specL ((.w, k) :: (.z, d) :: rest) = _; rw [encL_cons_w]
      | o => change encGuardedHalf specL ((.w, k) :: (.o, d) :: rest) = _; rw [encL_cons_w]

private lemma blL_pushW (k : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushW k xs) = 6 * (k + 1) + guardedStackBitLen specL xs := by
  cases xs with
  | nil => change guardedFrameBitLen specL (.w, k) + 0 = 6 * (k + 1) + 0; rw [blL_w]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | w =>
          change guardedFrameBitLen specL (.w, d + k + 1) + guardedStackBitLen specL rest =
            6 * (k + 1) + (guardedFrameBitLen specL (.w, d) + guardedStackBitLen specL rest)
          rw [blL_w, blL_w]; omega
      | z => dsimp [pushW]; simp only [guardedStackBitLen_cons, blL_w]; try omega
      | o => dsimp [pushW]; simp only [guardedStackBitLen_cons, blL_w]; try omega

-- `pushZ`
private lemma notHeadO_pushZ (k : ℕ) (xs : List (TokL × ℕ)) : notHeadO (pushZ k xs) := by
  cases xs with
  | nil => trivial
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z => trivial
      | w => cases d <;> trivial
      | o =>
          cases k with
          | succ _ => trivial
          | zero =>
              match d with
              | 0 | 1 | 2 | 3 => trivial
              | 4 => exact notHeadO_pushW 0 rest
              | _ + 5 => trivial

private lemma headL_pushZ_cons (m : StackMode) (k : ℕ) (f : TokL × ℕ) (rest : List (TokL × ℕ)) :
    headL m (pushZ k (f :: rest)) = true := by
  rcases f with ⟨t, d⟩
  cases t with
  | z => cases m <;> rfl
  | w => cases d <;> cases m <;> rfl
  | o =>
      cases k with
      | succ _ => cases m <;> rfl
      | zero =>
          match d with
          | 0 | 1 | 2 | 3 => cases m <;> rfl
          | 4 =>
              cases rest with
              | nil => cases m <;> rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> cases m <;> rfl
          | _ + 5 => cases m <;> rfl

private lemma validL_z_succ_o (k a : ℕ) {rest : List (TokL × ℕ)}
    (hv : validL ((.o, a) :: rest) = true) :
    validL ((.z, k + 1) :: (.o, a) :: rest) = true := by
  match a with
  | 0 | 1 | 2 | 3 | _ + 4 => exact hv

private lemma validL_pushZ (k : ℕ) {xs : List (TokL × ℕ)} (hv : validL xs = true) :
    validL (pushZ k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z =>
          obtain ⟨a, rest2, rfl, hvo⟩ := validL_cons_z_inv hv
          exact validL_z_succ_o (d + k) a hvo
      | w =>
          cases d with
          | zero =>
              have hvo : validL (pushO 4 rest) = true := validL_pushO 4 (validL_tail hv)
              cases rest with
              | nil => exact validL_z_succ_o k 4 hvo
              | cons g r2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | o => exact validL_z_succ_o k (dg + 5) hvo
                  | z => exact validL_z_succ_o k 4 hvo
                  | w => nomatch hv
          | succ d' =>
              have hvw : validL ((.w, d') :: rest) = true := validL_w_any d' (d' + 1) hv
              exact validL_z_succ_o k 4 hvw
      | o =>
          cases k with
          | succ k' => exact validL_z_succ_o k' d hv
          | zero =>
              match d with
              | 0 | 1 | 2 | 3 => exact hv
              | 4 => exact validL_pushW 0 (validL_tail hv)
              | d' + 5 => exact validL_o_any d' (d' + 5) hv

private lemma pow_0_default : ∀ n : ℕ, (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default
  | 0 => rfl
  | n + 1 => by rw [lb_pow_0_succ, pow_0_default n, zero_cons_default]

private lemma encL_pushZ (k : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushZ k xs) = (([0] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specL xs := by
  cases xs with
  | nil =>
      change (default : ListBlank (Fin 2)) = (([0] : List (Fin 2)) ^ (k + 1)) +> default
      rw [pow_0_default]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | z =>
          change encGuardedHalf specL ((.z, d + k + 1) :: rest) = _
          rw [encL_cons_z (d + k + 1), encL_cons_z d, ← append_assoc_lb, ← list_pow_add,
            show d + k + 1 + 1 = (k + 1) + (d + 1) by omega]
      | w =>
          cases d with
          | zero =>
              change encGuardedHalf specL ((.z, k + 1) :: pushO 4 rest) = _
              rw [encL_cons_z, encL_pushO, encL_cons_w,
                list_pow_add [0] (k + 1) 1, append_assoc_lb]
              rfl
          | succ d' =>
              change encGuardedHalf specL ((.z, k + 1) :: (.o, 4) :: (.w, d') :: rest) = _
              rw [encL_cons_z, encL_cons_o, encL_cons_w (d' + 1), encL_cons_w d',
                list_pow_add [0] (k + 1) 1, append_assoc_lb, lb_pow_w_succ]
              rfl
      | o =>
          cases k with
          | succ k' =>
              change encGuardedHalf specL ((.z, k' + 1) :: (.o, d) :: rest) = _
              rw [encL_cons_z]
          | zero =>
              match d with
              | 0 | 1 | 2 | 3 =>
                  change encGuardedHalf specL ((.z, 0) :: (.o, _) :: rest) = _
                  rw [encL_cons_z]
              | 4 =>
                  change encGuardedHalf specL (pushW 0 rest) = _
                  rw [encL_pushW, encL_cons_o]; rfl
              | d' + 5 =>
                  change encGuardedHalf specL ((.w, 0) :: (.o, d') :: rest) = _
                  rw [encL_cons_w, encL_cons_o d', encL_cons_o (d' + 5),
                    show d' + 5 + 1 = 5 + (d' + 1) by omega,
                    list_pow_add [1] 5 (d' + 1), append_assoc_lb]; rfl

private lemma blL_pushZ_cons (k : ℕ) (f : TokL × ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushZ k (f :: rest)) =
      (k + 1) + guardedStackBitLen specL (f :: rest) := by
  rcases f with ⟨t, d⟩
  cases t with
  | z =>
      change guardedFrameBitLen specL (.z, d + k + 1) + guardedStackBitLen specL rest =
        (k + 1) + (guardedFrameBitLen specL (.z, d) + guardedStackBitLen specL rest)
      rw [blL_z, blL_z]; omega
  | w =>
      cases d with
      | zero =>
          change guardedFrameBitLen specL (.z, k + 1) + guardedStackBitLen specL (pushO 4 rest) =
            (k + 1) + (guardedFrameBitLen specL (.w, 0) + guardedStackBitLen specL rest)
          rw [blL_z, blL_pushO, blL_w]; omega
      | succ d' =>
          change guardedFrameBitLen specL (.z, k + 1) +
            (guardedFrameBitLen specL (.o, 4) +
              (guardedFrameBitLen specL (.w, d') + guardedStackBitLen specL rest)) =
            (k + 1) + (guardedFrameBitLen specL (.w, d' + 1) + guardedStackBitLen specL rest)
          rw [blL_z, blL_o, blL_w, blL_w]; omega
  | o =>
      cases k with
      | succ k' =>
          dsimp [pushZ]; simp only [guardedStackBitLen_cons, blL_z]; try omega
      | zero =>
          match d with
          | 0 | 1 | 2 | 3 =>
              dsimp [pushZ]; simp only [guardedStackBitLen_cons, blL_z]; try omega
          | 4 =>
              change guardedStackBitLen specL (pushW 0 rest) =
                1 + (guardedFrameBitLen specL (.o, 4) + guardedStackBitLen specL rest)
              rw [blL_pushW, blL_o]; omega
          | d' + 5 =>
              change guardedFrameBitLen specL (.w, 0) +
                (guardedFrameBitLen specL (.o, d') + guardedStackBitLen specL rest) =
                1 + (guardedFrameBitLen specL (.o, d' + 5) + guardedStackBitLen specL rest)
              rw [blL_w, blL_o, blL_o]; omega

-- `pushR10` and `pushRW`
private lemma headR_pushR10 (m : StackMode) (k : ℕ) (xs : List (TokR × ℕ)) :
    headR m (pushR10 k xs) = true := by
  cases xs with
  | nil => cases m <;> rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> cases m <;> rfl

private lemma headR_pushRW (m : StackMode) (k : ℕ) (xs : List (TokR × ℕ)) :
    headR m (pushRW k xs) = true := by
  cases xs with
  | nil => cases m <;> rfl
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> cases m <;> rfl

private lemma notHeadR10_pushRW (k : ℕ) (xs : List (TokR × ℕ)) : notHeadR10 (pushRW k xs) := by
  cases xs with
  | nil => trivial
  | cons f _ => rcases f with ⟨t, _⟩; cases t <;> trivial

private lemma pushR10_of_notHeadR10 (k : ℕ) {xs : List (TokR × ℕ)} (hno : notHeadR10 xs) :
    pushR10 k xs = (.r10, k) :: xs := by
  cases xs with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, _⟩
      cases t with
      | r10 => exact False.elim hno
      | o => rfl
      | rw => rfl

private lemma validR_pushR10 (k : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushR10 k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | r10 => exact validR_r10_any (d + k + 1) d hv
      | o => exact hv
      | rw => exact hv

private lemma validR_pushRW (k : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (pushRW k xs) = true := by
  cases xs with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | rw => exact validR_rw_any (d + k + 1) d hv
      | o => exact hv
      | r10 => exact hv

private lemma encR_pushR10 (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushR10 k xs) = (([1, 0] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specR xs := by
  cases xs with
  | nil => change encGuardedHalf specR [(.r10, k)] = _; rw [encR_cons_r10]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | r10 =>
          change encGuardedHalf specR ((.r10, d + k + 1) :: rest) = _
          rw [encR_cons_r10 (d + k + 1), encR_cons_r10 d, ← append_assoc_lb, ← list_pow_add,
            show d + k + 1 + 1 = (k + 1) + (d + 1) by omega]
      | o => change encGuardedHalf specR ((.r10, k) :: (.o, d) :: rest) = _; rw [encR_cons_r10]
      | rw => change encGuardedHalf specR ((.r10, k) :: (.rw, d) :: rest) = _; rw [encR_cons_r10]

private lemma encR_pushRW (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushRW k xs) =
      (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specR xs := by
  cases xs with
  | nil => change encGuardedHalf specR [(.rw, k)] = _; rw [encR_cons_rw]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | rw =>
          change encGuardedHalf specR ((.rw, d + k + 1) :: rest) = _
          rw [encR_cons_rw (d + k + 1), encR_cons_rw d, ← append_assoc_lb, ← list_pow_add,
            show d + k + 1 + 1 = (k + 1) + (d + 1) by omega]
      | o => change encGuardedHalf specR ((.rw, k) :: (.o, d) :: rest) = _; rw [encR_cons_rw]
      | r10 => change encGuardedHalf specR ((.rw, k) :: (.r10, d) :: rest) = _; rw [encR_cons_rw]

private lemma blR_pushR10 (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushR10 k xs) = 2 * (k + 1) + guardedStackBitLen specR xs := by
  cases xs with
  | nil => change guardedFrameBitLen specR (.r10, k) + 0 = 2 * (k + 1) + 0; rw [blR_r10]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | r10 =>
          change guardedFrameBitLen specR (.r10, d + k + 1) + guardedStackBitLen specR rest =
            2 * (k + 1) + (guardedFrameBitLen specR (.r10, d) + guardedStackBitLen specR rest)
          rw [blR_r10, blR_r10]; omega
      | o => dsimp [pushR10]; simp only [guardedStackBitLen_cons, blR_r10]; try omega
      | rw => dsimp [pushR10]; simp only [guardedStackBitLen_cons, blR_r10]; try omega

private lemma blR_pushRW (k : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushRW k xs) = 6 * (k + 1) + guardedStackBitLen specR xs := by
  cases xs with
  | nil => change guardedFrameBitLen specR (.rw, k) + 0 = 6 * (k + 1) + 0; rw [blR_rw]
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | rw =>
          change guardedFrameBitLen specR (.rw, d + k + 1) + guardedStackBitLen specR rest =
            6 * (k + 1) + (guardedFrameBitLen specR (.rw, d) + guardedStackBitLen specR rest)
          rw [blR_rw, blR_rw]; omega
      | o => dsimp [pushRW]; simp only [guardedStackBitLen_cons, blR_rw]; try omega
      | r10 => dsimp [pushRW]; simp only [guardedStackBitLen_cons, blR_rw]; try omega

-- `bumpR` via clean helper `tailRW`
private def tailRW (e : ℕ) (rest : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match e with
  | 0 => pushRW 0 rest
  | e' + 1 => (.rw, 0) :: (.r10, e') :: rest

private lemma bumpR_r10_succ_succ (k' e : ℕ) (rest : List (TokR × ℕ)) :
    bumpR (k' + 1) ((.r10, e + 1) :: rest) =
      match k' with
      | 0 => tailRW e rest
      | m + 1 => (.o, m) :: tailRW e rest := by
  cases k' <;> cases e <;> rfl

private lemma bumpR_o_r10_succ (k d0 e : ℕ) (rest2 : List (TokR × ℕ)) :
    bumpR k ((.o, d0) :: (.r10, e + 1) :: rest2) =
      match d0 + k with
      | 0 => tailRW e rest2
      | m + 1 => (.o, m) :: tailRW e rest2 := by
  change (match d0 + k with
    | 0 => match e with | 0 => pushRW 0 rest2 | e' + 1 => (.rw, 0) :: (.r10, e') :: rest2
    | m + 1 => (.o, m) :: match e with | 0 => pushRW 0 rest2 | e' + 1 => (.rw, 0) :: (.r10, e') :: rest2) = _
  unfold tailRW
  cases d0 + k <;> cases e <;> rfl

private lemma tailRW_ne_nil (e : ℕ) (rest : List (TokR × ℕ)) : tailRW e rest ≠ [] := by
  cases e with
  | zero =>
      cases rest with
      | nil => intro h; nomatch h
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> intro h <;> nomatch h
  | succ _ => intro h; nomatch h

private lemma notHeadR10_tailRW (e : ℕ) (rest : List (TokR × ℕ)) : notHeadR10 (tailRW e rest) := by
  cases e with
  | zero => exact notHeadR10_pushRW 0 rest
  | succ _ => trivial

private lemma bumpR_ne_nil (k : ℕ) (xs : List (TokR × ℕ)) : bumpR k xs ≠ [] := by
  cases xs with
  | nil => cases k <;> intro h <;> nomatch h
  | cons f rest =>
      rcases f with ⟨t, d0⟩
      cases t with
      | rw => intro h; nomatch h
      | r10 =>
          cases k with
          | zero => intro h; nomatch h
          | succ k' =>
              cases d0 with
              | zero => intro h; nomatch h
              | succ e =>
                  rw [bumpR_r10_succ_succ]
                  cases k' with
                  | zero => exact tailRW_ne_nil e rest
                  | succ _ => intro h; nomatch h
      | o =>
          cases rest with
          | nil => intro h; nomatch h
          | cons g rest2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | o => intro h; nomatch h
              | rw => intro h; nomatch h
              | r10 =>
                  cases dg with
                  | zero => intro h; nomatch h
                  | succ e =>
                      rw [bumpR_o_r10_succ]
                      cases d0 + k with
                      | zero => exact tailRW_ne_nil e rest2
                      | succ _ => intro h; nomatch h

private lemma headR_bumpR (m : StackMode) (k : ℕ) (xs : List (TokR × ℕ)) :
    headR m (bumpR k xs) = true := by
  cases h : bumpR k xs with
  | nil => exact False.elim (bumpR_ne_nil k xs h)
  | cons _ _ => cases m <;> rfl

private lemma notHeadR10_bumpR_cons (k : ℕ) (f : TokR × ℕ) (rest : List (TokR × ℕ)) :
    notHeadR10 (bumpR k (f :: rest)) := by
  rcases f with ⟨t, d0⟩
  cases t with
  | rw => trivial
  | r10 =>
      cases k with
      | zero => trivial
      | succ k' =>
          cases d0 with
          | zero => trivial
          | succ e =>
              rw [bumpR_r10_succ_succ]
              cases k' with
              | zero => exact notHeadR10_tailRW e rest
              | succ _ => trivial
  | o =>
      cases rest with
      | nil => trivial
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | o => trivial
          | rw => trivial
          | r10 =>
              cases dg with
              | zero => trivial
              | succ e =>
                  rw [bumpR_o_r10_succ]
                  cases d0 + k with
                  | zero => exact notHeadR10_tailRW e rest2
                  | succ _ => trivial

private lemma validR_o_cons_rw (m : ℕ) {xs : List (TokR × ℕ)}
    (hrw : ∃ d r, xs = (.rw, d) :: r) (hv : validR xs = true) :
    validR ((.o, m) :: xs) = true := by
  rcases hrw with ⟨_, _, rfl⟩
  exact hv

private lemma tailRW_props (e : ℕ) {rest : List (TokR × ℕ)}
    (hv : validR ((.r10, e + 1) :: rest) = true) :
    validR (tailRW e rest) = true ∧ ∃ d r, tailRW e rest = (.rw, d) :: r := by
  cases e with
  | zero =>
      refine ⟨validR_pushRW 0 (validR_tail hv), ?_⟩
      cases rest with
      | nil => exact ⟨0, [], rfl⟩
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | rw => exact ⟨dg + 1, r2, rfl⟩
          | o => exact ⟨0, (.o, dg) :: r2, rfl⟩
          | r10 => exact ⟨0, (.r10, dg) :: r2, rfl⟩
  | succ e' =>
      exact ⟨validR_r10_any e' (e' + 2) hv, 0, (.r10, e') :: rest, rfl⟩

private lemma validR_bumpR (k : ℕ) {xs : List (TokR × ℕ)} (hv : validR xs = true) :
    validR (bumpR k xs) = true := by
  cases xs with
  | nil =>
      cases k with
      | zero => rfl
      | succ k' => cases k' <;> rfl
  | cons f rest =>
      rcases f with ⟨t, d0⟩
      cases t with
      | rw => exact hv
      | r10 =>
          cases k with
          | zero => cases d0 <;> exact hv
          | succ k' =>
              cases d0 with
              | zero => exact hv
              | succ e =>
                  rw [bumpR_r10_succ_succ]
                  have ⟨hvt, hrw⟩ := tailRW_props e hv
                  cases k' with
                  | zero => exact hvt
                  | succ m => exact validR_o_cons_rw m hrw hvt
      | o =>
          cases rest with
          | nil => nomatch hv
          | cons g rest2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | o => nomatch hv
              | rw => exact hv
              | r10 =>
                  cases dg with
                  | zero => exact hv
                  | succ e =>
                      rw [bumpR_o_r10_succ]
                      have ⟨hvt, hrw⟩ := tailRW_props e (validR_tail hv)
                      cases d0 + k with
                      | zero => exact hvt
                      | succ m => exact validR_o_cons_rw m hrw hvt

private lemma encR_tailRW (e : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR (tailRW e rest) =
      (([1, 1, 1, 0, 1, 0] : List (Fin 2)) +> ((([1, 0] : List (Fin 2)) ^ e) +> encGuardedHalf specR rest)) := by
  cases e with
  | zero => unfold tailRW; rw [encR_pushRW]; rfl
  | succ e' => unfold tailRW; rw [encR_cons_rw, encR_cons_r10]; rfl

private lemma encR_bumpR (k : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (bumpR k xs) = (([1] : List (Fin 2)) ^ (k + 1)) +> encGuardedHalf specR xs := by
  cases xs with
  | nil =>
      cases k with
      | zero =>
          change encGuardedHalf specR [(.r10, 0)] = _
          rw [encR_cons_r10, encR_nil]
          change (1 : Fin 2) >> ((0 : Fin 2) >> default) = (1 : Fin 2) >> default
          rw [zero_cons_default]
      | succ k' =>
          change encGuardedHalf specR [(.o, k'), (.r10, 0)] = _
          rw [encR_cons_o, encR_cons_r10, encR_nil,
            list_pow_add [1] (k' + 1) 1, append_assoc_lb]
          change ((([1] : List (Fin 2)) ^ (k' + 1)) +> ((1 : Fin 2) >> ((0 : Fin 2) >> default))) =
            ((([1] : List (Fin 2)) ^ (k' + 1)) +> ((1 : Fin 2) >> default))
          rw [zero_cons_default]
  | cons f rest =>
      rcases f with ⟨t, d0⟩
      cases t with
      | rw => change encGuardedHalf specR ((.o, k) :: (.rw, d0) :: rest) = _; rw [encR_cons_o]
      | r10 =>
          cases k with
          | zero => change encGuardedHalf specR ((.o, 0) :: (.r10, d0) :: rest) = _; rw [encR_cons_o]
          | succ k' =>
              cases d0 with
              | zero => change encGuardedHalf specR ((.o, k' + 1) :: (.r10, 0) :: rest) = _; rw [encR_cons_o]
              | succ e =>
                  rw [bumpR_r10_succ_succ]
                  cases k' with
                  | zero =>
                      dsimp only
                      rw [encR_tailRW, encR_cons_r10, lb_pow_10_succ, lb_pow_10_succ]; rfl
                  | succ m =>
                      dsimp only
                      rw [encR_cons_o, encR_tailRW, encR_cons_r10,
                        show m + 1 + 1 + 1 = (m + 1) + 2 by omega,
                        list_pow_add [1] (m + 1) 2, append_assoc_lb,
                        lb_pow_10_succ, lb_pow_10_succ]; rfl
      | o =>
          cases rest with
          | nil =>
              change encGuardedHalf specR ((.o, d0 + k + 1) :: []) = _
              rw [encR_cons_o (d0 + k + 1), encR_cons_o d0, ← append_assoc_lb, ← list_pow_add,
                show d0 + k + 1 + 1 = (k + 1) + (d0 + 1) by omega]
          | cons g rest2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | o =>
                  change encGuardedHalf specR ((.o, d0 + k + 1) :: (.o, dg) :: rest2) = _
                  rw [encR_cons_o (d0 + k + 1), encR_cons_o d0, ← append_assoc_lb, ← list_pow_add,
                    show d0 + k + 1 + 1 = (k + 1) + (d0 + 1) by omega]
              | rw =>
                  change encGuardedHalf specR ((.o, d0 + k + 1) :: (.rw, dg) :: rest2) = _
                  rw [encR_cons_o (d0 + k + 1), encR_cons_o d0, ← append_assoc_lb, ← list_pow_add,
                    show d0 + k + 1 + 1 = (k + 1) + (d0 + 1) by omega]
              | r10 =>
                  cases dg with
                  | zero =>
                      change encGuardedHalf specR ((.o, d0 + k + 1) :: (.r10, 0) :: rest2) = _
                      rw [encR_cons_o (d0 + k + 1), encR_cons_o d0, ← append_assoc_lb, ← list_pow_add,
                        show d0 + k + 1 + 1 = (k + 1) + (d0 + 1) by omega]
                  | succ e =>
                      rw [bumpR_o_r10_succ, encR_cons_o d0, encR_cons_r10, ← append_assoc_lb, ← list_pow_add]
                      cases hm : d0 + k with
                      | zero =>
                          dsimp only
                          rw [encR_tailRW, show (k + 1) + (d0 + 1) = 2 by omega,
                            lb_pow_10_succ, lb_pow_10_succ]; rfl
                      | succ m =>
                          dsimp only
                          rw [encR_cons_o m, encR_tailRW,
                            show (k + 1) + (d0 + 1) = (m + 1) + 2 by omega,
                            list_pow_add [1] (m + 1) 2, append_assoc_lb,
                            lb_pow_10_succ, lb_pow_10_succ]; rfl

private lemma bumpR_bumpR (k₁ k₂ : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    bumpR k₁ (bumpR k₂ R) = bumpR (k₁ + k₂ + 1) R := by
  apply encR_inj (validR_bumpR k₁ (validR_bumpR k₂ hv)) (validR_bumpR (k₁ + k₂ + 1) hv)
  rw [encR_bumpR, encR_bumpR, encR_bumpR, ← append_assoc_lb, ← list_pow_add,
    show (k₁ + 1) + (k₂ + 1) = k₁ + k₂ + 1 + 1 by omega]

private lemma blR_tailRW (e : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR (tailRW e rest) = 2 * e + 6 + guardedStackBitLen specR rest := by
  cases e with
  | zero => unfold tailRW; rw [blR_pushRW]
  | succ e' =>
      unfold tailRW
      change guardedFrameBitLen specR (.rw, 0) +
        (guardedFrameBitLen specR (.r10, e') + guardedStackBitLen specR rest) = _
      rw [blR_rw, blR_r10]; omega

private lemma blR_bumpR_nil (k : ℕ) : guardedStackBitLen specR (bumpR k []) = k + 2 := by
  cases k with
  | zero => rfl
  | succ k' =>
      change guardedFrameBitLen specR (.o, k') + (guardedFrameBitLen specR (.r10, 0) + 0) = _
      rw [blR_o, blR_r10]

private lemma blR_bumpR_cons (k : ℕ) (f : TokR × ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR (bumpR k (f :: rest)) =
      (k + 1) + guardedStackBitLen specR (f :: rest) := by
  rcases f with ⟨t, d0⟩
  cases t with
  | rw => dsimp [bumpR]; simp only [guardedStackBitLen_cons, blR_o]; try omega
  | r10 =>
      cases k with
      | zero => dsimp [bumpR]; simp only [guardedStackBitLen_cons, blR_r10, blR_o]
      | succ k' =>
          cases d0 with
          | zero => dsimp [bumpR]; simp only [guardedStackBitLen_cons, blR_o, blR_r10]; try omega
          | succ e =>
              rw [bumpR_r10_succ_succ]
              cases k' with
              | zero =>
                  dsimp only
                  change guardedStackBitLen specR (tailRW e rest) =
                    2 + (guardedFrameBitLen specR (.r10, e + 1) + guardedStackBitLen specR rest)
                  rw [blR_tailRW, blR_r10]; omega
              | succ m =>
                  dsimp only
                  change guardedFrameBitLen specR (.o, m) + guardedStackBitLen specR (tailRW e rest) =
                    (m + 3) + (guardedFrameBitLen specR (.r10, e + 1) + guardedStackBitLen specR rest)
                  rw [blR_o, blR_tailRW, blR_r10]; omega
  | o =>
      cases rest with
      | nil =>
          change guardedFrameBitLen specR (.o, d0 + k + 1) + 0 =
            (k + 1) + (guardedFrameBitLen specR (.o, d0) + 0)
          rw [blR_o, blR_o]; omega
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | o =>
              change guardedFrameBitLen specR (.o, d0 + k + 1) + _ =
                (k + 1) + (guardedFrameBitLen specR (.o, d0) + _)
              rw [blR_o, blR_o]; omega
          | rw =>
              change guardedFrameBitLen specR (.o, d0 + k + 1) + _ =
                (k + 1) + (guardedFrameBitLen specR (.o, d0) + _)
              rw [blR_o, blR_o]; omega
          | r10 =>
              cases dg with
              | zero =>
                  change guardedFrameBitLen specR (.o, d0 + k + 1) + _ =
                    (k + 1) + (guardedFrameBitLen specR (.o, d0) + _)
                  rw [blR_o, blR_o]; omega
              | succ e =>
                  rw [bumpR_o_r10_succ]
                  cases hm : d0 + k with
                  | zero =>
                      dsimp only
                      change guardedStackBitLen specR (tailRW e rest2) =
                        (k + 1) + (guardedFrameBitLen specR (.o, d0) +
                          (guardedFrameBitLen specR (.r10, e + 1) + guardedStackBitLen specR rest2))
                      rw [blR_tailRW, blR_o, blR_r10]; omega
                  | succ m =>
                      dsimp only
                      change guardedFrameBitLen specR (.o, m) + guardedStackBitLen specR (tailRW e rest2) =
                        (k + 1) + (guardedFrameBitLen specR (.o, d0) +
                          (guardedFrameBitLen specR (.r10, e + 1) + guardedStackBitLen specR rest2))
                      rw [blR_o, blR_tailRW, blR_o, blR_r10]; omega

private lemma blR_bumpR_ge (k : ℕ) (xs : List (TokR × ℕ)) :
    (k + 1) + guardedStackBitLen specR xs ≤ guardedStackBitLen specR (bumpR k xs) := by
  cases xs with
  | nil => rw [blR_bumpR_nil]; change (k + 1) + 0 ≤ k + 2; omega
  | cons f rest => rw [blR_bumpR_cons]

-- `HalfUpdate` generic & operator lemmas
private lemma hu_id {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) :
    HalfUpdate spec xs xs 0 0 false :=
  Or.inl ⟨[], [], xs, rfl, rfl, rfl, rfl, rfl⟩

private lemma hu_pop_head {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok) (f : Tok × ℕ) (rest : List (Tok × ℕ)) :
    HalfUpdate spec (f :: rest) rest (guardedFrameBitLen spec f) 0 false :=
  Or.inl ⟨[f], [], rest, rfl, rfl, (Nat.add_zero _).symm, rfl, rfl⟩

private lemma hu_prepend {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (u₀ : List (Tok × ℕ)) {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec (u₀ ++ xs) xs' (guardedStackBitLen spec u₀ + rd) wr p := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨u₀ ++ u, v, rest, (List.append_assoc _ _ _).symm, rfl, (bl_append spec u₀ u).symm, rfl, rfl⟩
  · refine Or.inr ⟨u₀ ++ u, v, t, d, d', rest, (List.append_assoc _ _ _).symm, rfl, hst, ?_, hwr, hp⟩
    rw [bl_append, hrd, Nat.add_assoc]

private lemma hu_prepend_out {Γ Tok : Type*} (spec : GuardedStackSpec Γ Tok)
    (v₀ : List (Tok × ℕ)) {xs xs' : List (Tok × ℕ)} {rd wr : ℕ} {p : Bool}
    (h : HalfUpdate spec xs xs' rd wr p) :
    HalfUpdate spec xs (v₀ ++ xs') rd (guardedStackBitLen spec v₀ + wr) p := by
  rcases h with ⟨u, v, rest, rfl, rfl, rfl, rfl, rfl⟩ | ⟨u, v, t, d, d', rest, rfl, rfl, hst, hrd, hwr, hp⟩
  · exact Or.inl ⟨u, v₀ ++ v, rest, rfl, (List.append_assoc _ _ _).symm, rfl, (bl_append spec v₀ v).symm, rfl⟩
  · refine Or.inr ⟨u, v₀ ++ v, t, d, d', rest, rfl, (List.append_assoc _ _ _).symm, hst, hrd, ?_, hp⟩
    rw [bl_append, hwr, Nat.add_assoc]

private lemma hu_pushO (k : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushO k xs) 0 (k + 1) false := by
  cases xs with
  | nil =>
      exact Or.inl ⟨[], [(.o, k)], [], rfl, rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, Nat.add_zero], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | o =>
          refine Or.inr ⟨[], [], .o, d, d + k + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
          · exact (decide_eq_false (by omega)).symm
      | z =>
          exact Or.inl ⟨[], [(.o, k)], (.z, d) :: rest, rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, Nat.add_zero], rfl⟩
      | w =>
          exact Or.inl ⟨[], [(.o, k)], (.w, d) :: rest, rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, Nat.add_zero], rfl⟩

private lemma hu_pushW (k : ℕ) (xs : List (TokL × ℕ)) :
    HalfUpdate specL xs (pushW k xs) 0 (6 * (k + 1)) false := by
  cases xs with
  | nil =>
      exact Or.inl ⟨[], [(.w, k)], [], rfl, rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w, Nat.add_zero], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | w =>
          refine Or.inr ⟨[], [], .w, d, d + k + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
          · exact (decide_eq_false (by omega)).symm
      | z =>
          exact Or.inl ⟨[], [(.w, k)], (.z, d) :: rest, rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w, Nat.add_zero], rfl⟩
      | o =>
          exact Or.inl ⟨[], [(.w, k)], (.o, d) :: rest, rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w, Nat.add_zero], rfl⟩

private lemma hu_pushR10 (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushR10 k xs) 0 (2 * (k + 1)) false := by
  cases xs with
  | nil =>
      exact Or.inl ⟨[], [(.r10, k)], [], rfl, rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_r10, Nat.add_zero], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | r10 =>
          refine Or.inr ⟨[], [], .r10, d, d + k + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
          · exact (decide_eq_false (by omega)).symm
      | o =>
          exact Or.inl ⟨[], [(.r10, k)], (.o, d) :: rest, rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_r10, Nat.add_zero], rfl⟩
      | rw =>
          exact Or.inl ⟨[], [(.r10, k)], (.rw, d) :: rest, rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_r10, Nat.add_zero], rfl⟩

private lemma hu_pushRW (k : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushRW k xs) 0 (6 * (k + 1)) false := by
  cases xs with
  | nil =>
      exact Or.inl ⟨[], [(.rw, k)], [], rfl, rfl, rfl,
        by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_rw, Nat.add_zero], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | rw =>
          refine Or.inr ⟨[], [], .rw, d, d + k + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
          · exact (decide_eq_false (by omega)).symm
      | o =>
          exact Or.inl ⟨[], [(.rw, k)], (.o, d) :: rest, rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_rw, Nat.add_zero], rfl⟩
      | r10 =>
          exact Or.inl ⟨[], [(.rw, k)], (.r10, d) :: rest, rfl, rfl, rfl,
            by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_rw, Nat.add_zero], rfl⟩

private lemma hu_pushZ (k : ℕ) (xs : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL xs (pushZ k xs) rd wr p ∧
      rd ≤ 6 ∧ wr ≤ k + 7 ∧
      (p = true → guardedStackBitLen specL xs < guardedStackBitLen specL (pushZ k xs)) := by
  cases xs with
  | nil => exact ⟨0, 0, false, hu_id specL [], by omega, by omega, fun h => by nomatch h⟩
  | cons f rest =>
      have hgt : guardedStackBitLen specL (f :: rest) < guardedStackBitLen specL (pushZ k (f :: rest)) := by
        rw [blL_pushZ_cons]; omega
      rcases f with ⟨t, d⟩
      cases t with
      | z =>
          refine ⟨0, k + 1, false,
            Or.inr ⟨[], [], .z, d, d + k + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega, fun _ => hgt⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
          · exact (decide_eq_false (by omega)).symm
      | w =>
          cases d with
          | zero =>
              have h1 := hu_prepend_out specL [(.z, k + 1)] (hu_prepend specL [(.w, 0)] (hu_pushO 4 rest))
              have hb1 : guardedStackBitLen specL [(.w, 0)] + 0 = 6 := rfl
              have hb2 : guardedStackBitLen specL [(.z, k + 1)] + 5 = k + 7 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, Nat.add_zero]
              rw [hb1, hb2] at h1
              exact ⟨6, k + 7, false, h1, by omega, by omega, fun _ => hgt⟩
          | succ d' =>
              refine ⟨6, k + 7, decide (2 ≤ d' + 1),
                Or.inr ⟨[], [(.z, k + 1), (.o, 4)], .w, d' + 1, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega, fun _ => hgt⟩
              · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
              · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
              · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      | o =>
          cases k with
          | succ k' =>
              exact ⟨0, k' + 2, false,
                Or.inl ⟨[], [(.z, k' + 1)], (.o, d) :: rest, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, Nat.add_zero], rfl⟩,
                by omega, by omega, fun _ => hgt⟩
          | zero =>
              match d with
              | 0 | 1 | 2 | 3 =>
                  exact ⟨0, 1, false,
                    Or.inl ⟨[], [(.z, 0)], (.o, _) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                    by omega, by omega, fun _ => hgt⟩
              | 4 =>
                  have h1 := hu_prepend specL [(.o, 4)] (hu_pushW 0 rest)
                  have hb : guardedStackBitLen specL [(.o, 4)] + 0 = 5 := rfl
                  rw [hb] at h1
                  exact ⟨5, 6, false, h1, by omega, by omega, fun _ => hgt⟩
              | d' + 5 =>
                  refine ⟨5, 6, true,
                    Or.inr ⟨[], [(.w, 0)], .o, d' + 5, d', rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                    by omega, by omega, fun _ => hgt⟩
                  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
                  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
                  · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private def optOHead : ℕ → List (TokR × ℕ)
  | 0 => []
  | m + 1 => [(.o, m)]

private lemma blR_optOHead (k : ℕ) : guardedStackBitLen specR (optOHead k) = k := by
  cases k with
  | zero => rfl
  | succ m => simp only [optOHead, guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, Nat.add_zero]

private lemma hu_bumpR (k : ℕ) {R : List (TokR × ℕ)} (hv : validR R = true) :
    ∃ rd wr p, HalfUpdate specR R (bumpR k R) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ k + 6 ∧ (p = true → R ≠ []) := by
  cases R with
  | nil =>
      exact ⟨0, guardedStackBitLen specR (bumpR k []), false,
        Or.inl ⟨[], bumpR k [], [], rfl, (List.append_nil _).symm, rfl, rfl, rfl⟩,
        by omega, by rw [blR_bumpR_nil]; omega, fun h => by nomatch h⟩
  | cons f rest =>
      have hne : f :: rest ≠ [] := fun h => nomatch h
      rcases f with ⟨t, d0⟩
      cases t with
      | rw =>
          exact ⟨0, k + 1, false,
            Or.inl ⟨[], [(.o, k)], (.rw, d0) :: rest, rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, Nat.add_zero], rfl⟩,
            by omega, by omega, fun _ => hne⟩
      | r10 =>
          cases k with
          | zero =>
              exact ⟨0, 1, false,
                Or.inl ⟨[], [(.o, 0)], (.r10, d0) :: rest, rfl, rfl, rfl, rfl, rfl⟩,
                by omega, by omega, fun _ => hne⟩
          | succ k' =>
              cases d0 with
              | zero =>
                  exact ⟨0, k' + 2, false,
                    Or.inl ⟨[], [(.o, k' + 1)], (.r10, 0) :: rest, rfl, rfl, rfl,
                      by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, Nat.add_zero], rfl⟩,
                    by omega, by omega, fun _ => hne⟩
              | succ e =>
                  have heq_out : bumpR (k' + 1) ((.r10, e + 1) :: rest) =
                      optOHead k' ++ tailRW e rest := by
                    rw [bumpR_r10_succ_succ]; cases k' <;> rfl
                  rw [heq_out]
                  cases e with
                  | zero =>
                      dsimp only [tailRW]
                      have h1 := hu_prepend_out specR (optOHead k')
                        (hu_prepend specR [(.r10, 1)] (hu_pushRW 0 rest))
                      rw [blR_optOHead] at h1
                      exact ⟨4, k' + 6, false, h1, by omega, by omega, fun _ => hne⟩
                  | succ e' =>
                      dsimp only [tailRW]
                      refine ⟨4, k' + 6, true,
                        Or.inr ⟨[], optOHead k' ++ [(.rw, 0)], .r10, e' + 2, e', rest,
                          rfl, by cases k' <;> rfl,
                          by decide, ?_, ?_, ?_⟩,
                        by omega, by omega, fun _ => hne⟩
                      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
                      · rw [bl_append, blR_optOHead]
                        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
                      · exact (decide_eq_true ⟨by omega, by omega⟩).symm
      | o =>
          cases rest with
          | nil => nomatch hv
          | cons g rest2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | o => nomatch hv
              | rw =>
                  refine ⟨0, k + 1, false,
                    Or.inr ⟨[], [], .o, d0, d0 + k + 1, (.rw, dg) :: rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                    by omega, by omega, fun _ => hne⟩
                  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
                  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
                  · exact (decide_eq_false (by omega)).symm
              | r10 =>
                  cases dg with
                  | zero =>
                      refine ⟨0, k + 1, false,
                        Or.inr ⟨[], [], .o, d0, d0 + k + 1, (.r10, 0) :: rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                        by omega, by omega, fun _ => hne⟩
                      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
                      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
                      · exact (decide_eq_false (by omega)).symm
                  | succ e =>
                      cases d0 with
                      | succ _ => nomatch hv
                      | zero =>
                          have heq_out : bumpR k ((.o, 0) :: (.r10, e + 1) :: rest2) =
                              optOHead k ++ tailRW e rest2 := by
                            rw [bumpR_o_r10_succ, Nat.zero_add]; cases k <;> rfl
                          rw [heq_out]
                          cases e with
                          | zero =>
                              dsimp only [tailRW]
                              have h1 := hu_prepend_out specR (optOHead k)
                                (hu_prepend specR [(.o, 0), (.r10, 1)] (hu_pushRW 0 rest2))
                              rw [blR_optOHead] at h1
                              exact ⟨5, k + 6, false, h1, by omega, by omega, fun _ => hne⟩
                          | succ e' =>
                              dsimp only [tailRW]
                              refine ⟨5, k + 6, true,
                                Or.inr ⟨[(.o, 0)], optOHead k ++ [(.rw, 0)], .r10, e' + 2, e', rest2,
                                  rfl, by cases k <;> rfl,
                                  by decide, ?_, ?_, ?_⟩,
                                by omega, by omega, fun _ => hne⟩
                              · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
                              · rw [bl_append, blR_optOHead]
                                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
                              · exact (decide_eq_true ⟨by omega, by omega⟩).symm

-- Cushion & `UnifiedJBLU` combinators
private def cushR (m : StackMode) (R : List (TokR × ℕ)) : ℕ :=
  match m, R with
  | .mBR0, _ :: _ => 1
  | _, _ => 0

private lemma cushL_eq (m : StackMode) (L : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) L = 0 := rfl

private lemma cushR_eq (m : StackMode) (R : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) R = cushR m R := by
  cases m <;> cases R <;> rfl

private lemma cushR_of_left {m : StackMode} (hm : modeIsRight m = false) (R : List (TokR × ℕ)) :
    cushR m R = 0 := by
  cases m <;> first | rfl | nomatch hm

private lemma cushR_le_one (m : StackMode) (R : List (TokR × ℕ)) : cushR m R ≤ 1 := by
  unfold cushR; split <;> omega

private lemma jblu_same_R {m₁ m₂ : StackMode}
    {L₁ L₂ : List (TokL × ℕ)} {R₁ R₂ : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {pL : Bool}
    (hm1 : modeIsRight m₁ = true) (_hm2 : modeIsRight m₂ = true)
    (hn : 1 ≤ n)
    (huL : HalfUpdate specL L₁ L₂ rdL wrL pL)
    (huR : HalfUpdate specR R₁ R₂ rdR wrR false)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hle : guardedStackBitLen specL L₁ ≤ guardedStackBitLen specL L₂)
    (hpL : pL = true → guardedStackBitLen specL L₁ < guardedStackBitLen specL L₂) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) L₁) (gsEffCushionLen specR (modePfxR m₁) R₁)
      (gsEffCushionLen specL (modePfxL m₂) L₂) (gsEffCushionLen specR (modePfxR m₂) R₂)
      L₁ L₂ R₁ R₂ n := by
  rw [cushL_eq, cushL_eq, cushR_eq, cushR_eq]
  refine ⟨hn, rdL, wrL, rdR, wrR, pL, false, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ⟨hf, _⟩⟩; nomatch hf
  · intro _; rw [hm1]; exact ⟨Or.inr (by omega), rfl⟩
  · intro hp; exact Or.inl (by have := hpL hp; omega)
  · intro hf; nomatch hf

private lemma jblu_same_L {m₁ m₂ : StackMode}
    {L₁ L₂ : List (TokL × ℕ)} {R₁ R₂ : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {pR : Bool}
    (hm1 : modeIsRight m₁ = false) (hm2 : modeIsRight m₂ = false)
    (hn : 1 ≤ n)
    (huL : HalfUpdate specL L₁ L₂ rdL wrL false)
    (huR : HalfUpdate specR R₁ R₂ rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hle : guardedStackBitLen specR R₁ ≤ guardedStackBitLen specR R₂)
    (hpR : pR = true → guardedStackBitLen specR R₁ < guardedStackBitLen specR R₂) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) L₁) (gsEffCushionLen specR (modePfxR m₁) R₁)
      (gsEffCushionLen specL (modePfxL m₂) L₂) (gsEffCushionLen specR (modePfxR m₂) R₂)
      L₁ L₂ R₁ R₂ n := by
  rw [cushL_eq, cushL_eq, cushR_eq, cushR_eq, cushR_of_left hm1, cushR_of_left hm2]
  refine ⟨hn, rdL, wrL, rdR, wrR, false, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨hf, _⟩, _⟩; nomatch hf
  · intro _; rw [hm1]; exact ⟨Or.inr (by omega), rfl⟩
  · intro hf; nomatch hf
  · intro hp; exact Or.inl (by have := hpR hp; omega)

private lemma jblu_flip_RL {m₁ m₂ : StackMode}
    {L₁ L₂ : List (TokL × ℕ)} {R₁ R₂ : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm1 : modeIsRight m₁ = true) (hm2 : modeIsRight m₂ = false)
    (hn : 1 ≤ n)
    (huL : HalfUpdate specL L₁ L₂ rdL wrL pL)
    (huR : HalfUpdate specR R₁ R₂ rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hpL : pL = true → guardedStackBitLen specL L₁ < guardedStackBitLen specL L₂)
    (hpR : pR = true →
      cushR m₁ R₁ + guardedStackBitLen specR R₁ < guardedStackBitLen specR R₂ ∨
      cushR m₁ R₁ + guardedStackBitLen specL L₁ + guardedStackBitLen specR R₁ ≤
        guardedStackBitLen specL L₂ + guardedStackBitLen specR R₂) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) L₁) (gsEffCushionLen specR (modePfxR m₁) R₁)
      (gsEffCushionLen specL (modePfxL m₂) L₂) (gsEffCushionLen specR (modePfxR m₂) R₂)
      L₁ L₂ R₁ R₂ n := by
  rw [cushL_eq, cushL_eq, cushR_eq, cushR_eq, cushR_of_left hm2]
  refine ⟨hn, rdL, wrL, rdR, wrR, pL, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨hp1, hnot1⟩, _⟩; exact hnot1 (by have := hpL hp1; omega)
  · intro heq; rw [hm1, hm2] at heq; nomatch heq
  · intro hp; exact Or.inl (by have := hpL hp; omega)
  · intro hp
    rcases hpR hp with hlt | hle
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hm1, hm2, by omega⟩

private lemma jblu_flip_LR {m₁ m₂ : StackMode}
    {L₁ L₂ : List (TokL × ℕ)} {R₁ R₂ : List (TokR × ℕ)}
    {n rdL wrL rdR wrR : ℕ} {pL pR : Bool}
    (hm1 : modeIsRight m₁ = false) (hm2 : modeIsRight m₂ = true)
    (hn : 1 ≤ n)
    (huL : HalfUpdate specL L₁ L₂ rdL wrL pL)
    (huR : HalfUpdate specR R₁ R₂ rdR wrR pR)
    (hrd : rdL + rdR ≤ n + 16) (hwr : wrL + wrR ≤ n + 16)
    (hpL : pL = true →
      guardedStackBitLen specL L₁ < guardedStackBitLen specL L₂ ∨
      guardedStackBitLen specL L₁ + guardedStackBitLen specR R₁ ≤
        cushR m₂ R₂ + guardedStackBitLen specL L₂ + guardedStackBitLen specR R₂)
    (hpR : pR = true →
      guardedStackBitLen specR R₁ < cushR m₂ R₂ + guardedStackBitLen specR R₂) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) L₁) (gsEffCushionLen specR (modePfxR m₁) R₁)
      (gsEffCushionLen specL (modePfxL m₂) L₂) (gsEffCushionLen specR (modePfxR m₂) R₂)
      L₁ L₂ R₁ R₂ n := by
  rw [cushL_eq, cushL_eq, cushR_eq, cushR_eq, cushR_of_left hm1]
  refine ⟨hn, rdL, wrL, rdR, wrR, pL, pR, huL, huR, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ⟨hp2, hnot2⟩⟩; exact hnot2 (by have := hpR hp2; omega)
  · intro heq; rw [hm1, hm2] at heq; nomatch heq
  · intro hp
    rcases hpL hp with hlt | hle
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hm1, hm2, by omega⟩
  · intro hp; exact Or.inl (by have := hpR hp; omega)

private abbrev StepSoundProp (s s' : GuardedStackState StackMode TokL TokR) : Prop :=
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

-- ============================================================================
-- Section 5b: Raw-TM Primitives, Constant-Step Micro-Blocks, & 5 Live Sweeps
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
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ = some (L <{{5}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ = some (L <{{2}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_B1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{1}}> R) := rfl
private lemma raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ = some (L <{{5}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ = some (L <{{3}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ = some (L <{{4}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{3}}> R) := rfl
private lemma raw_E0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, L, R⟩⟩ = some (L <{{1}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ = none := rfl
private lemma raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ = some (L <{{0}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ = some (L <{{0}} ((0 : Fin 2) >> R)) := rfl

private lemma tm_FL_w_one (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) [target_tm]⊢^{6} (L <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_F1 _ _)
  have h4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_F1 _ _)
  have h6 : step target_tm (((1 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (L <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))

private lemma tm_BR0_rw_one (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{20} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 20 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h6 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h7 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h8 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h9 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h10 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_E0 _ _)
  have h11 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_B0 _ _)
  have h12 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h13 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_F0 _ _)
  have h14 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_A0 _ _)
  have h15 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h16 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h17 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h18 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h19 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h20 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 19 = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_cons h13 (mstep_cons h14 (mstep_cons h15 (mstep_cons h16 (mstep_cons h17 (mstep_cons h18 (mstep_cons h19 (mstep_0 _)))))))))))))))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_cons h13 (mstep_cons h14 (mstep_cons h15 (mstep_cons h16 (mstep_cons h17 (mstep_cons h18 (mstep_cons h19 (mstep_cons h20 (mstep_0 _)))))))))))))))))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_F10_bounce (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) [target_tm]⊢^{2} (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 2 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) = some (((0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) := step_headL (raw_F1 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 1 = some (((0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨(((0 : Fin 2) >> L) <{{0}} ((0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_BR0_fall (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((0 : Fin 2) >> R)) [target_tm]⊢^{1} (L <{{2}} ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((0 : Fin 2) >> R)) 1 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((0 : Fin 2) >> R)) = some (L <{{2}} ((1 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((0 : Fin 2) >> R)) 0 = some (L {{1}}> ((0 : Fin 2) >> R)) :=
    (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_0 _), ⟨(L {{1}}> ((0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_BR1_10 (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{1} (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R))) := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  exact mstep_cons h1 (mstep_0 _)

private lemma tm_BR1_10_c (L R : ListBlank (Fin 2)) :
    ((L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{2} (((1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) 2 Dir.left := by
  have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> R)) := step_headR (raw_B0 _ _)
  have hm_pre : multiStep target_tm (L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) 1 = some (((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨(((1 : Fin 2) >> L) {{1}}> ((0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_DR_nil (L : ListBlank (Fin 2)) :
    ((L {{3}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{1} (L <{{4}} ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (L {{3}}> (default : ListBlank (Fin 2))) 1 Dir.left := by
  have h1 : step target_tm (L {{3}}> (default : ListBlank (Fin 2))) = some (L <{{4}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_D0 _ _
  have hm_pre : multiStep target_tm (L {{3}}> (default : ListBlank (Fin 2))) 0 = some (L {{3}}> (default : ListBlank (Fin 2))) :=
    (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_0 _), ⟨(L {{3}}> (default : ListBlank (Fin 2))), hm_pre, ?_⟩⟩
  rfl

private lemma tm_DR_0 (L R : ListBlank (Fin 2)) :
    ((L {{3}}> ((0 : Fin 2) >> R)) [target_tm]⊢^{1} (L <{{4}} ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (L {{3}}> ((0 : Fin 2) >> R)) 1 Dir.left := by
  have h1 : step target_tm (L {{3}}> ((0 : Fin 2) >> R)) = some (L <{{4}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have hm_pre : multiStep target_tm (L {{3}}> ((0 : Fin 2) >> R)) 0 = some (L {{3}}> ((0 : Fin 2) >> R)) :=
    (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_0 _), ⟨(L {{3}}> ((0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_EL_nil (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{4}} R) [target_tm]⊢^{5} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{4}} R) 5 Dir.right := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} R) = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> R)) := raw_E0 _ _
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_B0 _ _
  have h3 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_C0 _ _
  have h4 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_F0 _ _
  have h5 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_A0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) <{{4}} R) 4 = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))), ⟨((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_EL_01 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} R) [target_tm]⊢^{2} (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} R) 2 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} R) = some (((1 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) := step_headL (raw_E0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R)) := step_headL (raw_B1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} R) 1 = some (((1 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨(((1 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_EL_00 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} R) [target_tm]⊢^{2} (L <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} R) = some (((0 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) := step_headL (raw_E0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) = some (L <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_B0 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

private lemma tm_EL_000 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} R) [target_tm]⊢^{3} (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} R) = some (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) := step_headL (raw_E0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_B0 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))

private lemma tm_EL_00001 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} R) [target_tm]⊢^{5} (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{4}} R) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) := step_headL (raw_E0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_B0 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_F0 _ _)
  have h5 : step target_tm (((1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _)))))

private lemma tm_EL_00000 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} R) [target_tm]⊢^{5} (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} R) 5 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} R) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) := step_headL (raw_E0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{1}} ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_B0 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_F0 _ _)
  have h5 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{4}} R) 4 = some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _))))), ⟨(((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_FL_nil (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{5}} R) [target_tm]⊢^{2} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{5}} R) 2 Dir.right := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} R) = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> R)) := raw_F0 _ _
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> R)) := raw_A0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) <{{5}} R) 1 = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_FL_01 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) [target_tm]⊢^{2} (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} R) = some (((1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) = some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

private lemma tm_FL_00 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) [target_tm]⊢^{2} (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 2 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) = some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) := step_headL (raw_F0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> R)) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} R) 1 = some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨(((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_CL_nil (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{2}} R) [target_tm]⊢^{1} ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> R))) := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} R) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> R)) := raw_C0 _ _
  exact mstep_cons h1 (mstep_0 _)

private lemma tm_CL_0 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{1} (L <{{5}} ((1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((0 : Fin 2) >> L) <{{2}} R) = some (L <{{5}} ((1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  exact mstep_cons h1 (mstep_0 _)

private lemma tm_CL_001 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{3} (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) = some (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_F0 _ _)
  have h3 : step target_tm (((1 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some (L <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A1 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))

private lemma tm_CL_000 (L R : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{3} (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 3 Dir.right := by
  have h1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) = some (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> R)) := step_headL (raw_C0 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> L) <{{5}} ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_F0 _ _)
  have h3 : step target_tm (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> L) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_A0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) 2 = some (((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_0 _))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _))), ⟨(((0 : Fin 2) >> L) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_CL_1_nil (R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) [target_tm]⊢^{2} ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) = some ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{3}} ((1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_D0 _ _
  exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

private lemma tm_CL_10 (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{2} (L <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> L) <{{2}} R) = some (((0 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h2 : step target_tm (((0 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> R)) = some (L <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := step_headL (raw_D0 _ _)
  exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

private lemma tm_CL_11 (L R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) [target_tm]⊢^{2} (((0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) 2 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) = some (((1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> L) {{3}}> ((1 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> L) <{{2}} R) 1 = some (((1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_0 _)
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_0 _)), ⟨(((1 : Fin 2) >> L) <{{3}} ((1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_CL_11_nil_pre (R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) [target_tm]⊢^{2} ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> R))) := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} R) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h2_raw : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> R)) := by rw [zero_cons_default] at h2_raw; exact h2_raw
  exact mstep_cons h1 (mstep_cons h2 (mstep_0 _))

private lemma tm_CL_11_nil_10 (R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{10} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) 10 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h2_raw : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by rw [zero_cons_default] at h2_raw; exact h2_raw
  have h3_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by rw [zero_cons_default] at h3_raw; exact h3_raw
  have h4_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h4 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) := by rw [zero_cons_default] at h4_raw; exact h4_raw
  have h5 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h6 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_E0 _ _
  have h7 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_B0 _ _
  have h8 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_C0 _ _
  have h9 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_F0 _ _
  have h10 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_A0 _ _
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) 9 = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_0 _)))))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_0 _)))))))))), ⟨((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_CL_11_nil_rw (R : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{12} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 12 Dir.right := by
  have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_C1 _ _)
  have h2_raw : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headL (raw_D1 _ _)
  have h2 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by rw [zero_cons_default] at h2_raw; exact h2_raw
  have h3_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by rw [zero_cons_default] at h3_raw; exact h3_raw
  have h4_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h4 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by rw [zero_cons_default] at h4_raw; exact h4_raw
  have h5_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h5 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by rw [zero_cons_default] at h5_raw; exact h5_raw
  have h6_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h6 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) := by rw [zero_cons_default] at h6_raw; exact h6_raw
  have h7 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h8 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_E0 _ _
  have h9 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_B0 _ _
  have h10 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_C0 _ _
  have h11 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_F0 _ _
  have h12 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_A0 _ _
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 11 = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_0 _)))))))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_0 _)))))))))))), ⟨((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_DR0_to_BR1_5 (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) [target_tm]⊢^{6} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) 6 Dir.right := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_E0 _ _
  have h3 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_B0 _ _
  have h4 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_C0 _ _
  have h5 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_F0 _ _
  have h6 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_A0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) 5 = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_0 _)))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _)))))), ⟨((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_DR_010_to_BR0 (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{12} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((0 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 12 Dir.right := by
  have h1 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h2 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := raw_E0 _ _
  have h3 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := raw_B0 _ _
  have h4 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := raw_C0 _ _
  have h5 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := raw_F0 _ _
  have h6 : step target_tm ((default : ListBlank (Fin 2)) <{{0}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := raw_A0 _ _
  have h7 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h9 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h10 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h11 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have h12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((0 : Fin 2) >> R)) := step_headR (raw_B1 _ _)
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 11 = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_0 _)))))))))))
  refine ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_cons h8 (mstep_cons h9 (mstep_cons h10 (mstep_cons h11 (mstep_cons h12 (mstep_0 _)))))))))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

-- Live inductive sweep 1: `mBR1` across `[1]^k` (`k` raw steps)
theorem sweep_B1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{1}}> ((([1] : List (Fin 2)) ^ k) +> R)) [target_tm]⊢^{k}
      ((((([1] : List (Fin 2)) ^ k) +> L) {{1}}> R)) := by
  induction k generalizing L with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [lb_pow_1_succ]
      have h1 : step target_tm (L {{1}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> R))) =
          some (((1 : Fin 2) >> L) {{1}}> ((([1] : List (Fin 2)) ^ k) +> R)) :=
        step_headR (raw_B1 L _)
      have hcomp := mstep_cons h1 (ih ((1 : Fin 2) >> L))
      have hpow : ((([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> L)) =
          ((([1] : List (Fin 2)) ^ (k + 1)) +> L) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 2: `mDR` across `[1]^k` (`k` raw steps)
theorem sweep_D1 (k : ℕ) (L R : ListBlank (Fin 2)) :
    (L {{3}}> ((([1] : List (Fin 2)) ^ k) +> R)) [target_tm]⊢^{k}
      ((((([0] : List (Fin 2)) ^ k) +> L) {{3}}> R)) := by
  induction k generalizing L with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [lb_pow_1_succ]
      have h1 : step target_tm (L {{3}}> ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> R))) =
          some (((0 : Fin 2) >> L) {{3}}> ((([1] : List (Fin 2)) ^ k) +> R)) :=
        step_headR (raw_D1 L _)
      have hcomp := mstep_cons h1 (ih ((0 : Fin 2) >> L))
      have hpow : ((([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> L)) =
          ((([0] : List (Fin 2)) ^ (k + 1)) +> L) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

private lemma sweep_D1_dir (k : ℕ) (L R : ListBlank (Fin 2)) :
    GSFinalStepDir target_tm
      (L {{3}}> ((([1] : List (Fin 2)) ^ (k + 1)) +> R))
      (k + 1) Dir.right := by
  have hsplit : ((([1] : List (Fin 2)) ^ (k + 1)) +> R) =
      ((([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> R)) := by
    rw [list_pow_add [1] k 1, append_assoc_lb]; rfl
  rw [hsplit]
  refine ⟨((([0] : List (Fin 2)) ^ k) +> L) {{3}}> ((1 : Fin 2) >> R), ?_, ?_⟩
  · rw [show k + 1 - 1 = k by omega]; exact sweep_D1 k L ((1 : Fin 2) >> R)
  · rw [headRight_cons]; rfl

private lemma tm_DR_10_nil (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{4}
      ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) 4 Dir.left := by
  have h1_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h1 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) := by rw [zero_cons_default] at h1_raw; exact h1_raw
  have h2 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h3 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_E0 _ _
  have h4 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_B0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) 3 =
      some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_0 _)))
  exact ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_0 _)))),
    ⟨(default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R), hm_pre, rfl⟩⟩

private lemma tm_DR_rw_nil (R : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) [target_tm]⊢^{7}
      ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 7 Dir.left := by
  have h1_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h1 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by rw [zero_cons_default] at h1_raw; exact h1_raw
  have h2_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h2 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) := by rw [zero_cons_default] at h2_raw; exact h2_raw
  have h3_raw : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) {{3}}> ((0 : Fin 2) >> R)) := step_headR (raw_D1 _ _)
  have h3 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) := by rw [zero_cons_default] at h3_raw; exact h3_raw
  have h4 : step target_tm ((default : ListBlank (Fin 2)) {{3}}> ((0 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) := step_headR (raw_D0 _ _)
  have h5 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_E0 _ _
  have h6 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_B0 _ _
  have h7 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
      some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) := raw_C0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) 6 =
      some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) :=
    mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_0 _))))))
  exact ⟨mstep_cons h1 (mstep_cons h2 (mstep_cons h3 (mstep_cons h4 (mstep_cons h5 (mstep_cons h6 (mstep_cons h7 (mstep_0 _))))))),
    ⟨(default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R), hm_pre, rfl⟩⟩

-- Live inductive sweep 3: `mFL` across `[1, 1]^q` (`2 * q` raw steps)
theorem sweep_F11 (q : ℕ) (L R : ListBlank (Fin 2)) :
    ((((([1, 1] : List (Fin 2)) ^ q) +> L) <{{5}} R)) [target_tm]⊢^{2 * q}
      (L <{{5}} ((([1, 0] : List (Fin 2)) ^ q) +> R)) := by
  induction q generalizing R with
  | zero => exact mstep_0 _
  | succ q ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> L)) <{{5}} R) =
          some (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> L)) <{{0}} ((0 : Fin 2) >> R)) :=
        step_headL (raw_F1 _ R)
      have h2 : step target_tm (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> L)) <{{0}} ((0 : Fin 2) >> R)) =
          some (((([1, 1] : List (Fin 2)) ^ q) +> L) <{{5}} ((1 : Fin 2) >> (0 : Fin 2) >> R)) :=
        step_headL (raw_A1 _ _)
      have hcomp := mstep_cons h1 (mstep_cons h2 (ih ((1 : Fin 2) >> (0 : Fin 2) >> R)))
      rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega] at hcomp
      have hpow : ((([1, 0] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> (0 : Fin 2) >> R)) =
          ((([1, 0] : List (Fin 2)) ^ (q + 1)) +> R) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Live inductive sweep 4: `mFL` across `[0, 1, 1, 1, 1, 1]^k` (`6 * k` raw steps)
theorem sweep_FL_w_raw (k : ℕ) (L R : ListBlank (Fin 2)) :
    ((((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> L) <{{5}} R)) [target_tm]⊢^{6 * k}
      (L <{{5}} ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +> R)) := by
  induction k generalizing R with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [lb_pow_w_succ]
      have h1 := tm_FL_w_one ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> L) R
      have h2 := ih ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)
      have hcomp := mstep_add h1 h2
      rw [show 6 + 6 * k = 6 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ k) +>
          ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> R)) =
          ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ (k + 1)) +> R) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

private lemma pow_101011_split (k : ℕ) (R : ListBlank (Fin 2)) :
    ((([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ (k + 1)) +> R) =
      ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (1 : Fin 2) >> R))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb, ih]
      change (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
          ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (1 : Fin 2) >> R))) = _
      rw [← lb_pow_rw_succ]

-- Live inductive sweep 5: `mBR0` across `[1, 1, 1, 0, 1, 0]^k` (`20 * k` raw steps)
theorem sweep_BR0_rw_tail (k : ℕ) (L R : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ 7) +> L) {{1}}>
      ((0 : Fin 2) >> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> R))) [target_tm]⊢^{20 * k}
      (((([1] : List (Fin 2)) ^ 7) +> ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> L)) {{1}}>
        ((0 : Fin 2) >> R)) := by
  induction k generalizing L with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [lb_pow_rw_succ]
      have h1 := (tm_BR0_rw_one ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> L)
        ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +> R)).1
      have h2 := ih ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 1) +> L)
      have hcomp := mstep_add h1 h2
      rw [show 20 + 20 * k = 20 * (k + 1) by omega] at hcomp
      have hpow : ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 1) +> L)) =
          ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ (k + 1)) +> L) := by
        rw [← append_assoc_lb, ← list_pow_add]
      rw [hpow] at hcomp
      exact hcomp

private lemma sweep_BR0_rw_tail_dir (k : ℕ) (L R : ListBlank (Fin 2)) :
    GSFinalStepDir target_tm
      (((([1] : List (Fin 2)) ^ 7) +> L) {{1}}>
        ((0 : Fin 2) >> ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (k + 1)) +> R)))
      (20 * (k + 1)) Dir.right := by
  have hsplit : ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (k + 1)) +> R) =
      ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ k) +>
        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R)) := by
    rw [list_pow_add, append_assoc_lb]; rfl
  rw [hsplit, show 20 * (k + 1) = 20 * k + 20 by omega]
  exact gsDir_add (by omega)
    (sweep_BR0_rw_tail k L _)
    (tm_BR0_rw_one ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ k) +> L)) R).2

-- ============================================================================
-- Section 5c: Composite `HalfUpdate` Helpers, `sweepOnesFL`, & Modes BR0..EL
-- ============================================================================

private lemma mkStepSound {s s' : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec s' = true) (n : ℕ)
    (hj : UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode)
      (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R)
      (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
      s.L s'.L s.R s'.R n)
    (hdL : modeIsRight s.mode = true → modeIsRight s'.mode = false →
      GSFinalStepDir target_tm (evalStackCfg s) n Dir.left)
    (hdR : modeIsRight s.mode = false → modeIsRight s'.mode = true →
      GSFinalStepDir target_tm (evalStackCfg s) n Dir.right)
    (htm : (evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s') :
    StepSoundProp s s' :=
  ⟨hv, ⟨n, hj, hdL, hdR, htm⟩⟩

private lemma mkValid {m : StackMode} {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    (hhdL : headL m L = true) (hhdR : headR m R = true)
    (hvL : validL L = true) (hvR : validR R = true) :
    evalOneSidedValid guardSpec ⟨m, L, R⟩ = true :=
  (evalValid_iff ⟨m, L, R⟩).mpr ⟨hhdL, hhdR, hvL, hvR⟩

private lemma pushW_pushW (d1 d2 : ℕ) (L : List (TokL × ℕ)) :
    pushW d2 (pushW d1 L) = pushW (d1 + d2 + 1) L := by
  cases L with
  | nil => rfl
  | cons fr rr =>
      rcases fr with ⟨tr, dr⟩
      cases tr with
      | w =>
          change (.w, (dr + d1 + 1) + d2 + 1) :: rr = (.w, dr + (d1 + d2 + 1) + 1) :: rr
          congr 1; congr 1; omega
      | z => rfl
      | o => rfl

private def mBR0PfxZ (d : ℕ) : List (TokL × ℕ) :=
  match d with
  | 0 => [(.o, 6), (.z, 0)]
  | d' + 1 => [(.o, 6), (.w, d'), (.z, 0)]

private lemma hu_peel_r10_bumpR (k d0 : ℕ) {rest : List (TokR × ℕ)} :
    ∃ rd wr p, HalfUpdate specR ((.r10, d0 + 1) :: rest) (bumpR k ((.r10, d0) :: rest)) rd wr p ∧
      rd ≤ 8 ∧ wr ≤ k + 7 := by
  cases k with
  | zero =>
      refine ⟨2, 1, decide (2 ≤ d0 + 1),
        Or.inr ⟨[], [(.o, 0)], .r10, d0 + 1, d0, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega⟩
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  | succ k' =>
      cases d0 with
      | zero =>
          refine ⟨2, k' + 2, false,
            Or.inr ⟨[], [(.o, k' + 1)], .r10, 1, 0, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
          · exact (decide_eq_false (by omega)).symm
      | succ e =>
          have heq : bumpR (k' + 1) ((.r10, e + 1) :: rest) = optOHead k' ++ tailRW e rest := by
            rw [bumpR_r10_succ_succ]; cases k' <;> rfl
          rw [heq]
          cases e with
          | zero =>
              dsimp only [tailRW]
              have h1 := hu_prepend_out specR (optOHead k')
                (hu_prepend specR [(.r10, 2)] (hu_pushRW 0 rest))
              rw [blR_optOHead] at h1
              have hb : guardedStackBitLen specR [(.r10, 2)] + 0 = 6 := rfl
              rw [hb] at h1
              exact ⟨6, k' + 6, false, h1, by omega, by omega⟩
          | succ e' =>
              dsimp only [tailRW]
              refine ⟨6, k' + 6, true,
                Or.inr ⟨[], optOHead k' ++ [(.rw, 0)], .r10, e' + 3, e', rest,
                  rfl, by cases k' <;> rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega⟩
              · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
              · rw [bl_append, blR_optOHead]
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
              · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma hu_rw0_bumpR (k : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR ((.rw, 0) :: rest) (bumpR k (pushR10 0 rest)) rd wr p ∧
      rd ≤ 8 ∧ wr ≤ k + 8 := by
  cases k with
  | zero =>
      have hheq : bumpR 0 (pushR10 0 rest) = [(.o, 0)] ++ pushR10 0 rest := by
        cases rest with
        | nil => rfl
        | cons f _ => rcases f with ⟨t, _⟩; cases t <;> rfl
      rw [hheq]
      have h1 := hu_prepend_out specR [(.o, 0)] (hu_prepend specR [(.rw, 0)] (hu_pushR10 0 rest))
      have hb1 : guardedStackBitLen specR [(.rw, 0)] + 0 = 6 := rfl
      have hb2 : guardedStackBitLen specR [(.o, 0)] + 2 * (0 + 1) = 3 := rfl
      rw [hb1, hb2] at h1
      exact ⟨6, 3, false, h1, by omega, by omega⟩
  | succ k' =>
      cases rest with
      | nil =>
          exact ⟨6, k' + 4, false,
            Or.inl ⟨[(.rw, 0)], [(.o, k' + 1), (.r10, 0)], [], rfl, rfl, rfl,
              by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, blR_r10], rfl⟩,
            by omega, by omega⟩
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | o =>
              exact ⟨6, k' + 4, false,
                Or.inl ⟨[(.rw, 0)], [(.o, k' + 1), (.r10, 0)], (.o, dg) :: r2, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, blR_r10], rfl⟩,
                by omega, by omega⟩
          | rw =>
              exact ⟨6, k' + 4, false,
                Or.inl ⟨[(.rw, 0)], [(.o, k' + 1), (.r10, 0)], (.rw, dg) :: r2, rfl, rfl, rfl,
                  by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, blR_r10], rfl⟩,
                by omega, by omega⟩
          | r10 =>
              have hpush : pushR10 0 ((.r10, dg) :: r2) = (.r10, dg + 1) :: r2 := rfl
              rw [hpush]
              have heq : bumpR (k' + 1) ((.r10, dg + 1) :: r2) = optOHead k' ++ tailRW dg r2 := by
                rw [bumpR_r10_succ_succ]; cases k' <;> rfl
              rw [heq]
              cases dg with
              | zero =>
                  dsimp only [tailRW]
                  have h1 := hu_prepend_out specR (optOHead k')
                    (hu_prepend specR [(.rw, 0), (.r10, 0)] (hu_pushRW 0 r2))
                  rw [blR_optOHead] at h1
                  have hb : guardedStackBitLen specR [(.rw, 0), (.r10, 0)] + 0 = 8 := rfl
                  rw [hb] at h1
                  exact ⟨8, k' + 6, false, h1, by omega, by omega⟩
              | succ e' =>
                  dsimp only [tailRW]
                  refine ⟨8, k' + 6, decide (2 ≤ e' + 1),
                    Or.inr ⟨[(.rw, 0)], optOHead k' ++ [(.rw, 0)], .r10, e' + 1, e', r2,
                      rfl, by cases k' <;> rfl, by decide, ?_, ?_, ?_⟩,
                    by omega, by omega⟩
                  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
                  · rw [bl_append, blR_optOHead]
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
                  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma bumpR_r10_0_cons (k : ℕ) (xs : List (TokR × ℕ)) :
    bumpR k ((.r10, 0) :: xs) = (.o, k) :: (.r10, 0) :: xs := by
  cases k <;> rfl

private lemma hu_rw_succ_bumpR (k d0 : ℕ) (rest : List (TokR × ℕ)) :
    HalfUpdate specR ((.rw, d0 + 1) :: rest) (bumpR k ((.r10, 0) :: (.rw, d0) :: rest))
      6 (k + 3) (decide (2 ≤ d0 + 1)) := by
  rw [bumpR_r10_0_cons]
  refine Or.inr ⟨[], [(.o, k), (.r10, 0)], .rw, d0 + 1, d0, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
  · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma hu_z_to_o (k : ℕ) {rest2 : List (TokL × ℕ)}
    (hv : validL ((.z, k) :: rest2) = true) :
    HalfUpdate specL ((.z, k) :: rest2) (pushO 0 rest2) (k + 1) 1 false := by
  obtain ⟨a, r3, rfl, _⟩ := validL_cons_z_inv hv
  have ho : pushO 0 ((.o, a) :: r3) = (.o, a + 1) :: r3 := rfl
  rw [ho]
  refine Or.inr ⟨[(.z, k)], [], .o, a, a + 1, r3, rfl, rfl, by decide, ?_, ?_, ?_⟩
  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
  · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
  · exact (decide_eq_false (by omega)).symm

private lemma hu_z_to_o_pushZ (k d0 : ℕ) {rest2 : List (TokL × ℕ)}
    (hv : validL ((.z, k + d0 + 1) :: rest2) = true) :
    ∃ rd wr p, HalfUpdate specL ((.z, k + d0 + 1) :: rest2) (pushO 0 (pushZ d0 rest2)) rd wr p ∧
      rd ≤ k + 7 ∧ wr ≤ 7 := by
  obtain ⟨a, r3, rfl, _⟩ := validL_cons_z_inv hv
  have hno_z : notHeadO (pushZ d0 ((.o, a) :: r3)) := notHeadO_pushZ d0 _
  rw [pushO_of_notHeadO 0 hno_z]
  cases d0 with
  | succ d0' =>
      have hz : pushZ (d0' + 1) ((.o, a) :: r3) = (.z, d0' + 1) :: (.o, a) :: r3 := rfl
      rw [hz]
      refine ⟨k + 1, 1, decide (2 ≤ k + (d0' + 1) + 1),
        Or.inr ⟨[], [(.o, 0)], .z, k + (d0' + 1) + 1, d0' + 1, (.o, a) :: r3,
          rfl, rfl, by decide, ?_, ?_, ?_⟩,
        by omega, by omega⟩
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
      · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
      · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  | zero =>
      rw [Nat.add_zero]
      match a with
      | 0 | 1 | 2 | 3 =>
          refine ⟨k + 1, 1, decide (2 ≤ k + 1),
            Or.inr ⟨[], [(.o, 0)], .z, k + 1, 0, (.o, _) :: r3,
              rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
          · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      | 4 =>
          have hz : pushZ 0 ((.o, 4) :: r3) = pushW 0 r3 := rfl
          rw [hz]
          have h1 := hu_prepend_out specL [(.o, 0)]
            (hu_prepend specL [(.z, k + 1), (.o, 4)] (hu_pushW 0 r3))
          have hb1 : guardedStackBitLen specL [(.z, k + 1), (.o, 4)] + 0 = k + 7 := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, blL_o]
          have hb2 : guardedStackBitLen specL [(.o, 0)] + 6 * (0 + 1) = 7 := rfl
          rw [hb1, hb2] at h1
          exact ⟨k + 7, 7, false, h1, by omega, by omega⟩
      | a' + 5 =>
          have hz : pushZ 0 ((.o, a' + 5) :: r3) = (.w, 0) :: (.o, a') :: r3 := rfl
          rw [hz]
          refine ⟨k + 7, 7, true,
            Or.inr ⟨[(.z, k + 1)], [(.o, 0), (.w, 0)], .o, a' + 5, a', r3,
              rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
          · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma pow_1_even (q : ℕ) (t : ListBlank (Fin 2)) :
    ((([1] : List (Fin 2)) ^ (2 * q)) +> t) = ((([1, 1] : List (Fin 2)) ^ q) +> t) := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 2 * (q + 1) = 2 + 2 * q by omega, list_pow_add [1] 2 (2 * q), append_assoc_lb, ih,
        list_pow_succ_left [1, 1], append_assoc_lb]
      rfl

private lemma pow_1_odd (q : ℕ) (t : ListBlank (Fin 2)) :
    ((([1] : List (Fin 2)) ^ (2 * q + 1)) +> t) =
      ((([1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> t)) := by
  rw [list_pow_add [1] (2 * q) 1, append_assoc_lb, pow_1_even]
  rfl

-- `sweepOnesFL` raw-TM + validity + `HalfUpdate` lemmas
private def sweepRMid (q : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match q with
  | 0 => R
  | q' + 1 => pushR10 q' R

private lemma sweepRMid_props (q : ℕ) {R : List (TokR × ℕ)}
    (hvR : validR R = true) (hhd : q = 0 → R ≠ []) :
    validR (sweepRMid q R) = true ∧
    sweepRMid q R ≠ [] ∧
    encGuardedHalf specR (sweepRMid q R) = (([1, 0] : List (Fin 2)) ^ q) +> encGuardedHalf specR R ∧
    guardedStackBitLen specR (sweepRMid q R) = 2 * q + guardedStackBitLen specR R ∧
    HalfUpdate specR R (sweepRMid q R) 0 (2 * q) false := by
  cases q with
  | zero =>
      exact ⟨hvR, hhd rfl, rfl, (Nat.zero_add _).symm, hu_id specR R⟩
  | succ q' =>
      dsimp only [sweepRMid]
      have hne : pushR10 q' R ≠ [] := by
        cases R with
        | nil => intro h; nomatch h
        | cons f _ => rcases f with ⟨t, _⟩; cases t <;> intro h <;> nomatch h
      exact ⟨validR_pushR10 q' hvR, hne, encR_pushR10 q' R, blR_pushR10 q' R, hu_pushR10 q' R⟩

private lemma hu_bumpR_sweepRMid (q k : ℕ) {R : List (TokR × ℕ)}
    (hne : R ≠ []) (hvR : validR R = true) :
    ∃ rd wr p, HalfUpdate specR R (sweepRMid q (bumpR k R)) rd wr p ∧
      rd ≤ 5 ∧ wr ≤ 2 * q + k + 6 := by
  obtain ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := hu_bumpR k hvR
  cases q with
  | zero => exact ⟨rd, wr, p, hhu, hrd, by omega⟩
  | succ q' =>
      cases R with
      | nil => exact False.elim (hne rfl)
      | cons f rest =>
          dsimp only [sweepRMid]
          rw [pushR10_of_notHeadR10 q' (notHeadR10_bumpR_cons k f rest)]
          have h1 := hu_prepend_out specR [(.r10, q')] hhu
          have hb : guardedStackBitLen specR [(.r10, q')] + wr = 2 * (q' + 1) + wr := by
            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_r10]; omega
          rw [hb] at h1
          exact ⟨rd, 2 * (q' + 1) + wr, p, h1, hrd, by omega⟩

private lemma ne_nil_of_headR {m : StackMode} {R : List (TokR × ℕ)}
    (hm : m = .mBR1 ∨ m = .mFL ∨ m = .mCL ∨ m = .mEL) (hhd : headR m R = true) : R ≠ [] := by
  cases R with
  | nil => rcases hm with rfl | rfl | rfl | rfl <;> nomatch hhd
  | cons _ _ => intro h; nomatch h

private lemma headR_of_ne_nil (m : StackMode) {R : List (TokR × ℕ)} (hne : R ≠ []) :
    headR m R = true := by
  cases R with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => cases m <;> rfl

private def sweepOddL : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.o, 0)]
  | (.z, 0) :: rest2 => pushO 0 rest2
  | (.z, d1 + 1) :: rest2 => pushO 0 (pushZ d1 rest2)
  | (.w, 0) :: rest2 => pushO 5 rest2
  | (.w, d1 + 1) :: rest2 => (.o, 5) :: (.w, d1) :: rest2
  | (.o, d1) :: rest2 => pushO 0 ((.o, d1) :: rest2)

private lemma sweepOddL_props {restL : List (TokL × ℕ)}
    (hv : validL restL = true) (hno : notHeadO restL) :
    headL .mBR0 (sweepOddL restL) = true ∧
    validL (sweepOddL restL) = true ∧
    guardedStackBitLen specL restL ≤ guardedStackBitLen specL (sweepOddL restL) ∧
    (∀ R_lb : ListBlank (Fin 2),
      ((((1 : Fin 2) >> encGuardedHalf specL restL) <{{5}} R_lb) [target_tm]⊢^{2}
        (encGuardedHalf specL (sweepOddL restL) {{1}}> ((0 : Fin 2) >> R_lb))) ∧
      GSFinalStepDir target_tm (((1 : Fin 2) >> encGuardedHalf specL restL) <{{5}} R_lb) 2 Dir.right) ∧
    (∃ rd wr p, HalfUpdate specL restL (sweepOddL restL) rd wr p ∧ rd ≤ 7 ∧ wr ≤ 7) := by
  cases restL with
  | nil =>
      dsimp only [sweepOddL]
      refine ⟨rfl, rfl, by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons]; omega, fun R_lb => ?_,
        0, 1, false, Or.inl ⟨[], [(.o, 0)], [], rfl, rfl, rfl, rfl, rfl⟩,
        by omega, by omega⟩
      have h0 : ((1 : Fin 2) >> encGuardedHalf specL []) = (1 : Fin 2) >> (0 : Fin 2) >> default := by
        rw [encL_nil, zero_cons_default]
      rw [h0]
      exact tm_F10_bounce default R_lb
  | cons f rest2 =>
      rcases f with ⟨t1, d1⟩
      cases t1 with
      | o => exact False.elim hno
      | z =>
          cases d1 with
          | zero =>
              dsimp only [sweepOddL]
              refine ⟨headL_pushO .mBR0 0 rest2, validL_pushO 0 (validL_tail hv), ?_, fun R_lb => ?_, ?_⟩
              · rw [blL_pushO, bl_cons, blL_z]
              · rw [encL_cons_z, lb_pow_0_succ,
                  show (([0] : List (Fin 2)) ^ 0) +> encGuardedHalf specL rest2 = encGuardedHalf specL rest2 from rfl,
                  encL_pushO]
                exact tm_F10_bounce (encGuardedHalf specL rest2) R_lb
              · have h1 := hu_prepend specL [(.z, 0)] (hu_pushO 0 rest2)
                exact ⟨1, 1, false, h1, by omega, by omega⟩
          | succ d1' =>
              dsimp only [sweepOddL]
              refine ⟨headL_pushO .mBR0 0 _, validL_pushO 0 (validL_pushZ d1' (validL_tail hv)), ?_, fun R_lb => ?_, ?_⟩
              · obtain ⟨a, r3, rfl, _⟩ := validL_cons_z_inv hv
                rw [blL_pushO, blL_pushZ_cons, bl_cons, blL_z]; omega
              · rw [encL_cons_z, lb_pow_0_succ, ← encL_pushZ d1' rest2, encL_pushO]
                exact tm_F10_bounce (encGuardedHalf specL (pushZ d1' rest2)) R_lb
              · have hhv0 : validL ((.z, 0 + d1' + 1) :: rest2) = true := by
                  rw [Nat.zero_add]; exact hv
                obtain ⟨rd, wr, p, hhu, hrd, hwr⟩ := hu_z_to_o_pushZ 0 d1' hhv0
                rw [Nat.zero_add] at hhu
                exact ⟨rd, wr, p, hhu, by omega, by omega⟩
      | w =>
          cases d1 with
          | zero =>
              dsimp only [sweepOddL]
              refine ⟨headL_pushO .mBR0 5 rest2, validL_pushO 5 (validL_tail hv), ?_, fun R_lb => ?_, ?_⟩
              · rw [blL_pushO, bl_cons, blL_w]
              · rw [encL_cons_w, lb_pow_w_succ,
                  show (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 0) +> encGuardedHalf specL rest2 = encGuardedHalf specL rest2 from rfl,
                  encL_pushO]
                exact tm_F10_bounce ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest2) R_lb
              · have h1 := hu_prepend specL [(.w, 0)] (hu_pushO 5 rest2)
                exact ⟨6, 6, false, h1, by omega, by omega⟩
          | succ d1' =>
              dsimp only [sweepOddL]
              have hvw : validL ((.w, d1') :: rest2) = true := validL_w_any d1' (d1' + 1) hv
              refine ⟨rfl, hvw, ?_, fun R_lb => ?_, ?_⟩
              · rw [bl_cons, bl_cons, bl_cons, blL_o, blL_w, blL_w]; omega
              · rw [encL_cons_w (d1' + 1), lb_pow_w_succ, ← encL_cons_w d1', encL_cons_o]
                exact tm_F10_bounce ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.w, d1') :: rest2)) R_lb
              · refine ⟨6, 6, decide (2 ≤ d1' + 1),
                  Or.inr ⟨[], [(.o, 5)], .w, d1' + 1, d1', rest2, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                  by omega, by omega⟩
                · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
                · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
                · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

private lemma sweepOnesFL_eq (ones : ℕ) (restL : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    sweepOnesFL ones restL R =
      if ones % 2 == 0 then
        ⟨.mFL, restL, sweepRMid (ones / 2) R⟩
      else
        ⟨.mBR0, sweepOddL restL, sweepRMid (ones / 2) R⟩ := by
  unfold sweepOnesFL sweepRMid sweepOddL
  split
  · rfl
  · cases restL with
    | nil => rfl
    | cons f rest2 =>
        rcases f with ⟨t, d⟩
        cases t <;> cases d <;> rfl

-- Unified soundness for 7 of 8 `sweepOnesFL` callers (`s.L = u ++ restL`)
private lemma sweepOnesFL_u_sound
    {m : StackMode} {u restL : List (TokL × ℕ)} {R R_in : List (TokR × ℕ)}
    {ones n_pre rdR wrR : ℕ} {pR : Bool}
    (hm : modeIsRight m = false)
    (hpre_ge : ones = 0 → 1 ≤ n_pre)
    (hv_restL : validL restL = true)
    (hno_restL : notHeadO restL)
    (hvR_in : validR R_in = true)
    (hneR_in : ones / 2 = 0 → R_in ≠ [])
    (hhuR : HalfUpdate specR R (sweepRMid (ones / 2) R_in) rdR wrR pR)
    (hgtR : pR = true → guardedStackBitLen specR R < guardedStackBitLen specR (sweepRMid (ones / 2) R_in))
    (hleR : guardedStackBitLen specR R ≤ guardedStackBitLen specR (sweepRMid (ones / 2) R_in))
    (hbl_tot : guardedStackBitLen specL u + guardedStackBitLen specR R ≤
      1 + 2 * (ones / 2) + guardedStackBitLen specR R_in)
    (hrd_bound : guardedStackBitLen specL u + rdR ≤ n_pre + 2 * (ones / 2) + 9)
    (hwr_bound : wrR ≤ n_pre + 2 * (ones / 2) + 9)
    (htm_pre : (evalStackCfg ⟨m, u ++ restL, R⟩) [target_tm]⊢^{n_pre}
      ((((([1] : List (Fin 2)) ^ ones) +> encGuardedHalf specL restL) <{{5}} encGuardedHalf specR R_in))) :
    StepSoundProp ⟨m, u ++ restL, R⟩ (sweepOnesFL ones restL R_in) := by
  rw [sweepOnesFL_eq]
  have ⟨hvRm, hneRm, hencRm, hblRm, _⟩ := sweepRMid_props (ones / 2) hvR_in hneR_in
  by_cases hev : ones % 2 == 0
  · rw [if_pos hev]
    have hmod : ones % 2 = 0 := of_decide_eq_true hev
    have hones : ones = 2 * (ones / 2) := by omega
    have hn_pos : 1 ≤ n_pre + 2 * (ones / 2) := by
      rcases Nat.eq_zero_or_pos (ones / 2) with hq0 | hqpos
      · have := hpre_ge (by omega); omega
      · omega
    have hvalid_out : evalOneSidedValid guardSpec ⟨.mFL, restL, sweepRMid (ones / 2) R_in⟩ = true :=
      mkValid (rfl) (headR_of_ne_nil .mFL hneRm) (hv_restL) (hvRm)
    have hhuL : HalfUpdate specL (u ++ restL) restL (guardedStackBitLen specL u) 0 false :=
      Or.inl ⟨u, [], restL, rfl, rfl, (Nat.add_zero _).symm, rfl, rfl⟩
    have hsw : (((([1] : List (Fin 2)) ^ ones) +> encGuardedHalf specL restL) <{{5}} encGuardedHalf specR R_in)
        [target_tm]⊢^{2 * (ones / 2)}
        evalStackCfg ⟨.mFL, restL, sweepRMid (ones / 2) R_in⟩ := by
      have hpow1 : (([1] : List (Fin 2)) ^ ones) = (([1] : List (Fin 2)) ^ (2 * (ones / 2))) :=
        congrArg _ hones
      rw [hpow1, pow_1_even]
      change _ [target_tm]⊢^{2 * (ones / 2)} (encGuardedHalf specL restL <{{5}} encGuardedHalf specR (sweepRMid (ones / 2) R_in))
      rw [hencRm]
      exact sweep_F11 (ones / 2) (encGuardedHalf specL restL) (encGuardedHalf specR R_in)
    refine mkStepSound hvalid_out (n_pre + 2 * (ones / 2)) ?_ (fun h => by dsimp only at h; rw [hm] at h; nomatch h) (fun _ h => by nomatch h) (mstep_add htm_pre hsw)
    exact jblu_same_L hm rfl hn_pos hhuL hhuR (by omega) (by omega) hleR hgtR
  · rw [if_neg hev]
    have hmod : ones % 2 = 1 := by
      have : ¬(ones % 2 = 0) := fun h => hev (decide_eq_true h)
      omega
    have hones : ones = 2 * (ones / 2) + 1 := by omega
    have ⟨hhdL', hvL', hblL', htm_odd, ⟨rdL1, wrL1, pL1, hhuL1, hrdL1, hwrL1⟩⟩ :=
      sweepOddL_props hv_restL hno_restL
    have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR0, sweepOddL restL, sweepRMid (ones / 2) R_in⟩ = true :=
      mkValid (hhdL') (rfl) (hvL') (hvRm)
    have hhuL := hu_prepend specL u hhuL1
    have hsw1 : (((([1] : List (Fin 2)) ^ ones) +> encGuardedHalf specL restL) <{{5}} encGuardedHalf specR R_in)
        [target_tm]⊢^{2 * (ones / 2)}
        ((((1 : Fin 2) >> encGuardedHalf specL restL) <{{5}} encGuardedHalf specR (sweepRMid (ones / 2) R_in))) := by
      have hpow1 : (([1] : List (Fin 2)) ^ ones) = (([1] : List (Fin 2)) ^ (2 * (ones / 2) + 1)) :=
        congrArg _ hones
      rw [hpow1, pow_1_odd, hencRm]
      exact sweep_F11 (ones / 2) ((1 : Fin 2) >> encGuardedHalf specL restL) (encGuardedHalf specR R_in)
    have ⟨htm_b, hdir_b⟩ := htm_odd (encGuardedHalf specR (sweepRMid (ones / 2) R_in))
    have htm_tot : ((evalStackCfg ⟨m, u ++ restL, R⟩) [target_tm]⊢^{(n_pre + 2 * (ones / 2)) + 2}
        evalStackCfg ⟨.mBR0, sweepOddL restL, sweepRMid (ones / 2) R_in⟩) :=
      mstep_add (mstep_add htm_pre hsw1) htm_b
    have hdir_tot : GSFinalStepDir target_tm (evalStackCfg ⟨m, u ++ restL, R⟩)
        ((n_pre + 2 * (ones / 2)) + 2) Dir.right :=
      gsDir_add (by omega) (mstep_add htm_pre hsw1) hdir_b
    have hcush : cushR .mBR0 (sweepRMid (ones / 2) R_in) = 1 := by
      cases h : sweepRMid (ones / 2) R_in with
      | nil => exact False.elim (hneRm h)
      | cons _ _ => rfl
    refine mkStepSound hvalid_out ((n_pre + 2 * (ones / 2)) + 2) ?_ (fun h => by dsimp only at h; rw [hm] at h; nomatch h) (fun _ _ => hdir_tot) (htm_tot)
    refine jblu_flip_LR hm rfl (by omega) hhuL hhuR (by omega) (by omega)
      (fun _ => Or.inr ?_) (fun hpR => ?_)
    · dsimp only; rw [bl_append, hcush, hblRm]; omega
    · dsimp only; rw [hcush]; have := hgtR hpR; omega

-- ============================================================================
-- Per-mode soundness 1: `mBR0`
-- ============================================================================

private def mBR0BaseL (a : ℕ) (restL : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match a with
  | 0 => restL
  | a' + 1 => (.o, a') :: restL

private def mBR0MidL (a d : ℕ) (restL : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => pushZ 0 (mBR0BaseL a restL)
  | d' + 1 => pushW d' (pushZ 0 (mBR0BaseL a restL))

private def mBR0OutL (a d : ℕ) (restL : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushO 6 (mBR0MidL a d restL)

private lemma mBR0_rw_L_props (a d : ℕ) {restL : List (TokL × ℕ)}
    (hvL : validL ((.o, a + 1) :: restL) = true) :
    headL .mBR0 (mBR0OutL a d restL) = true ∧
    validL (mBR0OutL a d restL) = true ∧
    encGuardedHalf specL (mBR0OutL a d restL) =
      (([1] : List (Fin 2)) ^ 7) +>
        ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encGuardedHalf specL (mBR0BaseL a restL))) ∧
    guardedStackBitLen specL ((.o, a + 1) :: restL) < guardedStackBitLen specL (mBR0OutL a d restL) ∧
    ∃ rdL wrL pL, HalfUpdate specL ((.o, a + 1) :: restL) (mBR0OutL a d restL) rdL wrL pL ∧
      rdL ≤ 8 ∧ wrL ≤ 6 * d + 14 := by
  have hno_rest : notHeadO restL := validL_cons_o_notHeadO hvL
  have hv_base : validL (mBR0BaseL a restL) = true := by
    cases a with
    | zero => exact validL_tail hvL
    | succ a' => exact validL_o_any a' (a' + 2) hvL
  have hv_l1 : validL (pushZ 0 (mBR0BaseL a restL)) = true := validL_pushZ 0 hv_base
  have hv_l2 : validL (mBR0MidL a d restL) = true := by
    cases d with
    | zero => exact hv_l1
    | succ d' => exact validL_pushW d' hv_l1
  have hno_l2 : notHeadO (mBR0MidL a d restL) := by
    cases d with
    | zero => exact notHeadO_pushZ 0 (mBR0BaseL a restL)
    | succ d' => exact notHeadO_pushW d' (pushZ 0 (mBR0BaseL a restL))
  have henc_l1 : encGuardedHalf specL (pushZ 0 (mBR0BaseL a restL)) =
      (0 : Fin 2) >> encGuardedHalf specL (mBR0BaseL a restL) := by
    rw [encL_pushZ]; rfl
  have henc_l2 : encGuardedHalf specL (mBR0MidL a d restL) =
      ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ d) +> ((0 : Fin 2) >> encGuardedHalf specL (mBR0BaseL a restL))) := by
    cases d with
    | zero => exact henc_l1
    | succ d' => dsimp only [mBR0MidL]; rw [encL_pushW, henc_l1]
  have hbl_l2_ge : guardedStackBitLen specL (mBR0BaseL a restL) ≤ guardedStackBitLen specL (mBR0MidL a d restL) := by
    have hbl_l1 : guardedStackBitLen specL (mBR0BaseL a restL) ≤ guardedStackBitLen specL (pushZ 0 (mBR0BaseL a restL)) := by
      cases hb : mBR0BaseL a restL with
      | nil => simp only [pushZ, guardedStackBitLen_nil, guardedStackBitLen_cons]; omega
      | cons fb rb => rw [blL_pushZ_cons]; omega
    cases d with
    | zero => exact hbl_l1
    | succ d' => dsimp only [mBR0MidL]; rw [blL_pushW]; omega
  have hbl_lt : guardedStackBitLen specL ((.o, a + 1) :: restL) < guardedStackBitLen specL (mBR0OutL a d restL) := by
    dsimp only [mBR0OutL]
    rw [blL_pushO, bl_cons, blL_o]
    cases a with
    | zero => dsimp only [mBR0BaseL] at hbl_l2_ge; omega
    | succ a' =>
        dsimp only [mBR0BaseL] at hbl_l2_ge
        rw [bl_cons, blL_o] at hbl_l2_ge; omega
  refine ⟨headL_pushO .mBR0 6 _, validL_pushO 6 hv_l2, ?_, hbl_lt, ?_⟩
  · dsimp only [mBR0OutL]; rw [encL_pushO, henc_l2]
  · dsimp only [mBR0OutL]
    rw [pushO_of_notHeadO 6 hno_l2]
    cases a with
    | zero =>
        obtain ⟨rd1, wr1, p1, hhu1, hrd1, hwr1, _⟩ := hu_pushZ 0 restL
        cases d with
        | zero =>
            dsimp only [mBR0MidL, mBR0BaseL]
            have h1 := hu_prepend_out specL [(.o, 6)] (hu_prepend specL [(.o, 1)] hhu1)
            have hb1 : guardedStackBitLen specL [(.o, 1)] + rd1 = 2 + rd1 := rfl
            have hb2 : guardedStackBitLen specL [(.o, 6)] + wr1 = 7 + wr1 := rfl
            rw [hb1, hb2] at h1
            exact ⟨2 + rd1, 7 + wr1, p1, h1, by omega, by omega⟩
        | succ d' =>
            dsimp only [mBR0MidL, mBR0BaseL]
            have hnw_l1 : match pushZ 0 restL with | (.w, _) :: _ => False | _ => True := by
              cases restL with
              | nil => trivial
              | cons fr rr =>
                  rcases fr with ⟨tr, dr⟩
                  cases tr with
                  | o => exact False.elim hno_rest
                  | z => trivial
                  | w => cases dr <;> trivial
            have hpw : pushW d' (pushZ 0 restL) = [(.w, d')] ++ pushZ 0 restL := by
              cases hl1 : pushZ 0 restL with
              | nil => rfl
              | cons fl rl =>
                  rw [hl1] at hnw_l1
                  rcases fl with ⟨tl, dl⟩
                  cases tl with
                  | w => exact False.elim hnw_l1
                  | z => rfl
                  | o => rfl
            rw [hpw]
            have h1 := hu_prepend_out specL [(.o, 6), (.w, d')] (hu_prepend specL [(.o, 1)] hhu1)
            have hb1 : guardedStackBitLen specL [(.o, 1)] + rd1 = 2 + rd1 := rfl
            have hb2 : guardedStackBitLen specL [(.o, 6), (.w, d')] + wr1 = 7 + 6 * (d' + 1) + wr1 := by
              simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, blL_w]; omega
            rw [hb1, hb2] at h1
            exact ⟨2 + rd1, 7 + 6 * (d' + 1) + wr1, p1, h1, by omega, by omega⟩
    | succ a' =>
        if ha' : a' ≤ 3 then
          have hl2_eq : ∀ b : ℕ, b ≤ 3 → (.o, 6) :: mBR0MidL (b + 1) d restL =
              mBR0PfxZ d ++ ((.o, b) :: restL) := by
            intro b hb
            match b with
            | 0 | 1 | 2 | 3 => cases d <;> rfl
            | _ + 4 => omega
          rw [hl2_eq a' ha']
          have hpfx : guardedStackBitLen specL (mBR0PfxZ d) ≤ 6 * d + 8 := by
            cases d with
            | zero => simp only [mBR0PfxZ, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, blL_z]; omega
            | succ d' => simp only [mBR0PfxZ, guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, blL_w, blL_z]; omega
          refine ⟨2, guardedStackBitLen specL (mBR0PfxZ d), decide (2 ≤ a' + 2),
            Or.inr ⟨[], mBR0PfxZ d, .o, a' + 2, a', restL, rfl, rfl, by decide, ?_, ?_, ?_⟩,
            by omega, by omega⟩
          · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
          · simp only [specL, List.length]; omega
          · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
        else
          match a' with
          | 0 | 1 | 2 | 3 => omega
          | 4 =>
              have hl2_w : mBR0MidL 5 d restL = pushW d restL := by
                cases d with
                | zero => rfl
                | succ d' =>
                    change pushW d' (pushW 0 restL) = pushW (d' + 1) restL
                    rw [pushW_pushW 0 d' restL, Nat.zero_add]
              rw [hl2_w]
              have h1 := hu_prepend_out specL [(.o, 6)] (hu_prepend specL [(.o, 6)] (hu_pushW d restL))
              have hb1 : guardedStackBitLen specL [(.o, 6)] + 0 = 7 := rfl
              have hb2 : guardedStackBitLen specL [(.o, 6)] + 6 * (d + 1) = 6 * d + 13 := by
                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o]; omega
              rw [hb1, hb2] at h1
              exact ⟨7, 6 * d + 13, false, h1, by omega, by omega⟩
          | a'' + 5 =>
              have hl2_w : (.o, 6) :: mBR0MidL (a'' + 6) d restL = [(.o, 6), (.w, d)] ++ ((.o, a'') :: restL) := by
                cases d with
                | zero => rfl
                | succ d' =>
                    dsimp only [mBR0MidL, mBR0BaseL]
                    change [(.o, 6), (.w, 0 + d' + 1)] ++ ((.o, a'') :: restL) = _
                    rw [Nat.zero_add]
              rw [hl2_w]
              refine ⟨7, 6 * d + 13, true,
                Or.inr ⟨[], [(.o, 6), (.w, d)], .o, a'' + 7, a'', restL, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                by omega, by omega⟩
              · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
              · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
              · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma step_sound_mBR0 {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec ⟨.mBR0, L, R⟩ = true)
    (hst : stepStack ⟨.mBR0, L, R⟩ = some s') :
    StepSoundProp ⟨.mBR0, L, R⟩ s' := by
  have ⟨hhdL, _, hvL, hvR⟩ := (evalValid_iff _).mp hv
  dsimp only at hhdL hvL hvR
  by_cases hmatch : ∃ a restL d restR, L = (.o, a + 1) :: restL ∧ R = (.rw, d) :: restR
  · rcases hmatch with ⟨a, restL, d, restR, rfl, rfl⟩
    have hs'_eq : s' = ⟨.mBR0, mBR0OutL a d restL, restR⟩ := by
      unfold stepStack at hst; dsimp only at hst
      injection hst with h; exact h.symm
    rw [hs'_eq]
    have ⟨hhdL', hvL', hencL', hbl_lt, ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩⟩ :=
      mBR0_rw_L_props a d hvL
    have hvR' : validR restR = true := validR_tail hvR
    have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR0, mBR0OutL a d restL, restR⟩ = true :=
      mkValid (hhdL') (rfl) (hvL') (hvR')
    have hhuR : HalfUpdate specR ((.rw, d) :: restR) restR (6 * (d + 1)) 0 false := by
      have h := hu_pop_head specR (.rw, d) restR
      rw [blR_rw] at h; exact h
    have hencL_in : encGuardedHalf specL ((.o, a + 1) :: restL) =
        (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (mBR0BaseL a restL) := by
      cases a with
      | zero => rw [encL_cons_o]; rfl
      | succ a' =>
          dsimp only [mBR0BaseL]
          rw [encL_cons_o (a' + 2), encL_cons_o a',
            show a' + 2 + 1 = 2 + (a' + 1) by omega, list_pow_add [1] 2 (a' + 1), append_assoc_lb]
          rfl
    have htm : ((evalStackCfg ⟨.mBR0, (.o, a + 1) :: restL, (.rw, d) :: restR⟩)
        [target_tm]⊢^{20 * (d + 1)} evalStackCfg ⟨.mBR0, mBR0OutL a d restL, restR⟩) := by
      change (encGuardedHalf specL ((.o, a + 1) :: restL) {{1}}>
          ((0 : Fin 2) >> encGuardedHalf specR ((.rw, d) :: restR)))
        [target_tm]⊢^{20 * (d + 1)}
        (encGuardedHalf specL (mBR0OutL a d restL) {{1}}> ((0 : Fin 2) >> encGuardedHalf specR restR))
      rw [hencL_in, encR_cons_rw, lb_pow_rw_succ, hencL']
      have h1 := (tm_BR0_rw_one (encGuardedHalf specL (mBR0BaseL a restL))
        ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ d) +> encGuardedHalf specR restR)).1
      have h2 := sweep_BR0_rw_tail d ((0 : Fin 2) >> encGuardedHalf specL (mBR0BaseL a restL))
        (encGuardedHalf specR restR)
      have hcomp := mstep_add h1 h2
      rw [show 20 + 20 * d = 20 * (d + 1) by omega] at hcomp
      exact hcomp
    refine mkStepSound hvalid_out (20 * (d + 1)) ?_ (fun _ h => by nomatch h) (fun h => by nomatch h) (htm)
    exact jblu_same_R rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
      (Nat.le_of_lt hbl_lt) (fun _ => hbl_lt)
  · have hs' : s' = ⟨.mCL, L, bumpR 0 R⟩ := by
      unfold stepStack at hst; dsimp only at hst
      cases L with
      | nil => exact (Option.some.inj hst).symm
      | cons fl restL =>
          rcases fl with ⟨tl, dl⟩
          cases tl with
          | z => exact (Option.some.inj hst).symm
          | w => exact (Option.some.inj hst).symm
          | o =>
              cases dl with
              | zero => exact (Option.some.inj hst).symm
              | succ a =>
                  cases R with
                  | nil => exact (Option.some.inj hst).symm
                  | cons fr restR =>
                      rcases fr with ⟨tr, d⟩
                      cases tr with
                      | o => exact (Option.some.inj hst).symm
                      | r10 => exact (Option.some.inj hst).symm
                      | rw => exact False.elim (hmatch ⟨a, restL, d, restR, rfl, rfl⟩)
    rw [hs']
    have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, L, bumpR 0 R⟩ = true :=
      mkValid (rfl) (headR_bumpR .mCL 0 R) (hvL) (validR_bumpR 0 hvR)
    obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, hpne⟩ := hu_bumpR 0 hvR
    have ⟨htm, hdir⟩ := tm_BR0_fall (encGuardedHalf specL L) (encGuardedHalf specR R)
    have htm' : ((evalStackCfg ⟨.mBR0, L, R⟩) [target_tm]⊢^{1} evalStackCfg ⟨.mCL, L, bumpR 0 R⟩) := by
      change _ [target_tm]⊢^{1} (encGuardedHalf specL L <{{2}} encGuardedHalf specR (bumpR 0 R))
      rw [encR_bumpR]; exact htm
    refine mkStepSound hvalid_out (1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm')
    refine jblu_flip_RL rfl rfl (by omega) (hu_id specL L) hhuR (by omega) (by omega)
      (fun h => by nomatch h) (fun hpR => Or.inr ?_)
    have hne := hpne hpR
    cases R with
    | nil => exact False.elim (hne rfl)
    | cons f rest =>
        dsimp only; have hc : cushR .mBR0 (f :: rest) = 1 := rfl
        rw [hc, blR_bumpR_cons]; omega

-- ============================================================================
-- Per-mode soundness 2: `mBR1`
-- ============================================================================

private lemma step_sound_mBR1 {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec ⟨.mBR1, L, R⟩ = true)
    (hst : stepStack ⟨.mBR1, L, R⟩ = some s') :
    StepSoundProp ⟨.mBR1, L, R⟩ s' := by
  have ⟨_, hhdR, hvL, hvR⟩ := (evalValid_iff _).mp hv
  dsimp only at hhdR hvL hvR
  unfold stepStack at hst; dsimp only at hst
  cases R with
  | nil => nomatch hhdR
  | cons f restR =>
      rcases f with ⟨t0, d0⟩
      cases t0 with
      | r10 =>
          cases d0 with
          | zero =>
              injection hst with hs'; rw [← hs']
              have hvR' := validR_tail hvR
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR0, pushO 0 L, restR⟩ = true :=
                mkValid (headL_pushO .mBR0 0 L) (rfl) (validL_pushO 0 hvL) (hvR')
              have hhuR := hu_pop_head specR (.r10, 0) restR
              have htm : ((evalStackCfg ⟨.mBR1, L, (.r10, 0) :: restR⟩) [target_tm]⊢^{1}
                  evalStackCfg ⟨.mBR0, pushO 0 L, restR⟩) := by
                change (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.r10, 0) :: restR))
                  [target_tm]⊢^{1} (encGuardedHalf specL (pushO 0 L) {{1}}> ((0 : Fin 2) >> encGuardedHalf specR restR))
                rw [encR_cons_r10, lb_pow_10_succ, encL_pushO]
                exact tm_BR1_10 (encGuardedHalf specL L) (encGuardedHalf specR restR)
              refine mkStepSound hvalid_out (1) ?_ (fun _ h => by nomatch h) (fun h => by nomatch h) (htm)
              exact jblu_same_R rfl rfl (by omega) (hu_pushO 0 L) hhuR
                (by simp only [blR_r10] at hhuR ⊢; omega) (by omega)
                (by dsimp only; rw [blL_pushO]; omega) (fun h => by nomatch h)
          | succ d0' =>
              injection hst with hs'; rw [← hs']
              have hvR_rem : validR ((.r10, d0') :: restR) = true := validR_r10_any d0' (d0' + 1) hvR
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, pushO 0 L, bumpR 0 ((.r10, d0') :: restR)⟩ = true :=
                mkValid (rfl) (headR_bumpR .mCL 0 _) (validL_pushO 0 hvL) (validR_bumpR 0 hvR_rem)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_peel_r10_bumpR 0 d0' (rest := restR)
              have ⟨htm0, hdir0⟩ := tm_BR1_10_c (encGuardedHalf specL L) (encGuardedHalf specR ((.r10, d0') :: restR))
              have hcfg_eq : evalStackCfg ⟨.mBR1, L, (.r10, d0' + 1) :: restR⟩ =
                  (encGuardedHalf specL L {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.r10, d0') :: restR))) := by
                change (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.r10, d0' + 1) :: restR)) = _
                rw [encR_cons_r10 (d0' + 1), lb_pow_10_succ, ← encR_cons_r10 d0']
              have htm : ((evalStackCfg ⟨.mBR1, L, (.r10, d0' + 1) :: restR⟩) [target_tm]⊢^{2}
                  evalStackCfg ⟨.mCL, pushO 0 L, bumpR 0 ((.r10, d0') :: restR)⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{2} (encGuardedHalf specL (pushO 0 L) <{{2}} encGuardedHalf specR (bumpR 0 ((.r10, d0') :: restR)))
                rw [encL_pushO, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR1, L, (.r10, d0' + 1) :: restR⟩) 2 Dir.left := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (2) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
              refine jblu_flip_RL rfl rfl (by omega) (hu_pushO 0 L) hhuR (by omega) (by omega)
                (fun h => by nomatch h) (fun _ => Or.inr ?_)
              dsimp only; have hc : cushR .mBR1 ((.r10, d0' + 1) :: restR) = 0 := rfl
              rw [hc, blL_pushO, blR_bumpR_cons, bl_cons, bl_cons, blR_r10, blR_r10]; omega
      | rw =>
          cases d0 with
          | zero =>
              injection hst with hs'; rw [← hs']
              have hvR' := validR_tail hvR
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, pushO 2 L, bumpR 0 (pushR10 0 restR)⟩ = true :=
                mkValid (rfl) (headR_bumpR .mCL 0 _) (validL_pushO 2 hvL) (validR_bumpR 0 (validR_pushR10 0 hvR'))
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_rw0_bumpR 0 restR
              have hsw := sweep_B1 3 (encGuardedHalf specL L) ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR)
              have ⟨hbf, hdirf⟩ := tm_BR0_fall ((([1] : List (Fin 2)) ^ 3) +> encGuardedHalf specL L)
                ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR)
              have hcfg_eq : evalStackCfg ⟨.mBR1, L, (.rw, 0) :: restR⟩ =
                  (encGuardedHalf specL L {{1}}> ((([1] : List (Fin 2)) ^ 3) +>
                    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR))) := by
                change (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.rw, 0) :: restR)) = _
                rw [encR_cons_rw]; rfl
              have htm : ((evalStackCfg ⟨.mBR1, L, (.rw, 0) :: restR⟩) [target_tm]⊢^{4}
                  evalStackCfg ⟨.mCL, pushO 2 L, bumpR 0 (pushR10 0 restR)⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{3 + 1} (encGuardedHalf specL (pushO 2 L) <{{2}} encGuardedHalf specR (bumpR 0 (pushR10 0 restR)))
                rw [encL_pushO, encR_bumpR, encR_pushR10]
                exact mstep_add hsw hbf
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR1, L, (.rw, 0) :: restR⟩) 4 Dir.left := by
                rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdirf
              refine mkStepSound hvalid_out (4) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
              refine jblu_flip_RL rfl rfl (by omega) (hu_pushO 2 L) hhuR (by omega) (by omega)
                (fun h => by nomatch h) (fun _ => Or.inr ?_)
              dsimp only; have hc : cushR .mBR1 ((.rw, 0) :: restR) = 0 := rfl
              have hge := blR_bumpR_ge 0 (pushR10 0 restR)
              rw [blR_pushR10] at hge; rw [hc, blL_pushO, bl_cons (spec := specR), blR_rw]; omega
          | succ d0' =>
              injection hst with hs'; rw [← hs']
              have hvR_rw : validR ((.rw, d0') :: restR) = true := validR_rw_any d0' (d0' + 1) hvR
              have hvR_10 : validR ((.r10, 0) :: (.rw, d0') :: restR) = true := hvR_rw
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, pushO 2 L, bumpR 0 ((.r10, 0) :: (.rw, d0') :: restR)⟩ = true :=
                mkValid (rfl) (headR_bumpR .mCL 0 _) (validL_pushO 2 hvL) (validR_bumpR 0 hvR_10)
              have hhuR := hu_rw_succ_bumpR 0 d0' restR
              have hsw := sweep_B1 3 (encGuardedHalf specL L)
                ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d0') :: restR))
              have ⟨hbf, hdirf⟩ := tm_BR0_fall ((([1] : List (Fin 2)) ^ 3) +> encGuardedHalf specL L)
                ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d0') :: restR))
              have hcfg_eq : evalStackCfg ⟨.mBR1, L, (.rw, d0' + 1) :: restR⟩ =
                  (encGuardedHalf specL L {{1}}> ((([1] : List (Fin 2)) ^ 3) +>
                    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d0') :: restR)))) := by
                change (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.rw, d0' + 1) :: restR)) = _
                rw [encR_cons_rw (d0' + 1), lb_pow_rw_succ, ← encR_cons_rw d0']; rfl
              have htm : ((evalStackCfg ⟨.mBR1, L, (.rw, d0' + 1) :: restR⟩) [target_tm]⊢^{4}
                  evalStackCfg ⟨.mCL, pushO 2 L, bumpR 0 ((.r10, 0) :: (.rw, d0') :: restR)⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{3 + 1} (encGuardedHalf specL (pushO 2 L) <{{2}} encGuardedHalf specR (bumpR 0 ((.r10, 0) :: (.rw, d0') :: restR)))
                rw [encL_pushO, encR_bumpR, encR_cons_r10]; exact mstep_add hsw hbf
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR1, L, (.rw, d0' + 1) :: restR⟩) 4 Dir.left := by
                rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdirf
              refine mkStepSound hvalid_out (4) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
              refine jblu_flip_RL rfl rfl (by omega) (hu_pushO 2 L) hhuR (by omega) (by omega)
                (fun h => by nomatch h) (fun _ => Or.inr ?_)
              dsimp only; have hc : cushR .mBR1 ((.rw, d0' + 1) :: restR) = 0 := rfl
              rw [hc, blL_pushO, blR_bumpR_cons, bl_cons, bl_cons, bl_cons, blR_rw, blR_r10, blR_rw]; omega
      | o =>
          cases restR with
          | nil => nomatch hst
          | cons g rest2 =>
              rcases g with ⟨t1, d1⟩
              cases t1 with
              | o => nomatch hst
              | r10 =>
                  cases d1 with
                  | zero =>
                      injection hst with hs'; rw [← hs']
                      have hvR' := validR_tail (validR_tail hvR)
                      have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR0, pushO (d0 + 1) L, rest2⟩ = true :=
                        mkValid (headL_pushO .mBR0 (d0 + 1) L) (rfl) (validL_pushO (d0 + 1) hvL) (hvR')
                      have hhuR : HalfUpdate specR ((.o, d0) :: (.r10, 0) :: rest2) rest2 (d0 + 3) 0 false :=
                        Or.inl ⟨[(.o, d0), (.r10, 0)], [], rest2, rfl, rfl,
                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, blR_r10], rfl, rfl⟩
                      have hsw := sweep_B1 (d0 + 1) (encGuardedHalf specL L) (encGuardedHalf specR ((.r10, 0) :: rest2))
                      have h10 := tm_BR1_10 ((([1] : List (Fin 2)) ^ (d0 + 1)) +> encGuardedHalf specL L)
                        (encGuardedHalf specR rest2)
                      have htm : ((evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.r10, 0) :: rest2⟩) [target_tm]⊢^{(d0 + 1) + 1}
                          evalStackCfg ⟨.mBR0, pushO (d0 + 1) L, rest2⟩) := by
                        change (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.o, d0) :: (.r10, 0) :: rest2))
                          [target_tm]⊢^{(d0 + 1) + 1}
                          (encGuardedHalf specL (pushO (d0 + 1) L) {{1}}> ((0 : Fin 2) >> encGuardedHalf specR rest2))
                        rw [encR_cons_o]
                        have hsw' := hsw
                        rw [encR_cons_r10, lb_pow_10_succ] at hsw'
                        have hcomp := mstep_add hsw' h10
                        have hl_eq : ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d0 + 1)) +> encGuardedHalf specL L)) =
                            encGuardedHalf specL (pushO (d0 + 1) L) := by
                          rw [encL_pushO]; rfl
                        rw [hl_eq] at hcomp; exact hcomp
                      refine mkStepSound hvalid_out ((d0 + 1) + 1) ?_ (fun _ h => by nomatch h) (fun h => by nomatch h) (htm)
                      exact jblu_same_R rfl rfl (by omega) (hu_pushO (d0 + 1) L) hhuR (by omega) (by omega)
                        (by dsimp only; rw [blL_pushO]; omega) (fun h => by nomatch h)
                  | succ d1' =>
                      injection hst with hs'; rw [← hs']
                      have hvR_rem : validR ((.r10, d1') :: rest2) = true :=
                        validR_r10_any d1' (d1' + 1) (validR_tail hvR)
                      have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, pushO (d0 + 1) L, bumpR 0 ((.r10, d1') :: rest2)⟩ = true :=
                        mkValid (rfl) (headR_bumpR .mCL 0 _) (validL_pushO (d0 + 1) hvL) (validR_bumpR 0 hvR_rem)
                      obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1⟩ := hu_peel_r10_bumpR 0 d1' (rest := rest2)
                      have hhuR := hu_prepend specR [(.o, d0)] hhuR1
                      have hsw := sweep_B1 (d0 + 1) (encGuardedHalf specL L)
                        ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.r10, d1') :: rest2))
                      have ⟨h10c, hdirc⟩ := tm_BR1_10_c ((([1] : List (Fin 2)) ^ (d0 + 1)) +> encGuardedHalf specL L)
                        (encGuardedHalf specR ((.r10, d1') :: rest2))
                      have hcfg_eq : evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.r10, d1' + 1) :: rest2⟩ =
                          (encGuardedHalf specL L {{1}}> ((([1] : List (Fin 2)) ^ (d0 + 1)) +>
                            ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.r10, d1') :: rest2)))) := by
                        change (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.o, d0) :: (.r10, d1' + 1) :: rest2)) = _
                        rw [encR_cons_o, encR_cons_r10 (d1' + 1), lb_pow_10_succ, ← encR_cons_r10 d1']
                      have htm : ((evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.r10, d1' + 1) :: rest2⟩) [target_tm]⊢^{(d0 + 1) + 2}
                          evalStackCfg ⟨.mCL, pushO (d0 + 1) L, bumpR 0 ((.r10, d1') :: rest2)⟩) := by
                        rw [hcfg_eq]
                        have hcomp := mstep_add hsw h10c
                        have hl_eq : ((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d0 + 1)) +> encGuardedHalf specL L)) =
                            encGuardedHalf specL (pushO (d0 + 1) L) := by
                          rw [encL_pushO]; rfl
                        rw [hl_eq] at hcomp
                        change _ [target_tm]⊢^{(d0 + 1) + 2} (encGuardedHalf specL (pushO (d0 + 1) L) <{{2}} encGuardedHalf specR (bumpR 0 ((.r10, d1') :: rest2)))
                        rw [encR_bumpR]; exact hcomp
                      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.r10, d1' + 1) :: rest2⟩) ((d0 + 1) + 2) Dir.left := by
                        rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdirc
                      refine mkStepSound hvalid_out ((d0 + 1) + 2) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                      have hrd_tot : 0 + (guardedStackBitLen specR [(.o, d0)] + rdR1) ≤ ((d0 + 1) + 2) + 16 := by
                        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o]; omega
                      refine jblu_flip_RL rfl rfl (by omega) (hu_pushO (d0 + 1) L) hhuR hrd_tot (by omega)
                        (fun h => by nomatch h) (fun _ => Or.inr ?_)
                      dsimp only; have hc : cushR .mBR1 ((.o, d0) :: (.r10, d1' + 1) :: rest2) = 0 := rfl
                      rw [hc, blL_pushO, blR_bumpR_cons, bl_cons, bl_cons, bl_cons, blR_o, blR_r10, blR_r10]; omega
              | rw =>
                  cases d1 with
                  | zero =>
                      injection hst with hs'; rw [← hs']
                      have hvR2 := validR_tail (validR_tail hvR)
                      have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, pushO (d0 + 3) L, bumpR 0 (pushR10 0 rest2)⟩ = true :=
                        mkValid (rfl) (headR_bumpR .mCL 0 _) (validL_pushO (d0 + 3) hvL) (validR_bumpR 0 (validR_pushR10 0 hvR2))
                      obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1⟩ := hu_rw0_bumpR 0 rest2
                      have hhuR := hu_prepend specR [(.o, d0)] hhuR1
                      have hsw := sweep_B1 (d0 + 4) (encGuardedHalf specL L)
                        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)
                      have ⟨hbf, hdirf⟩ := tm_BR0_fall ((([1] : List (Fin 2)) ^ (d0 + 4)) +> encGuardedHalf specL L)
                        ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)
                      have hcfg_eq : evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.rw, 0) :: rest2⟩ =
                          (encGuardedHalf specL L {{1}}> ((([1] : List (Fin 2)) ^ (d0 + 4)) +>
                            ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2))) := by
                        change (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.o, d0) :: (.rw, 0) :: rest2)) = _
                        rw [encR_cons_o, encR_cons_rw, show d0 + 4 = (d0 + 1) + 3 by omega,
                          list_pow_add [1] (d0 + 1) 3, append_assoc_lb]; rfl
                      have htm : ((evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.rw, 0) :: rest2⟩) [target_tm]⊢^{(d0 + 4) + 1}
                          evalStackCfg ⟨.mCL, pushO (d0 + 3) L, bumpR 0 (pushR10 0 rest2)⟩) := by
                        rw [hcfg_eq]
                        change _ [target_tm]⊢^{(d0 + 4) + 1} (encGuardedHalf specL (pushO (d0 + 3) L) <{{2}} encGuardedHalf specR (bumpR 0 (pushR10 0 rest2)))
                        rw [encL_pushO, encR_bumpR, encR_pushR10]; exact mstep_add hsw hbf
                      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.rw, 0) :: rest2⟩) ((d0 + 4) + 1) Dir.left := by
                        rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdirf
                      refine mkStepSound hvalid_out ((d0 + 4) + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                      have hrd_tot : 0 + (guardedStackBitLen specR [(.o, d0)] + rdR1) ≤ ((d0 + 4) + 1) + 16 := by
                        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o]; omega
                      refine jblu_flip_RL rfl rfl (by omega) (hu_pushO (d0 + 3) L) hhuR hrd_tot (by omega)
                        (fun h => by nomatch h) (fun _ => Or.inr ?_)
                      dsimp only; have hc : cushR .mBR1 ((.o, d0) :: (.rw, 0) :: rest2) = 0 := rfl
                      have hge := blR_bumpR_ge 0 (pushR10 0 rest2)
                      rw [blR_pushR10] at hge; rw [hc, blL_pushO, bl_cons (spec := specR), bl_cons (spec := specR), blR_o, blR_rw]; omega
                  | succ d1' =>
                      injection hst with hs'; rw [← hs']
                      have hvR_rw : validR ((.rw, d1') :: rest2) = true :=
                        validR_rw_any d1' (d1' + 1) (validR_tail hvR)
                      have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, pushO (d0 + 3) L, bumpR 0 ((.r10, 0) :: (.rw, d1') :: rest2)⟩ = true :=
                        mkValid (rfl) (headR_bumpR .mCL 0 _) (validL_pushO (d0 + 3) hvL) (validR_bumpR 0 hvR_rw)
                      have hhuR := hu_prepend specR [(.o, d0)] (hu_rw_succ_bumpR 0 d1' rest2)
                      have hsw := sweep_B1 (d0 + 4) (encGuardedHalf specL L)
                        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d1') :: rest2))
                      have ⟨hbf, hdirf⟩ := tm_BR0_fall ((([1] : List (Fin 2)) ^ (d0 + 4)) +> encGuardedHalf specL L)
                        ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d1') :: rest2))
                      have hcfg_eq : evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.rw, d1' + 1) :: rest2⟩ =
                          (encGuardedHalf specL L {{1}}> ((([1] : List (Fin 2)) ^ (d0 + 4)) +>
                            ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d1') :: rest2)))) := by
                        change (encGuardedHalf specL L {{1}}> encGuardedHalf specR ((.o, d0) :: (.rw, d1' + 1) :: rest2)) = _
                        rw [encR_cons_o, encR_cons_rw (d1' + 1), lb_pow_rw_succ, ← encR_cons_rw d1',
                          show d0 + 4 = (d0 + 1) + 3 by omega, list_pow_add [1] (d0 + 1) 3, append_assoc_lb]; rfl
                      have htm : ((evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.rw, d1' + 1) :: rest2⟩) [target_tm]⊢^{(d0 + 4) + 1}
                          evalStackCfg ⟨.mCL, pushO (d0 + 3) L, bumpR 0 ((.r10, 0) :: (.rw, d1') :: rest2)⟩) := by
                        rw [hcfg_eq]
                        change _ [target_tm]⊢^{(d0 + 4) + 1} (encGuardedHalf specL (pushO (d0 + 3) L) <{{2}} encGuardedHalf specR (bumpR 0 ((.r10, 0) :: (.rw, d1') :: rest2)))
                        rw [encL_pushO, encR_bumpR, encR_cons_r10]; exact mstep_add hsw hbf
                      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mBR1, L, (.o, d0) :: (.rw, d1' + 1) :: rest2⟩) ((d0 + 4) + 1) Dir.left := by
                        rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdirf
                      refine mkStepSound hvalid_out ((d0 + 4) + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                      have hrd_tot : 0 + (guardedStackBitLen specR [(.o, d0)] + 6) ≤ ((d0 + 4) + 1) + 16 := by
                        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o]; omega
                      refine jblu_flip_RL rfl rfl (by omega) (hu_pushO (d0 + 3) L) hhuR hrd_tot (by omega)
                        (fun h => by nomatch h) (fun _ => Or.inr ?_)
                      dsimp only; have hc : cushR .mBR1 ((.o, d0) :: (.rw, d1' + 1) :: rest2) = 0 := rfl
                      rw [hc, blL_pushO, blR_bumpR_cons, bl_cons, bl_cons, bl_cons, bl_cons, blR_o, blR_rw, blR_r10, blR_rw]; omega

-- ============================================================================
-- Per-mode soundness 3: `mDR` (`s.L = []` AND `s.L = l0 :: lRest`)
-- ============================================================================

private lemma step_sound_mDR {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec ⟨.mDR, L, R⟩ = true)
    (hst : stepStack ⟨.mDR, L, R⟩ = some s') :
    StepSoundProp ⟨.mDR, L, R⟩ s' := by
  have ⟨_, _, hvL, hvR⟩ := (evalValid_iff _).mp hv
  dsimp only at hvL hvR
  unfold stepStack at hst; dsimp only at hst
  cases L with
  | nil =>
      cases R with
      | nil =>
          injection hst with hs'; rw [← hs']
          have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, [], [(.r10, 0)]⟩ = true := rfl
          have hhuR : HalfUpdate specR [] [(.r10, 0)] 0 2 false :=
            Or.inl ⟨[], [(.r10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩
          have ⟨htm0, hdir0⟩ := tm_DR_nil default
          have htm : ((evalStackCfg ⟨.mDR, [], []⟩) [target_tm]⊢^{1} evalStackCfg ⟨.mEL, [], [(.r10, 0)]⟩) := by
            change (default {{3}}> default) [target_tm]⊢^{1} (default <{{4}} encGuardedHalf specR [(.r10, 0)])
            rw [encR_cons_r10, encR_nil, lb_pow_10_succ]
            change _ [target_tm]⊢^{1} (default <{{4}} ((1 : Fin 2) >> ((0 : Fin 2) >> default)))
            rw [zero_cons_default]; exact htm0
          refine mkStepSound hvalid_out (1) ?_ (fun _ _ => hdir0) (fun h => by nomatch h) (htm)
          exact jblu_flip_RL rfl rfl (by omega) (hu_id specL []) hhuR (by omega) (by omega)
            (fun h => by nomatch h) (fun h => by nomatch h)
      | cons f restR =>
          rcases f with ⟨t0, d0⟩
          cases t0 with
          | o =>
              injection hst with hs'; rw [← hs']
              have hvR' := validR_tail hvR
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mDR, [], restR⟩ = true :=
                mkValid (rfl) (rfl) (rfl) (hvR')
              have hhuR : HalfUpdate specR ((.o, d0) :: restR) restR (d0 + 1) 0 false := by
                have h := hu_pop_head specR (.o, d0) restR; rw [blR_o] at h; exact h
              have hsw := sweep_D1 (d0 + 1) default (encGuardedHalf specR restR)
              rw [pow_0_default] at hsw
              have htm : ((evalStackCfg ⟨.mDR, [], (.o, d0) :: restR⟩) [target_tm]⊢^{d0 + 1}
                  evalStackCfg ⟨.mDR, [], restR⟩) := by
                change (default {{3}}> encGuardedHalf specR ((.o, d0) :: restR)) [target_tm]⊢^{d0 + 1}
                  (default {{3}}> encGuardedHalf specR restR)
                rw [encR_cons_o]; exact hsw
              refine mkStepSound hvalid_out (d0 + 1) ?_ (fun _ h => by nomatch h) (fun h => by nomatch h) (htm)
              exact jblu_same_R rfl rfl (by omega) (hu_id specL []) hhuR (by omega) (by omega)
                (Nat.le_refl _) (fun h => by nomatch h)
          | r10 =>
              cases d0 with
              | zero =>
                  injection hst with hs'; rw [← hs']
                  have hvR' := validR_tail hvR
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, [], bumpR 2 restR⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mCL 2 restR) (rfl) (validR_bumpR 2 hvR')
                  obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1, _⟩ := hu_bumpR 2 hvR'
                  have hhuR := hu_prepend specR [(.r10, 0)] hhuR1
                  have ⟨htm0, hdir0⟩ := tm_DR_10_nil (encGuardedHalf specR restR)
                  have hcfg_eq : evalStackCfg ⟨.mDR, [], (.r10, 0) :: restR⟩ =
                      (default {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR)) := by
                    change (default {{3}}> encGuardedHalf specR ((.r10, 0) :: restR)) = _
                    rw [encR_cons_r10]; rfl
                  have htm : ((evalStackCfg ⟨.mDR, [], (.r10, 0) :: restR⟩) [target_tm]⊢^{4}
                      evalStackCfg ⟨.mCL, [], bumpR 2 restR⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{4} (default <{{2}} encGuardedHalf specR (bumpR 2 restR))
                    rw [encR_bumpR]; exact htm0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, [], (.r10, 0) :: restR⟩) 4 Dir.left := by
                    rw [hcfg_eq]; exact hdir0
                  refine mkStepSound hvalid_out (4) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                  have hrd_tot : 0 + (guardedStackBitLen specR [(.r10, 0)] + rdR1) ≤ 4 + 16 := by
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_r10]; omega
                  refine jblu_flip_RL rfl rfl (by omega) (hu_id specL []) hhuR hrd_tot (by omega)
                    (fun h => by nomatch h) (fun _ => Or.inl ?_)
                  dsimp only; have hc : cushR .mDR ((.r10, 0) :: restR) = 0 := rfl
                  have hge := blR_bumpR_ge 2 restR
                  rw [hc, bl_cons, blR_r10]; omega
              | succ d0' =>
                  injection hst with hs'; rw [← hs']
                  have hvR_rem : validR ((.r10, d0') :: restR) = true := validR_r10_any d0' (d0' + 1) hvR
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, [], bumpR 2 ((.r10, d0') :: restR)⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mCL 2 _) (rfl) (validR_bumpR 2 hvR_rem)
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_peel_r10_bumpR 2 d0' (rest := restR)
                  have ⟨htm0, hdir0⟩ := tm_DR_10_nil (encGuardedHalf specR ((.r10, d0') :: restR))
                  have hcfg_eq : evalStackCfg ⟨.mDR, [], (.r10, d0' + 1) :: restR⟩ =
                      (default {{3}}> ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.r10, d0') :: restR))) := by
                    change (default {{3}}> encGuardedHalf specR ((.r10, d0' + 1) :: restR)) = _
                    rw [encR_cons_r10 (d0' + 1), lb_pow_10_succ, ← encR_cons_r10 d0']
                  have htm : ((evalStackCfg ⟨.mDR, [], (.r10, d0' + 1) :: restR⟩) [target_tm]⊢^{4}
                      evalStackCfg ⟨.mCL, [], bumpR 2 ((.r10, d0') :: restR)⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{4} (default <{{2}} encGuardedHalf specR (bumpR 2 ((.r10, d0') :: restR)))
                    rw [encR_bumpR]; exact htm0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, [], (.r10, d0' + 1) :: restR⟩) 4 Dir.left := by
                    rw [hcfg_eq]; exact hdir0
                  refine mkStepSound hvalid_out (4) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                  refine jblu_flip_RL rfl rfl (by omega) (hu_id specL []) hhuR (by omega) (by omega)
                    (fun h => by nomatch h) (fun _ => Or.inl ?_)
                  dsimp only; have hc : cushR .mDR ((.r10, d0' + 1) :: restR) = 0 := rfl
                  rw [hc, blR_bumpR_cons, bl_cons, bl_cons, blR_r10, blR_r10]; omega
          | rw =>
              cases d0 with
              | zero =>
                  injection hst with hs'; rw [← hs']
                  have hvR' := validR_tail hvR
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mFL, [], bumpR 3 (pushR10 0 restR)⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mFL 3 _) (rfl) (validR_bumpR 3 (validR_pushR10 0 hvR'))
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_rw0_bumpR 3 restR
                  have ⟨htm0, hdir0⟩ := tm_DR_rw_nil ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR)
                  have hcfg_eq : evalStackCfg ⟨.mDR, [], (.rw, 0) :: restR⟩ =
                      (default {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                        ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR))) := by
                    change (default {{3}}> encGuardedHalf specR ((.rw, 0) :: restR)) = _
                    rw [encR_cons_rw]; rfl
                  have htm : ((evalStackCfg ⟨.mDR, [], (.rw, 0) :: restR⟩) [target_tm]⊢^{7}
                      evalStackCfg ⟨.mFL, [], bumpR 3 (pushR10 0 restR)⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{7} (default <{{5}} encGuardedHalf specR (bumpR 3 (pushR10 0 restR)))
                    rw [encR_bumpR, encR_pushR10]; exact htm0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, [], (.rw, 0) :: restR⟩) 7 Dir.left := by
                    rw [hcfg_eq]; exact hdir0
                  refine mkStepSound hvalid_out (7) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                  refine jblu_flip_RL rfl rfl (by omega) (hu_id specL []) hhuR (by omega) (by omega)
                    (fun h => by nomatch h) (fun _ => Or.inr ?_)
                  dsimp only; have hc : cushR .mDR ((.rw, 0) :: restR) = 0 := rfl
                  have hge := blR_bumpR_ge 3 (pushR10 0 restR)
                  rw [blR_pushR10] at hge; rw [hc, bl_cons (spec := specR), blR_rw]; omega
              | succ d0' =>
                  injection hst with hs'; rw [← hs']
                  have hvR_rw : validR ((.rw, d0') :: restR) = true := validR_rw_any d0' (d0' + 1) hvR
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mFL, [], bumpR 3 ((.r10, 0) :: (.rw, d0') :: restR)⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mFL 3 _) (rfl) (validR_bumpR 3 hvR_rw)
                  have hhuR := hu_rw_succ_bumpR 3 d0' restR
                  have ⟨htm0, hdir0⟩ := tm_DR_rw_nil ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d0') :: restR))
                  have hcfg_eq : evalStackCfg ⟨.mDR, [], (.rw, d0' + 1) :: restR⟩ =
                      (default {{3}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
                        ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d0') :: restR)))) := by
                    change (default {{3}}> encGuardedHalf specR ((.rw, d0' + 1) :: restR)) = _
                    rw [encR_cons_rw (d0' + 1), lb_pow_rw_succ, ← encR_cons_rw d0']
                  have htm : ((evalStackCfg ⟨.mDR, [], (.rw, d0' + 1) :: restR⟩) [target_tm]⊢^{7}
                      evalStackCfg ⟨.mFL, [], bumpR 3 ((.r10, 0) :: (.rw, d0') :: restR)⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{7} (default <{{5}} encGuardedHalf specR (bumpR 3 ((.r10, 0) :: (.rw, d0') :: restR)))
                    rw [encR_bumpR, encR_cons_r10]; exact htm0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, [], (.rw, d0' + 1) :: restR⟩) 7 Dir.left := by
                    rw [hcfg_eq]; exact hdir0
                  refine mkStepSound hvalid_out (7) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                  refine jblu_flip_RL rfl rfl (by omega) (hu_id specL []) hhuR (by omega) (by omega)
                    (fun h => by nomatch h) (fun _ => Or.inr ?_)
                  dsimp only; have hc : cushR .mDR ((.rw, d0' + 1) :: restR) = 0 := rfl
                  rw [hc, blR_bumpR_cons, bl_cons, bl_cons, bl_cons, blR_rw, blR_r10, blR_rw]; omega
  | cons l0 lRest =>
      set Lne := l0 :: lRest
      cases R with
      | nil =>
          injection hst with hs'; rw [← hs']
          have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, Lne, [(.r10, 0)]⟩ = true :=
            mkValid (rfl) (rfl) (hvL) (rfl)
          have hhuR : HalfUpdate specR [] [(.r10, 0)] 0 2 false :=
            Or.inl ⟨[], [(.r10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩
          have ⟨htm0, hdir0⟩ := tm_DR_nil (encGuardedHalf specL Lne)
          have htm : ((evalStackCfg ⟨.mDR, Lne, []⟩) [target_tm]⊢^{1} evalStackCfg ⟨.mEL, Lne, [(.r10, 0)]⟩) := by
            change (encGuardedHalf specL Lne {{3}}> default) [target_tm]⊢^{1}
              (encGuardedHalf specL Lne <{{4}} encGuardedHalf specR [(.r10, 0)])
            rw [encR_cons_r10, encR_nil, lb_pow_10_succ]
            change _ [target_tm]⊢^{1} (encGuardedHalf specL Lne <{{4}} ((1 : Fin 2) >> ((0 : Fin 2) >> (default : ListBlank (Fin 2)))))
            rw [zero_cons_default]; exact htm0
          refine mkStepSound hvalid_out (1) ?_ (fun _ _ => hdir0) (fun h => by nomatch h) (htm)
          exact jblu_flip_RL rfl rfl (by omega) (hu_id specL Lne) hhuR (by omega) (by omega)
            (fun h => by nomatch h) (fun h => by nomatch h)
      | cons f restR =>
          rcases f with ⟨t0, d0⟩
          obtain ⟨rdL0, wrL0, pL0, hhuL0, hrdL0, hwrL0, hpL0⟩ := hu_pushZ 0 Lne
          cases t0 with
          | r10 =>
              cases d0 with
              | zero =>
                  injection hst with hs'; rw [← hs']
                  have hvR' := validR_tail hvR
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, pushZ 0 Lne, bumpR 0 restR⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mEL 0 restR) (validL_pushZ 0 hvL) (validR_bumpR 0 hvR')
                  obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1, _⟩ := hu_bumpR 0 hvR'
                  have hhuR := hu_prepend specR [(.r10, 0)] hhuR1
                  have hsw := sweep_D1 1 (encGuardedHalf specL Lne) ((0 : Fin 2) >> encGuardedHalf specR restR)
                  have ⟨hd0, hdird⟩ := tm_DR_0 ((([0] : List (Fin 2)) ^ 1) +> encGuardedHalf specL Lne)
                    (encGuardedHalf specR restR)
                  have hcfg_eq : evalStackCfg ⟨.mDR, Lne, (.r10, 0) :: restR⟩ =
                      (encGuardedHalf specL Lne {{3}}> ((([1] : List (Fin 2)) ^ 1) +> ((0 : Fin 2) >> encGuardedHalf specR restR))) := by
                    change (encGuardedHalf specL Lne {{3}}> encGuardedHalf specR ((.r10, 0) :: restR)) = _
                    rw [encR_cons_r10]; rfl
                  have htm : ((evalStackCfg ⟨.mDR, Lne, (.r10, 0) :: restR⟩) [target_tm]⊢^{1 + 1}
                      evalStackCfg ⟨.mEL, pushZ 0 Lne, bumpR 0 restR⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{1 + 1} (encGuardedHalf specL (pushZ 0 Lne) <{{4}} encGuardedHalf specR (bumpR 0 restR))
                    rw [encL_pushZ, encR_bumpR]; exact mstep_add hsw hd0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, Lne, (.r10, 0) :: restR⟩) (1 + 1) Dir.left := by
                    rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdird
                  refine mkStepSound hvalid_out (1 + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                  have hrd_tot : rdL0 + (guardedStackBitLen specR [(.r10, 0)] + rdR1) ≤ (1 + 1) + 16 := by
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_r10]; omega
                  refine jblu_flip_RL rfl rfl (by omega) hhuL0 hhuR hrd_tot (by omega) hpL0 (fun _ => Or.inr ?_)
                  dsimp only [Lne]; have hc : cushR .mDR ((.r10, 0) :: restR) = 0 := rfl
                  have hge := blR_bumpR_ge 0 restR
                  rw [hc, blL_pushZ_cons, bl_cons (spec := specR), blR_r10]; omega
              | succ d0' =>
                  injection hst with hs'; rw [← hs']
                  have hvR_rem : validR ((.r10, d0') :: restR) = true := validR_r10_any d0' (d0' + 1) hvR
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, pushZ 0 Lne, bumpR 0 ((.r10, d0') :: restR)⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mEL 0 _) (validL_pushZ 0 hvL) (validR_bumpR 0 hvR_rem)
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_peel_r10_bumpR 0 d0' (rest := restR)
                  have hsw := sweep_D1 1 (encGuardedHalf specL Lne)
                    ((0 : Fin 2) >> encGuardedHalf specR ((.r10, d0') :: restR))
                  have ⟨hd0, hdird⟩ := tm_DR_0 ((([0] : List (Fin 2)) ^ 1) +> encGuardedHalf specL Lne)
                    (encGuardedHalf specR ((.r10, d0') :: restR))
                  have hcfg_eq : evalStackCfg ⟨.mDR, Lne, (.r10, d0' + 1) :: restR⟩ =
                      (encGuardedHalf specL Lne {{3}}> ((([1] : List (Fin 2)) ^ 1) +>
                        ((0 : Fin 2) >> encGuardedHalf specR ((.r10, d0') :: restR)))) := by
                    change (encGuardedHalf specL Lne {{3}}> encGuardedHalf specR ((.r10, d0' + 1) :: restR)) = _
                    rw [encR_cons_r10 (d0' + 1), lb_pow_10_succ, ← encR_cons_r10 d0']; rfl
                  have htm : ((evalStackCfg ⟨.mDR, Lne, (.r10, d0' + 1) :: restR⟩) [target_tm]⊢^{1 + 1}
                      evalStackCfg ⟨.mEL, pushZ 0 Lne, bumpR 0 ((.r10, d0') :: restR)⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{1 + 1} (encGuardedHalf specL (pushZ 0 Lne) <{{4}} encGuardedHalf specR (bumpR 0 ((.r10, d0') :: restR)))
                    rw [encL_pushZ, encR_bumpR]; exact mstep_add hsw hd0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, Lne, (.r10, d0' + 1) :: restR⟩) (1 + 1) Dir.left := by
                    rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdird
                  refine mkStepSound hvalid_out (1 + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                  refine jblu_flip_RL rfl rfl (by omega) hhuL0 hhuR (by omega) (by omega) hpL0 (fun _ => Or.inr ?_)
                  dsimp only [Lne]; have hc : cushR .mDR ((.r10, d0' + 1) :: restR) = 0 := rfl
                  rw [hc, blL_pushZ_cons, blR_bumpR_cons, bl_cons (spec := specR), bl_cons (spec := specR), blR_r10, blR_r10]; omega
          | rw =>
              obtain ⟨rdL2, wrL2, pL2, hhuL2, hrdL2, hwrL2, hpL2⟩ := hu_pushZ 2 Lne
              cases d0 with
              | zero =>
                  injection hst with hs'; rw [← hs']
                  have hvR' := validR_tail hvR
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, pushZ 2 Lne, bumpR 0 (pushR10 0 restR)⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mEL 0 _) (validL_pushZ 2 hvL) (validR_bumpR 0 (validR_pushR10 0 hvR'))
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_rw0_bumpR 0 restR
                  have hsw := sweep_D1 3 (encGuardedHalf specL Lne)
                    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR)
                  have ⟨hd0, hdird⟩ := tm_DR_0 ((([0] : List (Fin 2)) ^ 3) +> encGuardedHalf specL Lne)
                    ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR)
                  have hcfg_eq : evalStackCfg ⟨.mDR, Lne, (.rw, 0) :: restR⟩ =
                      (encGuardedHalf specL Lne {{3}}> ((([1] : List (Fin 2)) ^ 3) +>
                        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR))) := by
                    change (encGuardedHalf specL Lne {{3}}> encGuardedHalf specR ((.rw, 0) :: restR)) = _
                    rw [encR_cons_rw]; rfl
                  have htm : ((evalStackCfg ⟨.mDR, Lne, (.rw, 0) :: restR⟩) [target_tm]⊢^{3 + 1}
                      evalStackCfg ⟨.mEL, pushZ 2 Lne, bumpR 0 (pushR10 0 restR)⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{3 + 1} (encGuardedHalf specL (pushZ 2 Lne) <{{4}} encGuardedHalf specR (bumpR 0 (pushR10 0 restR)))
                    rw [encL_pushZ, encR_bumpR, encR_pushR10]; exact mstep_add hsw hd0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, Lne, (.rw, 0) :: restR⟩) (3 + 1) Dir.left := by
                    rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdird
                  refine mkStepSound hvalid_out (3 + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                  refine jblu_flip_RL rfl rfl (by omega) hhuL2 hhuR (by omega) (by omega) hpL2 (fun _ => Or.inr ?_)
                  dsimp only [Lne]; have hc : cushR .mDR ((.rw, 0) :: restR) = 0 := rfl
                  have hge := blR_bumpR_ge 0 (pushR10 0 restR)
                  rw [blR_pushR10] at hge; rw [hc, blL_pushZ_cons, bl_cons (spec := specR), blR_rw]; omega
              | succ d0' =>
                  injection hst with hs'; rw [← hs']
                  have hvR_rw : validR ((.rw, d0') :: restR) = true := validR_rw_any d0' (d0' + 1) hvR
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, pushZ 2 Lne, bumpR 0 ((.r10, 0) :: (.rw, d0') :: restR)⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mEL 0 _) (validL_pushZ 2 hvL) (validR_bumpR 0 hvR_rw)
                  have hhuR := hu_rw_succ_bumpR 0 d0' restR
                  have hsw := sweep_D1 3 (encGuardedHalf specL Lne)
                    ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d0') :: restR))
                  have ⟨hd0, hdird⟩ := tm_DR_0 ((([0] : List (Fin 2)) ^ 3) +> encGuardedHalf specL Lne)
                    ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d0') :: restR))
                  have hcfg_eq : evalStackCfg ⟨.mDR, Lne, (.rw, d0' + 1) :: restR⟩ =
                      (encGuardedHalf specL Lne {{3}}> ((([1] : List (Fin 2)) ^ 3) +>
                        ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d0') :: restR)))) := by
                    change (encGuardedHalf specL Lne {{3}}> encGuardedHalf specR ((.rw, d0' + 1) :: restR)) = _
                    rw [encR_cons_rw (d0' + 1), lb_pow_rw_succ, ← encR_cons_rw d0']; rfl
                  have htm : ((evalStackCfg ⟨.mDR, Lne, (.rw, d0' + 1) :: restR⟩) [target_tm]⊢^{3 + 1}
                      evalStackCfg ⟨.mEL, pushZ 2 Lne, bumpR 0 ((.r10, 0) :: (.rw, d0') :: restR)⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{3 + 1} (encGuardedHalf specL (pushZ 2 Lne) <{{4}} encGuardedHalf specR (bumpR 0 ((.r10, 0) :: (.rw, d0') :: restR)))
                    rw [encL_pushZ, encR_bumpR, encR_cons_r10]; exact mstep_add hsw hd0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, Lne, (.rw, d0' + 1) :: restR⟩) (3 + 1) Dir.left := by
                    rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdird
                  refine mkStepSound hvalid_out (3 + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                  refine jblu_flip_RL rfl rfl (by omega) hhuL2 hhuR (by omega) (by omega) hpL2 (fun _ => Or.inr ?_)
                  dsimp only [Lne]; have hc : cushR .mDR ((.rw, d0' + 1) :: restR) = 0 := rfl
                  rw [hc, blL_pushZ_cons, blR_bumpR_cons, bl_cons (spec := specR), bl_cons (spec := specR), bl_cons (spec := specR), blR_rw, blR_r10, blR_rw]; omega
          | o =>
              cases restR with
              | nil => nomatch hst
              | cons g rest2 =>
                  rcases g with ⟨t1, d1⟩
                  cases t1 with
                  | o => nomatch hst
                  | r10 =>
                      obtain ⟨rdL1, wrL1, pL1, hhuL1, hrdL1, hwrL1, hpL1⟩ := hu_pushZ (d0 + 1) Lne
                      cases d1 with
                      | zero =>
                          injection hst with hs'; rw [← hs']
                          have hvR2 := validR_tail (validR_tail hvR)
                          have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, pushZ (d0 + 1) Lne, bumpR 0 rest2⟩ = true :=
                            mkValid (rfl) (headR_bumpR .mEL 0 rest2) (validL_pushZ (d0 + 1) hvL) (validR_bumpR 0 hvR2)
                          obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1, _⟩ := hu_bumpR 0 hvR2
                          have hhuR := hu_prepend specR [(.o, d0), (.r10, 0)] hhuR1
                          have hsw := sweep_D1 (d0 + 2) (encGuardedHalf specL Lne) ((0 : Fin 2) >> encGuardedHalf specR rest2)
                          have ⟨hd0, hdird⟩ := tm_DR_0 ((([0] : List (Fin 2)) ^ (d0 + 2)) +> encGuardedHalf specL Lne)
                            (encGuardedHalf specR rest2)
                          have hcfg_eq : evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.r10, 0) :: rest2⟩ =
                              (encGuardedHalf specL Lne {{3}}> ((([1] : List (Fin 2)) ^ (d0 + 2)) +>
                                ((0 : Fin 2) >> encGuardedHalf specR rest2))) := by
                            change (encGuardedHalf specL Lne {{3}}> encGuardedHalf specR ((.o, d0) :: (.r10, 0) :: rest2)) = _
                            rw [encR_cons_o, encR_cons_r10, show d0 + 2 = (d0 + 1) + 1 by omega,
                              list_pow_add [1] (d0 + 1) 1, append_assoc_lb]; rfl
                          have htm : ((evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.r10, 0) :: rest2⟩) [target_tm]⊢^{(d0 + 2) + 1}
                              evalStackCfg ⟨.mEL, pushZ (d0 + 1) Lne, bumpR 0 rest2⟩) := by
                            rw [hcfg_eq]
                            change _ [target_tm]⊢^{(d0 + 2) + 1} (encGuardedHalf specL (pushZ (d0 + 1) Lne) <{{4}} encGuardedHalf specR (bumpR 0 rest2))
                            rw [encL_pushZ, encR_bumpR]; exact mstep_add hsw hd0
                          have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.r10, 0) :: rest2⟩) ((d0 + 2) + 1) Dir.left := by
                            rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdird
                          refine mkStepSound hvalid_out ((d0 + 2) + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                          have hrd_tot : rdL1 + (guardedStackBitLen specR [(.o, d0), (.r10, 0)] + rdR1) ≤ ((d0 + 2) + 1) + 16 := by
                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, blR_r10]; omega
                          refine jblu_flip_RL rfl rfl (by omega) hhuL1 hhuR hrd_tot (by omega) hpL1 (fun _ => Or.inr ?_)
                          dsimp only [Lne]; have hc : cushR .mDR ((.o, d0) :: (.r10, 0) :: rest2) = 0 := rfl
                          have hge := blR_bumpR_ge 0 rest2
                          rw [hc, blL_pushZ_cons, bl_cons (spec := specR), bl_cons (spec := specR), blR_o, blR_r10]; omega
                      | succ d1' =>
                          injection hst with hs'; rw [← hs']
                          have hvR_rem : validR ((.r10, d1') :: rest2) = true :=
                            validR_r10_any d1' (d1' + 1) (validR_tail hvR)
                          have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, pushZ (d0 + 1) Lne, bumpR 0 ((.r10, d1') :: rest2)⟩ = true :=
                            mkValid (rfl) (headR_bumpR .mEL 0 _) (validL_pushZ (d0 + 1) hvL) (validR_bumpR 0 hvR_rem)
                          obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1⟩ := hu_peel_r10_bumpR 0 d1' (rest := rest2)
                          have hhuR := hu_prepend specR [(.o, d0)] hhuR1
                          have hsw := sweep_D1 (d0 + 2) (encGuardedHalf specL Lne)
                            ((0 : Fin 2) >> encGuardedHalf specR ((.r10, d1') :: rest2))
                          have ⟨hd0, hdird⟩ := tm_DR_0 ((([0] : List (Fin 2)) ^ (d0 + 2)) +> encGuardedHalf specL Lne)
                            (encGuardedHalf specR ((.r10, d1') :: rest2))
                          have hcfg_eq : evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.r10, d1' + 1) :: rest2⟩ =
                              (encGuardedHalf specL Lne {{3}}> ((([1] : List (Fin 2)) ^ (d0 + 2)) +>
                                ((0 : Fin 2) >> encGuardedHalf specR ((.r10, d1') :: rest2)))) := by
                            change (encGuardedHalf specL Lne {{3}}> encGuardedHalf specR ((.o, d0) :: (.r10, d1' + 1) :: rest2)) = _
                            rw [encR_cons_o, encR_cons_r10 (d1' + 1), lb_pow_10_succ, ← encR_cons_r10 d1',
                              show d0 + 2 = (d0 + 1) + 1 by omega, list_pow_add [1] (d0 + 1) 1, append_assoc_lb]; rfl
                          have htm : ((evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.r10, d1' + 1) :: rest2⟩) [target_tm]⊢^{(d0 + 2) + 1}
                              evalStackCfg ⟨.mEL, pushZ (d0 + 1) Lne, bumpR 0 ((.r10, d1') :: rest2)⟩) := by
                            rw [hcfg_eq]
                            change _ [target_tm]⊢^{(d0 + 2) + 1} (encGuardedHalf specL (pushZ (d0 + 1) Lne) <{{4}} encGuardedHalf specR (bumpR 0 ((.r10, d1') :: rest2)))
                            rw [encL_pushZ, encR_bumpR]; exact mstep_add hsw hd0
                          have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.r10, d1' + 1) :: rest2⟩) ((d0 + 2) + 1) Dir.left := by
                            rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdird
                          refine mkStepSound hvalid_out ((d0 + 2) + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                          have hrd_tot : rdL1 + (guardedStackBitLen specR [(.o, d0)] + rdR1) ≤ ((d0 + 2) + 1) + 16 := by
                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o]; omega
                          refine jblu_flip_RL rfl rfl (by omega) hhuL1 hhuR hrd_tot (by omega) hpL1 (fun _ => Or.inr ?_)
                          dsimp only [Lne]; have hc : cushR .mDR ((.o, d0) :: (.r10, d1' + 1) :: rest2) = 0 := rfl
                          rw [hc, blL_pushZ_cons, blR_bumpR_cons, bl_cons (spec := specR), bl_cons (spec := specR), bl_cons (spec := specR), blR_o, blR_r10, blR_r10]; omega
                  | rw =>
                      obtain ⟨rdL3, wrL3, pL3, hhuL3, hrdL3, hwrL3, hpL3⟩ := hu_pushZ (d0 + 3) Lne
                      cases d1 with
                      | zero =>
                          injection hst with hs'; rw [← hs']
                          have hvR2 := validR_tail (validR_tail hvR)
                          have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, pushZ (d0 + 3) Lne, bumpR 0 (pushR10 0 rest2)⟩ = true :=
                            mkValid (rfl) (headR_bumpR .mEL 0 _) (validL_pushZ (d0 + 3) hvL) (validR_bumpR 0 (validR_pushR10 0 hvR2))
                          obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1⟩ := hu_rw0_bumpR 0 rest2
                          have hhuR := hu_prepend specR [(.o, d0)] hhuR1
                          have hsw := sweep_D1 (d0 + 4) (encGuardedHalf specL Lne)
                            ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)
                          have ⟨hd0, hdird⟩ := tm_DR_0 ((([0] : List (Fin 2)) ^ (d0 + 4)) +> encGuardedHalf specL Lne)
                            ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)
                          have hcfg_eq : evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.rw, 0) :: rest2⟩ =
                              (encGuardedHalf specL Lne {{3}}> ((([1] : List (Fin 2)) ^ (d0 + 4)) +>
                                ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2))) := by
                            change (encGuardedHalf specL Lne {{3}}> encGuardedHalf specR ((.o, d0) :: (.rw, 0) :: rest2)) = _
                            rw [encR_cons_o, encR_cons_rw, show d0 + 4 = (d0 + 1) + 3 by omega,
                              list_pow_add [1] (d0 + 1) 3, append_assoc_lb]; rfl
                          have htm : ((evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.rw, 0) :: rest2⟩) [target_tm]⊢^{(d0 + 4) + 1}
                              evalStackCfg ⟨.mEL, pushZ (d0 + 3) Lne, bumpR 0 (pushR10 0 rest2)⟩) := by
                            rw [hcfg_eq]
                            change _ [target_tm]⊢^{(d0 + 4) + 1} (encGuardedHalf specL (pushZ (d0 + 3) Lne) <{{4}} encGuardedHalf specR (bumpR 0 (pushR10 0 rest2)))
                            rw [encL_pushZ, encR_bumpR, encR_pushR10]; exact mstep_add hsw hd0
                          have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.rw, 0) :: rest2⟩) ((d0 + 4) + 1) Dir.left := by
                            rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdird
                          refine mkStepSound hvalid_out ((d0 + 4) + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                          have hrd_tot : rdL3 + (guardedStackBitLen specR [(.o, d0)] + rdR1) ≤ ((d0 + 4) + 1) + 16 := by
                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o]; omega
                          refine jblu_flip_RL rfl rfl (by omega) hhuL3 hhuR hrd_tot (by omega) hpL3 (fun _ => Or.inr ?_)
                          dsimp only [Lne]; have hc : cushR .mDR ((.o, d0) :: (.rw, 0) :: rest2) = 0 := rfl
                          have hge := blR_bumpR_ge 0 (pushR10 0 rest2)
                          rw [blR_pushR10] at hge; rw [hc, blL_pushZ_cons, bl_cons (spec := specR), bl_cons (spec := specR), blR_o, blR_rw]; omega
                      | succ d1' =>
                          injection hst with hs'; rw [← hs']
                          have hvR_rw : validR ((.rw, d1') :: rest2) = true :=
                            validR_rw_any d1' (d1' + 1) (validR_tail hvR)
                          have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, pushZ (d0 + 3) Lne, bumpR 0 ((.r10, 0) :: (.rw, d1') :: rest2)⟩ = true :=
                            mkValid (rfl) (headR_bumpR .mEL 0 _) (validL_pushZ (d0 + 3) hvL) (validR_bumpR 0 hvR_rw)
                          have hhuR := hu_prepend specR [(.o, d0)] (hu_rw_succ_bumpR 0 d1' rest2)
                          have hsw := sweep_D1 (d0 + 4) (encGuardedHalf specL Lne)
                            ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d1') :: rest2))
                          have ⟨hd0, hdird⟩ := tm_DR_0 ((([0] : List (Fin 2)) ^ (d0 + 4)) +> encGuardedHalf specL Lne)
                            ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d1') :: rest2))
                          have hcfg_eq : evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.rw, d1' + 1) :: rest2⟩ =
                              (encGuardedHalf specL Lne {{3}}> ((([1] : List (Fin 2)) ^ (d0 + 4)) +>
                                ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, d1') :: rest2)))) := by
                            change (encGuardedHalf specL Lne {{3}}> encGuardedHalf specR ((.o, d0) :: (.rw, d1' + 1) :: rest2)) = _
                            rw [encR_cons_o, encR_cons_rw (d1' + 1), lb_pow_rw_succ, ← encR_cons_rw d1',
                              show d0 + 4 = (d0 + 1) + 3 by omega, list_pow_add [1] (d0 + 1) 3, append_assoc_lb]; rfl
                          have htm : ((evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.rw, d1' + 1) :: rest2⟩) [target_tm]⊢^{(d0 + 4) + 1}
                              evalStackCfg ⟨.mEL, pushZ (d0 + 3) Lne, bumpR 0 ((.r10, 0) :: (.rw, d1') :: rest2)⟩) := by
                            rw [hcfg_eq]
                            change _ [target_tm]⊢^{(d0 + 4) + 1} (encGuardedHalf specL (pushZ (d0 + 3) Lne) <{{4}} encGuardedHalf specR (bumpR 0 ((.r10, 0) :: (.rw, d1') :: rest2)))
                            rw [encL_pushZ, encR_bumpR, encR_cons_r10]; exact mstep_add hsw hd0
                          have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mDR, Lne, (.o, d0) :: (.rw, d1' + 1) :: rest2⟩) ((d0 + 4) + 1) Dir.left := by
                            rw [hcfg_eq]; exact gsDir_add (by omega) hsw hdird
                          refine mkStepSound hvalid_out ((d0 + 4) + 1) ?_ (fun _ _ => hdir) (fun h => by nomatch h) (htm)
                          have hrd_tot : rdL3 + (guardedStackBitLen specR [(.o, d0)] + 6) ≤ ((d0 + 4) + 1) + 16 := by
                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o]; omega
                          refine jblu_flip_RL rfl rfl (by omega) hhuL3 hhuR hrd_tot (by omega) hpL3 (fun _ => Or.inr ?_)
                          dsimp only [Lne]; have hc : cushR .mDR ((.o, d0) :: (.rw, d1' + 1) :: rest2) = 0 := rfl
                          rw [hc, blL_pushZ_cons, blR_bumpR_cons, bl_cons (spec := specR), bl_cons (spec := specR), bl_cons (spec := specR), bl_cons (spec := specR), blR_o, blR_rw, blR_r10, blR_rw]; omega

-- ============================================================================
-- Per-mode soundness 4: `stepEL` (`mEL`)
-- ============================================================================

private lemma step_sound_mEL {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec ⟨.mEL, L, R⟩ = true)
    (hst : stepEL L R = some s') :
    StepSoundProp ⟨.mEL, L, R⟩ s' := by
  have ⟨_, hhdR, hvL, hvR⟩ := (evalValid_iff _).mp hv
  dsimp only at hhdR hvL hvR
  have hneR : R ≠ [] := ne_nil_of_headR (Or.inr (Or.inr (Or.inr rfl))) hhdR
  cases L with
  | nil =>
      injection hst with hs'; rw [← hs']
      have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, [(.o, 0)], bumpR 3 R⟩ = true :=
        mkValid (rfl) (headR_bumpR .mBR1 3 R) (rfl) (validR_bumpR 3 hvR)
      obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 3 hvR
      have hhuL : HalfUpdate specL [] [(.o, 0)] 0 1 false :=
        Or.inl ⟨[], [(.o, 0)], [], rfl, rfl, rfl, rfl, rfl⟩
      have ⟨htm0, hdir0⟩ := tm_EL_nil (encGuardedHalf specR R)
      have htm : ((evalStackCfg ⟨.mEL, [], R⟩) [target_tm]⊢^{5} evalStackCfg ⟨.mBR1, [(.o, 0)], bumpR 3 R⟩) := by
        change (default <{{4}} encGuardedHalf specR R) [target_tm]⊢^{5}
          (encGuardedHalf specL [(.o, 0)] {{1}}> encGuardedHalf specR (bumpR 3 R))
        rw [encL_cons_o, encL_nil, encR_bumpR]; exact htm0
      refine mkStepSound hvalid_out (5) ?_ (fun h => by nomatch h) (fun _ _ => hdir0) (htm)
      refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
        (fun h => by nomatch h) (fun _ => ?_)
      dsimp only; have hge := blR_bumpR_ge 3 R; omega
  | cons f restL =>
      rcases f with ⟨t0, d0⟩
      cases t0 with
      | o => nomatch hst
      | w =>
          obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
          cases d0 with
          | zero =>
              injection hst with hs'; rw [← hs']
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, pushO 4 restL, bumpR 0 R⟩ = true :=
                mkValid (headL_pushO .mBR1 4 restL) (headR_bumpR .mBR1 0 R) (validL_pushO 4 (validL_tail hvL)) (validR_bumpR 0 hvR)
              have hhuL := hu_prepend specL [(.w, 0)] (hu_pushO 4 restL)
              have ⟨htm0, hdir0⟩ := tm_EL_01 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restL)
                (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mEL, (.w, 0) :: restL, R⟩ =
                  (((0 : Fin 2) >> (1 : Fin 2) >> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL restL)) <{{4}}
                    encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.w, 0) :: restL) <{{4}} encGuardedHalf specR R) = _
                rw [encL_cons_w]; rfl
              have htm : ((evalStackCfg ⟨.mEL, (.w, 0) :: restL, R⟩) [target_tm]⊢^{2}
                  evalStackCfg ⟨.mBR1, pushO 4 restL, bumpR 0 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{2} (encGuardedHalf specL (pushO 4 restL) {{1}}> encGuardedHalf specR (bumpR 0 R))
                rw [encL_pushO, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, (.w, 0) :: restL, R⟩) 2 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              have hb : guardedStackBitLen specL [(.w, 0)] + 0 = 6 := rfl
              rw [hb] at hhuL
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun h => by nomatch h) (fun _ => ?_)
              dsimp only; have hge := blR_bumpR_ge 0 R; omega
          | succ d0' =>
              injection hst with hs'; rw [← hs']
              have hvw : validL ((.w, d0') :: restL) = true := validL_w_any d0' (d0' + 1) hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, (.o, 4) :: (.w, d0') :: restL, bumpR 0 R⟩ = true :=
                mkValid (rfl) (headR_bumpR .mBR1 0 R) (hvw) (validR_bumpR 0 hvR)
              have hhuL : HalfUpdate specL ((.w, d0' + 1) :: restL) ((.o, 4) :: (.w, d0') :: restL) 6 5 (decide (2 ≤ d0' + 1)) := by
                refine Or.inr ⟨[], [(.o, 4)], .w, d0' + 1, d0', restL, rfl, rfl, by decide, ?_, ?_, ?_⟩
                · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
                · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
                · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
              have ⟨htm0, hdir0⟩ := tm_EL_01 ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.w, d0') :: restL))
                (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mEL, (.w, d0' + 1) :: restL, R⟩ =
                  (((0 : Fin 2) >> (1 : Fin 2) >> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL ((.w, d0') :: restL))) <{{4}}
                    encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.w, d0' + 1) :: restL) <{{4}} encGuardedHalf specR R) = _
                rw [encL_cons_w (d0' + 1), lb_pow_w_succ, ← encL_cons_w d0']
              have htm : ((evalStackCfg ⟨.mEL, (.w, d0' + 1) :: restL, R⟩) [target_tm]⊢^{2}
                  evalStackCfg ⟨.mBR1, (.o, 4) :: (.w, d0') :: restL, bumpR 0 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{2} (encGuardedHalf specL ((.o, 4) :: (.w, d0') :: restL) {{1}}> encGuardedHalf specR (bumpR 0 R))
                rw [encL_cons_o, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, (.w, d0' + 1) :: restL, R⟩) 2 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun _ => Or.inr ?_) (fun _ => ?_)
              · dsimp only
                have hge := blR_bumpR_ge 0 R
                rw [bl_cons, bl_cons, bl_cons, blL_w, blL_o, blL_w]; omega
              · dsimp only; have hge := blR_bumpR_ge 0 R; omega
      | z =>
          match d0 with
          | 0 =>
              cases restL with
              | nil => nomatch hst
              | cons g rest2 =>
                  injection hst with hs'; rw [← hs']
                  obtain ⟨a, r3, hg_eq, hvo⟩ := validL_cons_z_inv hvL
                  injection hg_eq with hg hr3; subst hg; subst hr3
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, (.o, a) :: rest2, bumpR 0 R⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mBR1 0 R) (hvo) (validR_bumpR 0 hvR)
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
                  have hhuL := hu_pop_head specL (.z, 0) ((.o, a) :: rest2)
                  have ⟨htm0, hdir0⟩ := tm_EL_01 ((([1] : List (Fin 2)) ^ a) +> encGuardedHalf specL rest2)
                    (encGuardedHalf specR R)
                  have hcfg_eq : evalStackCfg ⟨.mEL, (.z, 0) :: (.o, a) :: rest2, R⟩ =
                      (((0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ a) +> encGuardedHalf specL rest2)) <{{4}}
                        encGuardedHalf specR R) := by
                    change (encGuardedHalf specL ((.z, 0) :: (.o, a) :: rest2) <{{4}} encGuardedHalf specR R) = _
                    rw [encL_cons_z, encL_cons_o, lb_pow_1_succ]; rfl
                  have htm : ((evalStackCfg ⟨.mEL, (.z, 0) :: (.o, a) :: rest2, R⟩) [target_tm]⊢^{2}
                      evalStackCfg ⟨.mBR1, (.o, a) :: rest2, bumpR 0 R⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{2} (encGuardedHalf specL ((.o, a) :: rest2) {{1}}> encGuardedHalf specR (bumpR 0 R))
                    rw [encL_cons_o, lb_pow_1_succ, encR_bumpR]; exact htm0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, (.z, 0) :: (.o, a) :: rest2, R⟩) 2 Dir.right := by
                    rw [hcfg_eq]; exact hdir0
                  refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                  refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR
                    (by simp only [blL_z] at hhuL ⊢; omega) (by omega)
                    (fun h => by nomatch h) (fun _ => ?_)
                  dsimp only; have hge := blR_bumpR_ge 0 R; omega
          | 1 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mCL, restL, bumpR 1 R⟩ = true :=
                mkValid (rfl) (headR_bumpR .mCL 1 R) (hvL') (validR_bumpR 1 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 1 hvR
              have hhuL := hu_pop_head specL (.z, 1) restL
              have htm0 := tm_EL_00 (encGuardedHalf specL restL) (encGuardedHalf specR R)
              have htm : ((evalStackCfg ⟨.mEL, (.z, 1) :: restL, R⟩) [target_tm]⊢^{2}
                  evalStackCfg ⟨.mCL, restL, bumpR 1 R⟩) := by
                change (encGuardedHalf specL ((.z, 1) :: restL) <{{4}} encGuardedHalf specR R) [target_tm]⊢^{2}
                  (encGuardedHalf specL restL <{{2}} encGuardedHalf specR (bumpR 1 R))
                rw [encL_cons_z, encR_bumpR]; exact htm0
              refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (htm)
              have hge := blR_bumpR_ge 1 R
              exact jblu_same_L rfl rfl (by omega) hhuL hhuR
                (by simp only [blL_z] at hhuL ⊢; omega) (by omega)
                (by dsimp only; omega) (fun _ => by dsimp only; omega)
          | 2 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mFL, restL, bumpR 2 R⟩ = true :=
                mkValid (rfl) (headR_bumpR .mFL 2 R) (hvL') (validR_bumpR 2 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 2 hvR
              have hhuL := hu_pop_head specL (.z, 2) restL
              have htm0 := tm_EL_000 (encGuardedHalf specL restL) (encGuardedHalf specR R)
              have htm : ((evalStackCfg ⟨.mEL, (.z, 2) :: restL, R⟩) [target_tm]⊢^{3}
                  evalStackCfg ⟨.mFL, restL, bumpR 2 R⟩) := by
                change (encGuardedHalf specL ((.z, 2) :: restL) <{{4}} encGuardedHalf specR R) [target_tm]⊢^{3}
                  (encGuardedHalf specL restL <{{5}} encGuardedHalf specR (bumpR 2 R))
                rw [encL_cons_z, encR_bumpR]; exact htm0
              refine mkStepSound hvalid_out (3) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (htm)
              have hge := blR_bumpR_ge 2 R
              exact jblu_same_L rfl rfl (by omega) hhuL hhuR
                (by simp only [blL_z] at hhuL ⊢; omega) (by omega)
                (by dsimp only; omega) (fun _ => by dsimp only; omega)
          | 3 =>
              cases restL with
              | nil => nomatch hst
              | cons g rest2 =>
                  rcases g with ⟨tg, a⟩
                  cases tg with
                  | z => nomatch hst
                  | w => nomatch hst
                  | o =>
                      injection hst with hs'; rw [← hs']
                      have hvo := validL_tail hvL
                      have hv_r2 := validL_tail hvo
                      have hno_r2 := validL_cons_o_notHeadO hvo
                      obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_bumpR_sweepRMid (a / 2) 4 hneR hvR
                      have ⟨_, _, _, hblRm, _⟩ := sweepRMid_props (a / 2) (validR_bumpR 4 hvR) (fun _ => bumpR_ne_nil 4 R)
                      have hge4 := blR_bumpR_ge 4 R
                      have htm_pre : ((evalStackCfg ⟨.mEL, [(.z, 3), (.o, a)] ++ rest2, R⟩) [target_tm]⊢^{5}
                          ((((([1] : List (Fin 2)) ^ a) +> encGuardedHalf specL rest2) <{{5}} encGuardedHalf specR (bumpR 4 R)))) := by
                        change (encGuardedHalf specL ((.z, 3) :: (.o, a) :: rest2) <{{4}} encGuardedHalf specR R) [target_tm]⊢^{5} _
                        rw [encL_cons_z, encL_cons_o, lb_pow_1_succ, encR_bumpR]
                        exact tm_EL_00001 ((([1] : List (Fin 2)) ^ a) +> encGuardedHalf specL rest2) (encGuardedHalf specR R)
                      exact sweepOnesFL_u_sound (u := [(.z, 3), (.o, a)]) rfl (fun _ => by omega)
                        hv_r2 hno_r2 (validR_bumpR 4 hvR) (fun _ => bumpR_ne_nil 4 R) hhuR
                        (fun _ => by rw [hblRm]; omega) (by rw [hblRm]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, blL_o]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, blL_o]; omega)
                        (by omega) htm_pre
          | 4 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, pushO 0 restL, bumpR 3 R⟩ = true :=
                mkValid (headL_pushO .mBR1 0 restL) (headR_bumpR .mBR1 3 R) (validL_pushO 0 hvL') (validR_bumpR 3 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 3 hvR
              have hhuL := hu_z_to_o 4 hvL
              have ⟨htm0, hdir0⟩ := tm_EL_00000 (encGuardedHalf specL restL) (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mEL, (.z, 4) :: restL, R⟩ =
                  (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL restL) <{{4}}
                    encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.z, 4) :: restL) <{{4}} encGuardedHalf specR R) = _
                rw [encL_cons_z]; rfl
              have htm : ((evalStackCfg ⟨.mEL, (.z, 4) :: restL, R⟩) [target_tm]⊢^{5}
                  evalStackCfg ⟨.mBR1, pushO 0 restL, bumpR 3 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{5} (encGuardedHalf specL (pushO 0 restL) {{1}}> encGuardedHalf specR (bumpR 3 R))
                rw [encL_pushO, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, (.z, 4) :: restL, R⟩) 5 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (5) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun h => by nomatch h) (fun _ => ?_)
              dsimp only; have hge := blR_bumpR_ge 3 R; omega
          | d0' + 5 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, pushO 0 (pushZ d0' restL), bumpR 3 R⟩ = true :=
                mkValid (headL_pushO .mBR1 0 _) (headR_bumpR .mBR1 3 R) (validL_pushO 0 (validL_pushZ d0' hvL')) (validR_bumpR 3 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 3 hvR
              have hhv4 : validL ((.z, 4 + d0' + 1) :: restL) = true := by
                rw [show 4 + d0' + 1 = d0' + 5 by omega]; exact hvL
              obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := hu_z_to_o_pushZ 4 d0' hhv4
              rw [show 4 + d0' + 1 = d0' + 5 by omega] at hhuL
              have ⟨htm0, hdir0⟩ := tm_EL_00000 (encGuardedHalf specL (pushZ d0' restL)) (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mEL, (.z, d0' + 5) :: restL, R⟩ =
                  (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (pushZ d0' restL)) <{{4}}
                    encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.z, d0' + 5) :: restL) <{{4}} encGuardedHalf specR R) = _
                rw [encL_cons_z, encL_pushZ, show d0' + 5 + 1 = 5 + (d0' + 1) by omega,
                  list_pow_add [0] 5 (d0' + 1), append_assoc_lb]; rfl
              have htm : ((evalStackCfg ⟨.mEL, (.z, d0' + 5) :: restL, R⟩) [target_tm]⊢^{5}
                  evalStackCfg ⟨.mBR1, pushO 0 (pushZ d0' restL), bumpR 3 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{5} (encGuardedHalf specL (pushO 0 (pushZ d0' restL)) {{1}}> encGuardedHalf specR (bumpR 3 R))
                rw [encL_pushO, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, (.z, d0' + 5) :: restL, R⟩) 5 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (5) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun _ => Or.inr ?_) (fun _ => ?_)
              · obtain ⟨a, r3, rfl, _⟩ := validL_cons_z_inv hvL
                dsimp only
                have hge := blR_bumpR_ge 3 R
                rw [blL_pushO, blL_pushZ_cons, bl_cons, blL_z]; omega
              · dsimp only; have hge := blR_bumpR_ge 3 R; omega

-- ============================================================================
-- Section 5d: Modes `mFL` & `mCL`, Master Step/Halt Soundness, & Unbounded Sweep
-- ============================================================================

private lemma pushRW_pushRW (d1 d2 : ℕ) (R : List (TokR × ℕ)) :
    pushRW d2 (pushRW d1 R) = pushRW (d1 + d2 + 1) R := by
  cases R with
  | nil => rfl
  | cons fr rr =>
      rcases fr with ⟨tr, dr⟩
      cases tr with
      | rw =>
          change (.rw, (dr + d1 + 1) + d2 + 1) :: rr = (.rw, dr + (d1 + d2 + 1) + 1) :: rr
          congr 1; congr 1; omega
      | o => rfl
      | r10 => rfl

private def mFLMidR (d0 : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match d0 with
  | 0 => bumpR 1 R
  | d0' + 1 => pushRW d0' (bumpR 1 R)

private def mFLOutR (d0 : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushR10 1 (mFLMidR d0 R)

private lemma mFL_w_R_props (d0 : ℕ) {R : List (TokR × ℕ)}
    (hne : R ≠ []) (hvR : validR R = true) :
    validR (mFLOutR d0 R) = true ∧
    headR .mFL (mFLOutR d0 R) = true ∧
    encGuardedHalf specR (mFLOutR d0 R) =
      (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ (d0 + 1)) +> encGuardedHalf specR R ∧
    guardedStackBitLen specR R < guardedStackBitLen specR (mFLOutR d0 R) ∧
    ∃ rdR wrR pR, HalfUpdate specR R (mFLOutR d0 R) rdR wrR pR ∧
      rdR ≤ 5 ∧ wrR ≤ 6 * d0 + 17 := by
  have hv_mid : validR (mFLMidR d0 R) = true := by
    cases d0 with
    | zero => exact validR_bumpR 1 hvR
    | succ d0' => exact validR_pushRW d0' (validR_bumpR 1 hvR)
  have hno_mid : notHeadR10 (mFLMidR d0 R) := by
    cases d0 with
    | zero =>
        cases R with
        | nil => exact False.elim (hne rfl)
        | cons f r => exact notHeadR10_bumpR_cons 1 f r
    | succ d0' => exact notHeadR10_pushRW d0' (bumpR 1 R)
  have henc : encGuardedHalf specR (mFLOutR d0 R) =
      (([1, 0, 1, 0, 1, 1] : List (Fin 2)) ^ (d0 + 1)) +> encGuardedHalf specR R := by
    rw [pow_101011_split d0]
    dsimp only [mFLOutR]
    rw [encR_pushR10]
    cases d0 with
    | zero => dsimp only [mFLMidR]; rw [encR_bumpR]; rfl
    | succ d0' => dsimp only [mFLMidR]; rw [encR_pushRW, encR_bumpR]; rfl
  have hbl_lt : guardedStackBitLen specR R < guardedStackBitLen specR (mFLOutR d0 R) := by
    dsimp only [mFLOutR]
    rw [blR_pushR10]
    have hge := blR_bumpR_ge 1 R
    cases d0 with
    | zero => dsimp only [mFLMidR]; omega
    | succ d0' => dsimp only [mFLMidR]; rw [blR_pushRW]; omega
  refine ⟨validR_pushR10 1 hv_mid, headR_pushR10 .mFL 1 _, henc, hbl_lt, ?_⟩
  have hout_eq : mFLOutR d0 R = [(.r10, 1)] ++ mFLMidR d0 R := pushR10_of_notHeadR10 1 hno_mid
  rw [hout_eq]
  have hmid_hu : ∃ rd1 wr1 p1, HalfUpdate specR R (mFLMidR d0 R) rd1 wr1 p1 ∧
      rd1 ≤ 5 ∧ wr1 ≤ 6 * d0 + 13 := by
    obtain ⟨rd0, wr0, p0, hhu0, hrd0, hwr0, _⟩ := hu_bumpR 1 hvR
    cases d0 with
    | zero => exact ⟨rd0, wr0, p0, hhu0, hrd0, by omega⟩
    | succ d0' =>
        dsimp only [mFLMidR]
        cases R with
        | nil => exact False.elim (hne rfl)
        | cons f rest =>
            -- Check whether `f = (.r10, e + 1)`; in all other cases `bumpR 1 (f :: rest)` starts with `.o`!
            rcases f with ⟨tf, df⟩
            cases tf with
            | rw =>
                have h1 := hu_prepend_out specR [(.rw, d0')] hhu0
                have hb : guardedStackBitLen specR [(.rw, d0')] + wr0 = 6 * (d0' + 1) + wr0 := by
                  simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_rw]; omega
                rw [hb] at h1
                exact ⟨rd0, 6 * (d0' + 1) + wr0, p0, h1, hrd0, by omega⟩
            | o =>
                have hhd_o : ∃ m tl, bumpR 1 ((.o, df) :: rest) = (.o, m) :: tl := by
                  cases rest with
                  | nil => exact ⟨df + 2, [], rfl⟩
                  | cons g rest2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | o => exact ⟨df + 2, (.o, dg) :: rest2, rfl⟩
                      | rw => exact ⟨df + 2, (.rw, dg) :: rest2, rfl⟩
                      | r10 =>
                          cases dg with
                          | zero => exact ⟨df + 2, (.r10, 0) :: rest2, rfl⟩
                          | succ e =>
                              rw [bumpR_o_r10_succ]
                              exact ⟨df, tailRW e rest2, rfl⟩
                rcases hhd_o with ⟨m, tl, hbm⟩
                have hprw : pushRW d0' (bumpR 1 ((.o, df) :: rest)) =
                    [(.rw, d0')] ++ bumpR 1 ((.o, df) :: rest) := by
                  rw [hbm]; rfl
                rw [hprw]
                have h1 := hu_prepend_out specR [(.rw, d0')] hhu0
                have hb : guardedStackBitLen specR [(.rw, d0')] + wr0 = 6 * (d0' + 1) + wr0 := by
                  simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_rw]; omega
                rw [hb] at h1
                exact ⟨rd0, 6 * (d0' + 1) + wr0, p0, h1, hrd0, by omega⟩
            | r10 =>
                cases df with
                | zero =>
                    have h1 := hu_prepend_out specR [(.rw, d0')] hhu0
                    have hb : guardedStackBitLen specR [(.rw, d0')] + wr0 = 6 * (d0' + 1) + wr0 := by
                      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_rw]; omega
                    rw [hb] at h1
                    exact ⟨rd0, 6 * (d0' + 1) + wr0, p0, h1, hrd0, by omega⟩
                | succ e =>
                    rw [bumpR_r10_succ_succ]
                    dsimp only
                    cases e with
                    | zero =>
                        dsimp only [tailRW]
                        have hmerge : pushRW d0' (pushRW 0 rest) = pushRW (d0' + 1) rest := by
                          rw [pushRW_pushRW 0 d0' rest, Nat.zero_add]
                        rw [hmerge]
                        have h1 := hu_prepend specR [(.r10, 1)] (hu_pushRW (d0' + 1) rest)
                        have hb : guardedStackBitLen specR [(.r10, 1)] + 0 = 4 := rfl
                        rw [hb] at h1
                        exact ⟨4, 6 * (d0' + 2), false, h1, by omega, by omega⟩
                    | succ e' =>
                        dsimp only [tailRW]
                        have hmerge : pushRW d0' ((.rw, 0) :: (.r10, e') :: rest) =
                            (.rw, d0' + 1) :: (.r10, e') :: rest := by
                          change (.rw, 0 + d0' + 1) :: (.r10, e') :: rest = _
                          rw [Nat.zero_add]
                        rw [hmerge]
                        refine ⟨4, 6 * (d0' + 2), true,
                          Or.inr ⟨[], [(.rw, d0' + 1)], .r10, e' + 2, e', rest,
                            rfl, rfl, by decide, ?_, ?_, ?_⟩,
                          by omega, by omega⟩
                        · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specR, List.length]; omega
                        · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR, List.length]; omega
                        · exact (decide_eq_true ⟨by omega, by omega⟩).symm
  obtain ⟨rd1, wr1, p1, hhu1, hrd1, hwr1⟩ := hmid_hu
  have htot := hu_prepend_out specR [(.r10, 1)] hhu1
  have hb : guardedStackBitLen specR [(.r10, 1)] + wr1 = 4 + wr1 := rfl
  rw [hb] at htot
  exact ⟨rd1, 4 + wr1, p1, htot, hrd1, by omega⟩

private lemma step_sound_mFL {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec ⟨.mFL, L, R⟩ = true)
    (hst : stepStack ⟨.mFL, L, R⟩ = some s') :
    StepSoundProp ⟨.mFL, L, R⟩ s' := by
  have ⟨_, hhdR, hvL, hvR⟩ := (evalValid_iff _).mp hv
  dsimp only at hhdR hvL hvR
  have hneR : R ≠ [] := ne_nil_of_headR (Or.inr (Or.inl rfl)) hhdR
  unfold stepStack at hst; dsimp only at hst
  cases L with
  | nil =>
      injection hst with hs'; rw [← hs']
      have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, [(.o, 0)], bumpR 0 R⟩ = true :=
        mkValid (rfl) (headR_bumpR .mBR1 0 R) (rfl) (validR_bumpR 0 hvR)
      obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
      have hhuL : HalfUpdate specL [] [(.o, 0)] 0 1 false :=
        Or.inl ⟨[], [(.o, 0)], [], rfl, rfl, rfl, rfl, rfl⟩
      have ⟨htm0, hdir0⟩ := tm_FL_nil (encGuardedHalf specR R)
      have htm : ((evalStackCfg ⟨.mFL, [], R⟩) [target_tm]⊢^{2}
          evalStackCfg ⟨.mBR1, [(.o, 0)], bumpR 0 R⟩) := by
        change (default <{{5}} encGuardedHalf specR R) [target_tm]⊢^{2}
          (encGuardedHalf specL [(.o, 0)] {{1}}> encGuardedHalf specR (bumpR 0 R))
        rw [encL_cons_o, encL_nil, encR_bumpR]; exact htm0
      refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ _ => hdir0) (htm)
      refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
        (fun h => by nomatch h) (fun _ => ?_)
      dsimp only; have hge := blR_bumpR_ge 0 R; omega
  | cons f restL =>
      rcases f with ⟨t0, d0⟩
      cases t0 with
      | w =>
          have hs'_eq : s' = ⟨.mFL, restL, mFLOutR d0 R⟩ := by
            injection hst with h; exact h.symm
          rw [hs'_eq]
          have hvL' := validL_tail hvL
          have ⟨hvR_out, hhdR_out, hencR_out, hblR_lt, ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩⟩ :=
            mFL_w_R_props d0 hneR hvR
          have hvalid_out : evalOneSidedValid guardSpec ⟨.mFL, restL, mFLOutR d0 R⟩ = true :=
            mkValid (rfl) (hhdR_out) (hvL') (hvR_out)
          have hhuL : HalfUpdate specL ((.w, d0) :: restL) restL (6 * (d0 + 1)) 0 false := by
            have h := hu_pop_head specL (.w, d0) restL; rw [blL_w] at h; exact h
          have htm : ((evalStackCfg ⟨.mFL, (.w, d0) :: restL, R⟩) [target_tm]⊢^{6 * (d0 + 1)}
              evalStackCfg ⟨.mFL, restL, mFLOutR d0 R⟩) := by
            change (encGuardedHalf specL ((.w, d0) :: restL) <{{5}} encGuardedHalf specR R)
              [target_tm]⊢^{6 * (d0 + 1)}
              (encGuardedHalf specL restL <{{5}} encGuardedHalf specR (mFLOutR d0 R))
            rw [encL_cons_w, hencR_out]
            exact sweep_FL_w_raw (d0 + 1) (encGuardedHalf specL restL) (encGuardedHalf specR R)
          refine mkStepSound hvalid_out (6 * (d0 + 1)) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (htm)
          exact jblu_same_L rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
            (by dsimp only; exact Nat.le_of_lt hblR_lt) (fun _ => by dsimp only; exact hblR_lt)
      | o =>
          injection hst with hs'; rw [← hs']
          have hv_rest := validL_tail hvL
          have hno_rest := validL_cons_o_notHeadO hvL
          have ⟨_, _, _, hblRm, hhuRm⟩ := sweepRMid_props ((d0 + 1) / 2) hvR (fun _ => hneR)
          have htm_pre : ((evalStackCfg ⟨.mFL, [(.o, d0)] ++ restL, R⟩) [target_tm]⊢^{0}
              ((((([1] : List (Fin 2)) ^ (d0 + 1)) +> encGuardedHalf specL restL) <{{5}} encGuardedHalf specR R))) := by
            change (encGuardedHalf specL ((.o, d0) :: restL) <{{5}} encGuardedHalf specR R) [target_tm]⊢^{0} _
            rw [encL_cons_o]; exact mstep_0 _
          exact sweepOnesFL_u_sound (u := [(.o, d0)]) rfl (fun h => by omega)
            hv_rest hno_rest hvR (fun _ => hneR) hhuRm
            (fun hp => by nomatch hp) (by rw [hblRm]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o]; omega)
            (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o]; omega)
            (by omega) htm_pre
      | z =>
          match d0 with
          | 0 =>
              cases restL with
              | nil => nomatch hst
              | cons g rest2 =>
                  rcases g with ⟨tg, b⟩
                  cases tg with
                  | z => nomatch hst
                  | w => nomatch hst
                  | o =>
                      injection hst with hs'; rw [← hs']
                      have hvo := validL_tail hvL
                      have hv_r2 := validL_tail hvo
                      have hno_r2 := validL_cons_o_notHeadO hvo
                      obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_bumpR_sweepRMid (b / 2) 1 hneR hvR
                      have ⟨_, _, _, hblRm, _⟩ := sweepRMid_props (b / 2) (validR_bumpR 1 hvR) (fun _ => bumpR_ne_nil 1 R)
                      have hge1 := blR_bumpR_ge 1 R
                      have htm_pre : ((evalStackCfg ⟨.mFL, [(.z, 0), (.o, b)] ++ rest2, R⟩) [target_tm]⊢^{2}
                          ((((([1] : List (Fin 2)) ^ b) +> encGuardedHalf specL rest2) <{{5}} encGuardedHalf specR (bumpR 1 R)))) := by
                        change (encGuardedHalf specL ((.z, 0) :: (.o, b) :: rest2) <{{5}} encGuardedHalf specR R) [target_tm]⊢^{2} _
                        rw [encL_cons_z, encL_cons_o, lb_pow_1_succ, encR_bumpR]
                        exact tm_FL_01 ((([1] : List (Fin 2)) ^ b) +> encGuardedHalf specL rest2) (encGuardedHalf specR R)
                      exact sweepOnesFL_u_sound (u := [(.z, 0), (.o, b)]) rfl (fun _ => by omega)
                        hv_r2 hno_r2 (validR_bumpR 1 hvR) (fun _ => bumpR_ne_nil 1 R) hhuR
                        (fun _ => by rw [hblRm]; omega) (by rw [hblRm]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, blL_o]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, blL_o]; omega)
                        (by omega) htm_pre
          | 1 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, pushO 0 restL, bumpR 0 R⟩ = true :=
                mkValid (headL_pushO .mBR1 0 restL) (headR_bumpR .mBR1 0 R) (validL_pushO 0 hvL') (validR_bumpR 0 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
              have hhuL := hu_z_to_o 1 hvL
              have ⟨htm0, hdir0⟩ := tm_FL_00 (encGuardedHalf specL restL) (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mFL, (.z, 1) :: restL, R⟩ =
                  (((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL restL) <{{5}} encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.z, 1) :: restL) <{{5}} encGuardedHalf specR R) = _
                rw [encL_cons_z]; rfl
              have htm : ((evalStackCfg ⟨.mFL, (.z, 1) :: restL, R⟩) [target_tm]⊢^{2}
                  evalStackCfg ⟨.mBR1, pushO 0 restL, bumpR 0 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{2} (encGuardedHalf specL (pushO 0 restL) {{1}}> encGuardedHalf specR (bumpR 0 R))
                rw [encL_pushO, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, (.z, 1) :: restL, R⟩) 2 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun h => by nomatch h) (fun _ => ?_)
              dsimp only; have hge := blR_bumpR_ge 0 R; omega
          | d0' + 2 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, pushO 0 (pushZ d0' restL), bumpR 0 R⟩ = true :=
                mkValid (headL_pushO .mBR1 0 _) (headR_bumpR .mBR1 0 R) (validL_pushO 0 (validL_pushZ d0' hvL')) (validR_bumpR 0 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
              have hhv1 : validL ((.z, 1 + d0' + 1) :: restL) = true := by
                rw [show 1 + d0' + 1 = d0' + 2 by omega]; exact hvL
              obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := hu_z_to_o_pushZ 1 d0' hhv1
              rw [show 1 + d0' + 1 = d0' + 2 by omega] at hhuL
              have ⟨htm0, hdir0⟩ := tm_FL_00 (encGuardedHalf specL (pushZ d0' restL)) (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mFL, (.z, d0' + 2) :: restL, R⟩ =
                  (((0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (pushZ d0' restL)) <{{5}} encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.z, d0' + 2) :: restL) <{{5}} encGuardedHalf specR R) = _
                rw [encL_cons_z, encL_pushZ, show d0' + 2 + 1 = 2 + (d0' + 1) by omega,
                  list_pow_add [0] 2 (d0' + 1), append_assoc_lb]; rfl
              have htm : ((evalStackCfg ⟨.mFL, (.z, d0' + 2) :: restL, R⟩) [target_tm]⊢^{2}
                  evalStackCfg ⟨.mBR1, pushO 0 (pushZ d0' restL), bumpR 0 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{2} (encGuardedHalf specL (pushO 0 (pushZ d0' restL)) {{1}}> encGuardedHalf specR (bumpR 0 R))
                rw [encL_pushO, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, (.z, d0' + 2) :: restL, R⟩) 2 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun _ => Or.inr ?_) (fun _ => ?_)
              · obtain ⟨a, r3, rfl, _⟩ := validL_cons_z_inv hvL
                dsimp only
                have hge := blR_bumpR_ge 0 R
                rw [blL_pushO, blL_pushZ_cons, bl_cons, blL_z]; omega
              · dsimp only; have hge := blR_bumpR_ge 0 R; omega

-- Helpers for `step_sound_mCL`
private lemma stepEL_pushZ0_o (a : ℕ) {r3 : List (TokL × ℕ)}
    (hvo : validL ((.o, a) :: r3) = true) (R' : List (TokR × ℕ)) :
    stepEL (pushZ 0 ((.o, a) :: r3)) R' = some ⟨.mBR1, (.o, a) :: r3, bumpR 0 R'⟩ := by
  match a with
  | 0 | 1 | 2 | 3 => rfl
  | 4 =>
      change stepEL (pushW 0 r3) R' = _
      cases r3 with
      | nil => rfl
      | cons g r4 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | o => nomatch hvo
          | z => rfl
          | w => rfl
  | a' + 5 => rfl

private lemma hu_CL_o2_pushZ0 (d0 : ℕ) (restL : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.o, d0 + 2) :: restL) (pushZ 0 ((.o, d0) :: restL)) rd wr p ∧
      rd ≤ 7 ∧ wr ≤ 6 := by
  if hd0 : d0 ≤ 3 then
    have hz : pushZ 0 ((.o, d0) :: restL) = [(.z, 0)] ++ ((.o, d0) :: restL) := by
      match d0 with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => omega
    rw [hz]
    refine ⟨2, 1, decide (2 ≤ d0 + 2),
      Or.inr ⟨[], [(.z, 0)], .o, d0 + 2, d0, restL, rfl, rfl, by decide, ?_, ?_, ?_⟩,
      by omega, by omega⟩
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
    · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  else
    match d0 with
    | 0 | 1 | 2 | 3 => omega
    | 4 =>
        have hz : pushZ 0 ((.o, 4) :: restL) = pushW 0 restL := rfl
        rw [hz]
        have h1 := hu_prepend specL [(.o, 6)] (hu_pushW 0 restL)
        have hb : guardedStackBitLen specL [(.o, 6)] + 0 = 7 := rfl
        rw [hb] at h1
        exact ⟨7, 6, false, h1, by omega, by omega⟩
    | d0' + 5 =>
        have hz : pushZ 0 ((.o, d0' + 5) :: restL) = (.w, 0) :: (.o, d0') :: restL := rfl
        rw [hz]
        refine ⟨7, 6, true,
          Or.inr ⟨[], [(.w, 0)], .o, d0' + 7, d0', restL, rfl, rfl, by decide, ?_, ?_, ?_⟩,
          by omega, by omega⟩
        · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
        · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
        · exact (decide_eq_true ⟨by omega, by omega⟩).symm

private lemma step_sound_mCL {L : List (TokL × ℕ)} {R : List (TokR × ℕ)}
    {s' : GuardedStackState StackMode TokL TokR}
    (hv : evalOneSidedValid guardSpec ⟨.mCL, L, R⟩ = true)
    (hst : stepStack ⟨.mCL, L, R⟩ = some s') :
    StepSoundProp ⟨.mCL, L, R⟩ s' := by
  have ⟨_, hhdR, hvL, hvR⟩ := (evalValid_iff _).mp hv
  dsimp only at hhdR hvL hvR
  have hneR : R ≠ [] := ne_nil_of_headR (Or.inr (Or.inr (Or.inl rfl))) hhdR
  unfold stepStack at hst; dsimp only at hst
  cases L with
  | nil =>
      injection hst with hs'; rw [← hs']
      have hvalid_out : evalOneSidedValid guardSpec ⟨.mFL, [], bumpR 0 R⟩ = true :=
        mkValid (rfl) (headR_bumpR .mFL 0 R) (rfl) (validR_bumpR 0 hvR)
      obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
      have htm0 := tm_CL_nil (encGuardedHalf specR R)
      have htm : ((evalStackCfg ⟨.mCL, [], R⟩) [target_tm]⊢^{1} evalStackCfg ⟨.mFL, [], bumpR 0 R⟩) := by
        change (default <{{2}} encGuardedHalf specR R) [target_tm]⊢^{1} (default <{{5}} encGuardedHalf specR (bumpR 0 R))
        rw [encR_bumpR]; exact htm0
      refine mkStepSound hvalid_out (1) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (htm)
      have hge := blR_bumpR_ge 0 R
      exact jblu_same_L rfl rfl (by omega) (hu_id specL []) hhuR (by omega) (by omega)
        (by dsimp only; omega) (fun _ => by dsimp only; omega)
  | cons f restL =>
      rcases f with ⟨t0, d0⟩
      cases t0 with
      | w =>
          cases d0 with
          | succ d0' =>
              -- `(.w, d0' + 1) :: restL`: `sweepOnesFL 5 ((.w, d0') :: restL) (bumpR 0 R)` in `7` steps
              injection hst with hs'; rw [← hs']
              have hvw : validL ((.w, d0') :: restL) = true := validL_w_any d0' (d0' + 1) hvL
              have ⟨hhdL_o, hvL_o, _, htm_odd, _⟩ := sweepOddL_props hvw trivial
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_bumpR_sweepRMid 2 0 hneR hvR
              have ⟨hvRm, hneRm, hencRm, hblRm, _⟩ := sweepRMid_props 2 (validR_bumpR 0 hvR) (fun h => by nomatch h)
              have hsweep_eq : sweepOnesFL 5 ((.w, d0') :: restL) (bumpR 0 R) =
                  ⟨.mBR0, sweepOddL ((.w, d0') :: restL), sweepRMid 2 (bumpR 0 R)⟩ := by
                rw [sweepOnesFL_eq]; rfl
              rw [hsweep_eq]
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR0, sweepOddL ((.w, d0') :: restL), sweepRMid 2 (bumpR 0 R)⟩ = true :=
                mkValid (hhdL_o) (rfl) (hvL_o) (hvRm)
              have htm1 : ((evalStackCfg ⟨.mCL, (.w, d0' + 1) :: restL, R⟩) [target_tm]⊢^{1}
                  ((((([1, 1] : List (Fin 2)) ^ 2) +> ((1 : Fin 2) >> encGuardedHalf specL ((.w, d0') :: restL))) <{{5}}
                    encGuardedHalf specR (bumpR 0 R)))) := by
                change (encGuardedHalf specL ((.w, d0' + 1) :: restL) <{{2}} encGuardedHalf specR R) [target_tm]⊢^{1} _
                rw [encL_cons_w (d0' + 1), lb_pow_w_succ, ← encL_cons_w d0', encR_bumpR]
                exact tm_CL_0 _ (encGuardedHalf specR R)
              have htm2 := sweep_F11 2 ((1 : Fin 2) >> encGuardedHalf specL ((.w, d0') :: restL))
                (encGuardedHalf specR (bumpR 0 R))
              rw [← hencRm] at htm2
              have ⟨htm3, hdir3⟩ := htm_odd (encGuardedHalf specR (sweepRMid 2 (bumpR 0 R)))
              have htm_tot : ((evalStackCfg ⟨.mCL, (.w, d0' + 1) :: restL, R⟩) [target_tm]⊢^{(1 + 4) + 2}
                  evalStackCfg ⟨.mBR0, sweepOddL ((.w, d0') :: restL), sweepRMid 2 (bumpR 0 R)⟩) :=
                mstep_add (mstep_add htm1 htm2) htm3
              have hdir_tot : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, (.w, d0' + 1) :: restL, R⟩)
                  ((1 + 4) + 2) Dir.right :=
                gsDir_add (by omega) (mstep_add htm1 htm2) hdir3
              have hcush : cushR .mBR0 (sweepRMid 2 (bumpR 0 R)) = 1 := by
                cases h : sweepRMid 2 (bumpR 0 R) with
                | nil => exact False.elim (hneRm h)
                | cons _ _ => rfl
              have hge0 := blR_bumpR_ge 0 R
              have hhuL_ex : ∃ rdL wrL pL,
                  HalfUpdate specL ((.w, d0' + 1) :: restL) (sweepOddL ((.w, d0') :: restL)) rdL wrL pL ∧
                  rdL ≤ 12 ∧ wrL ≤ 6 ∧
                  guardedStackBitLen specL ((.w, d0' + 1) :: restL) ≤
                    6 + guardedStackBitLen specL (sweepOddL ((.w, d0') :: restL)) := by
                cases d0' with
                | zero =>
                    dsimp only [sweepOddL]
                    have h1 := hu_prepend specL [(.w, 1)] (hu_pushO 5 restL)
                    have hb : guardedStackBitLen specL [(.w, 1)] + 0 = 12 := rfl
                    rw [hb] at h1
                    exact ⟨12, 6, false, h1, by omega, by omega,
                      by rw [bl_cons, blL_w, blL_pushO]; omega⟩
                | succ d0'' =>
                    dsimp only [sweepOddL]
                    refine ⟨12, 6, true,
                      Or.inr ⟨[], [(.o, 5)], .w, d0'' + 2, d0'', restL, rfl, rfl, by decide, ?_, ?_, ?_⟩,
                      by omega, by omega,
                      by rw [bl_cons, bl_cons, bl_cons, blL_w, blL_o, blL_w]; omega⟩
                    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, specL, List.length]; omega
                    · simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL, List.length]; omega
                    · exact (decide_eq_true ⟨by omega, by omega⟩).symm
              obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL, hblL_diff⟩ := hhuL_ex
              refine mkStepSound hvalid_out ((1 + 4) + 2) ?_ (fun h => by nomatch h) (fun _ _ => hdir_tot) (htm_tot)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun _ => Or.inr ?_) (fun _ => ?_)
              · dsimp only; rw [hcush, hblRm]; omega
              · dsimp only; rw [hcush, hblRm]; omega
          | zero =>
              -- Check whether `restL = (.o, a) :: rest2` or `notHeadO restL`
              cases restL with
              | nil =>
                  injection hst with hs'; rw [← hs']
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_bumpR_sweepRMid 2 0 hneR hvR
                  have ⟨_, _, _, hblRm, _⟩ := sweepRMid_props 2 (validR_bumpR 0 hvR) (fun h => by nomatch h)
                  have hge0 := blR_bumpR_ge 0 R
                  have htm_pre : ((evalStackCfg ⟨.mCL, [(.w, 0)] ++ [], R⟩) [target_tm]⊢^{1}
                      ((((([1] : List (Fin 2)) ^ 5) +> encGuardedHalf specL []) <{{5}} encGuardedHalf specR (bumpR 0 R)))) := by
                    change (encGuardedHalf specL [(.w, 0)] <{{2}} encGuardedHalf specR R) [target_tm]⊢^{1} _
                    rw [encL_cons_w, encR_bumpR]
                    exact tm_CL_0 _ (encGuardedHalf specR R)
                  exact sweepOnesFL_u_sound (u := [(.w, 0)]) rfl (fun h => by nomatch h)
                    rfl trivial (validR_bumpR 0 hvR) (fun h => by nomatch h) hhuR
                    (fun _ => by rw [hblRm]; omega) (by rw [hblRm]; omega)
                    (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w]; omega)
                    (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w]; omega)
                    (by omega) htm_pre
              | cons g rest2 =>
                  rcases g with ⟨tg, a⟩
                  cases tg with
                  | w => nomatch hvL
                  | z =>
                      injection hst with hs'; rw [← hs']
                      have hvz := validL_tail hvL
                      obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_bumpR_sweepRMid 2 0 hneR hvR
                      have ⟨_, _, _, hblRm, _⟩ := sweepRMid_props 2 (validR_bumpR 0 hvR) (fun h => by nomatch h)
                      have hge0 := blR_bumpR_ge 0 R
                      have htm_pre : ((evalStackCfg ⟨.mCL, [(.w, 0)] ++ ((.z, a) :: rest2), R⟩) [target_tm]⊢^{1}
                          ((((([1] : List (Fin 2)) ^ 5) +> encGuardedHalf specL ((.z, a) :: rest2)) <{{5}} encGuardedHalf specR (bumpR 0 R)))) := by
                        change (encGuardedHalf specL ((.w, 0) :: (.z, a) :: rest2) <{{2}} encGuardedHalf specR R) [target_tm]⊢^{1} _
                        rw [encL_cons_w, lb_pow_w_succ, encR_bumpR]
                        exact tm_CL_0 _ (encGuardedHalf specR R)
                      exact sweepOnesFL_u_sound (u := [(.w, 0)]) rfl (fun h => by nomatch h)
                        hvz trivial (validR_bumpR 0 hvR) (fun h => by nomatch h) hhuR
                        (fun _ => by rw [hblRm]; omega) (by rw [hblRm]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w]; omega)
                        (by omega) htm_pre
                  | o =>
                      injection hst with hs'; rw [← hs']
                      have hvo := validL_tail hvL
                      have hv_r2 := validL_tail hvo
                      have hno_r2 := validL_cons_o_notHeadO hvo
                      obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_bumpR_sweepRMid ((a + 6) / 2) 0 hneR hvR
                      have ⟨_, _, _, hblRm, _⟩ := sweepRMid_props ((a + 6) / 2) (validR_bumpR 0 hvR) (fun _ => bumpR_ne_nil 0 R)
                      have hge0 := blR_bumpR_ge 0 R
                      have htm_pre : ((evalStackCfg ⟨.mCL, [(.w, 0), (.o, a)] ++ rest2, R⟩) [target_tm]⊢^{1}
                          ((((([1] : List (Fin 2)) ^ (a + 6)) +> encGuardedHalf specL rest2) <{{5}} encGuardedHalf specR (bumpR 0 R)))) := by
                        change (encGuardedHalf specL ((.w, 0) :: (.o, a) :: rest2) <{{2}} encGuardedHalf specR R) [target_tm]⊢^{1} _
                        rw [encL_cons_w, lb_pow_w_succ,
                          show (([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ 0) +> encGuardedHalf specL ((.o, a) :: rest2) =
                            encGuardedHalf specL ((.o, a) :: rest2) from rfl,
                          encL_cons_o, encR_bumpR,
                          show a + 6 = 5 + (a + 1) by omega, list_pow_add [1] 5 (a + 1), append_assoc_lb]
                        exact tm_CL_0 _ (encGuardedHalf specR R)
                      exact sweepOnesFL_u_sound (u := [(.w, 0), (.o, a)]) rfl (fun h => by omega)
                        hv_r2 hno_r2 (validR_bumpR 0 hvR) (fun _ => bumpR_ne_nil 0 R) hhuR
                        (fun _ => by rw [hblRm]; omega) (by rw [hblRm]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w, blL_o]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w, blL_o]; omega)
                        (by omega) htm_pre
      | z =>
          match d0 with
          | 0 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mFL, restL, bumpR 0 R⟩ = true :=
                mkValid (rfl) (headR_bumpR .mFL 0 R) (hvL') (validR_bumpR 0 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
              have hhuL := hu_pop_head specL (.z, 0) restL
              have htm0 := tm_CL_0 (encGuardedHalf specL restL) (encGuardedHalf specR R)
              have htm : ((evalStackCfg ⟨.mCL, (.z, 0) :: restL, R⟩) [target_tm]⊢^{1}
                  evalStackCfg ⟨.mFL, restL, bumpR 0 R⟩) := by
                change (encGuardedHalf specL ((.z, 0) :: restL) <{{2}} encGuardedHalf specR R) [target_tm]⊢^{1}
                  (encGuardedHalf specL restL <{{5}} encGuardedHalf specR (bumpR 0 R))
                rw [encL_cons_z, encR_bumpR]; exact htm0
              refine mkStepSound hvalid_out (1) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (htm)
              have hge := blR_bumpR_ge 0 R
              exact jblu_same_L rfl rfl (by omega) hhuL hhuR
                (by simp only [blL_z] at hhuL ⊢; omega) (by omega)
                (by dsimp only; omega) (fun _ => by dsimp only; omega)
          | 1 =>
              cases restL with
              | nil => nomatch hst
              | cons g rest2 =>
                  rcases g with ⟨tg, b⟩
                  cases tg with
                  | z => nomatch hst
                  | w => nomatch hst
                  | o =>
                      injection hst with hs'; rw [← hs']
                      have hvo := validL_tail hvL
                      have hv_r2 := validL_tail hvo
                      have hno_r2 := validL_cons_o_notHeadO hvo
                      obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_bumpR_sweepRMid (b / 2) 2 hneR hvR
                      have ⟨_, _, _, hblRm, _⟩ := sweepRMid_props (b / 2) (validR_bumpR 2 hvR) (fun _ => bumpR_ne_nil 2 R)
                      have hge2 := blR_bumpR_ge 2 R
                      have htm_pre : ((evalStackCfg ⟨.mCL, [(.z, 1), (.o, b)] ++ rest2, R⟩) [target_tm]⊢^{3}
                          ((((([1] : List (Fin 2)) ^ b) +> encGuardedHalf specL rest2) <{{5}} encGuardedHalf specR (bumpR 2 R)))) := by
                        change (encGuardedHalf specL ((.z, 1) :: (.o, b) :: rest2) <{{2}} encGuardedHalf specR R) [target_tm]⊢^{3} _
                        rw [encL_cons_z, encL_cons_o, lb_pow_1_succ, encR_bumpR]
                        exact tm_CL_001 ((([1] : List (Fin 2)) ^ b) +> encGuardedHalf specL rest2) (encGuardedHalf specR R)
                      exact sweepOnesFL_u_sound (u := [(.z, 1), (.o, b)]) rfl (fun _ => by omega)
                        hv_r2 hno_r2 (validR_bumpR 2 hvR) (fun _ => bumpR_ne_nil 2 R) hhuR
                        (fun _ => by rw [hblRm]; omega) (by rw [hblRm]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, blL_o]; omega)
                        (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_z, blL_o]; omega)
                        (by omega) htm_pre
          | 2 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, pushO 0 restL, bumpR 1 R⟩ = true :=
                mkValid (headL_pushO .mBR1 0 restL) (headR_bumpR .mBR1 1 R) (validL_pushO 0 hvL') (validR_bumpR 1 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 1 hvR
              have hhuL := hu_z_to_o 2 hvL
              have ⟨htm0, hdir0⟩ := tm_CL_000 (encGuardedHalf specL restL) (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mCL, (.z, 2) :: restL, R⟩ =
                  (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL restL) <{{2}} encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.z, 2) :: restL) <{{2}} encGuardedHalf specR R) = _
                rw [encL_cons_z]; rfl
              have htm : ((evalStackCfg ⟨.mCL, (.z, 2) :: restL, R⟩) [target_tm]⊢^{3}
                  evalStackCfg ⟨.mBR1, pushO 0 restL, bumpR 1 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{3} (encGuardedHalf specL (pushO 0 restL) {{1}}> encGuardedHalf specR (bumpR 1 R))
                rw [encL_pushO, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, (.z, 2) :: restL, R⟩) 3 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (3) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun h => by nomatch h) (fun _ => ?_)
              dsimp only; have hge := blR_bumpR_ge 1 R; omega
          | d0' + 3 =>
              injection hst with hs'; rw [← hs']
              have hvL' := validL_tail hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, pushO 0 (pushZ d0' restL), bumpR 1 R⟩ = true :=
                mkValid (headL_pushO .mBR1 0 _) (headR_bumpR .mBR1 1 R) (validL_pushO 0 (validL_pushZ d0' hvL')) (validR_bumpR 1 hvR)
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 1 hvR
              have hhv2 : validL ((.z, 2 + d0' + 1) :: restL) = true := by
                rw [show 2 + d0' + 1 = d0' + 3 by omega]; exact hvL
              obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := hu_z_to_o_pushZ 2 d0' hhv2
              rw [show 2 + d0' + 1 = d0' + 3 by omega] at hhuL
              have ⟨htm0, hdir0⟩ := tm_CL_000 (encGuardedHalf specL (pushZ d0' restL)) (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mCL, (.z, d0' + 3) :: restL, R⟩ =
                  (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (pushZ d0' restL)) <{{2}} encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.z, d0' + 3) :: restL) <{{2}} encGuardedHalf specR R) = _
                rw [encL_cons_z, encL_pushZ, show d0' + 3 + 1 = 3 + (d0' + 1) by omega,
                  list_pow_add [0] 3 (d0' + 1), append_assoc_lb]; rfl
              have htm : ((evalStackCfg ⟨.mCL, (.z, d0' + 3) :: restL, R⟩) [target_tm]⊢^{3}
                  evalStackCfg ⟨.mBR1, pushO 0 (pushZ d0' restL), bumpR 1 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{3} (encGuardedHalf specL (pushO 0 (pushZ d0' restL)) {{1}}> encGuardedHalf specR (bumpR 1 R))
                rw [encL_pushO, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, (.z, d0' + 3) :: restL, R⟩) 3 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (3) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun _ => Or.inr ?_) (fun _ => ?_)
              · obtain ⟨a, r3, rfl, _⟩ := validL_cons_z_inv hvL
                dsimp only
                have hge := blR_bumpR_ge 1 R
                rw [blL_pushO, blL_pushZ_cons, bl_cons, blL_z]; omega
              · dsimp only; have hge := blR_bumpR_ge 1 R; omega
      | o =>
          match d0 with
          | 0 =>
              cases restL with
              | nil =>
                  injection hst with hs'; rw [← hs']
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, [], bumpR 1 R⟩ = true :=
                    mkValid (rfl) (headR_bumpR .mEL 1 R) (rfl) (validR_bumpR 1 hvR)
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 1 hvR
                  have hhuL := hu_pop_head specL (.o, 0) []
                  have htm0 := tm_CL_1_nil (encGuardedHalf specR R)
                  have htm : ((evalStackCfg ⟨.mCL, [(.o, 0)], R⟩) [target_tm]⊢^{2}
                      evalStackCfg ⟨.mEL, [], bumpR 1 R⟩) := by
                    change (encGuardedHalf specL [(.o, 0)] <{{2}} encGuardedHalf specR R) [target_tm]⊢^{2}
                      (default <{{4}} encGuardedHalf specR (bumpR 1 R))
                    rw [encL_cons_o, encL_nil, encR_bumpR]; exact htm0
                  refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (htm)
                  have hge := blR_bumpR_ge 1 R
                  exact jblu_same_L rfl rfl (by omega) hhuL hhuR
                    (by simp only [blL_o] at hhuL ⊢; omega) (by omega)
                    (by dsimp only; omega) (fun _ => by dsimp only; omega)
              | cons g rest2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | o => nomatch hst
                  | w => nomatch hst
                  | z =>
                      cases dg with
                      | zero =>
                          injection hst with hs'; rw [← hs']
                          have hv_r2 := validL_tail (validL_tail hvL)
                          have hvalid_out : evalOneSidedValid guardSpec ⟨.mEL, rest2, bumpR 1 R⟩ = true :=
                            mkValid (rfl) (headR_bumpR .mEL 1 R) (hv_r2) (validR_bumpR 1 hvR)
                          obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 1 hvR
                          have hhuL : HalfUpdate specL ((.o, 0) :: (.z, 0) :: rest2) rest2 2 0 false :=
                            Or.inl ⟨[(.o, 0), (.z, 0)], [], rest2, rfl, rfl, rfl, rfl, rfl⟩
                          have htm0 := tm_CL_10 (encGuardedHalf specL rest2) (encGuardedHalf specR R)
                          have htm : ((evalStackCfg ⟨.mCL, (.o, 0) :: (.z, 0) :: rest2, R⟩) [target_tm]⊢^{2}
                              evalStackCfg ⟨.mEL, rest2, bumpR 1 R⟩) := by
                            change (encGuardedHalf specL ((.o, 0) :: (.z, 0) :: rest2) <{{2}} encGuardedHalf specR R) [target_tm]⊢^{2}
                              (encGuardedHalf specL rest2 <{{4}} encGuardedHalf specR (bumpR 1 R))
                            rw [encL_cons_o, encL_cons_z, encR_bumpR]; exact htm0
                          refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (htm)
                          have hge := blR_bumpR_ge 1 R
                          exact jblu_same_L rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                            (by dsimp only; omega) (fun _ => by dsimp only; omega)
                      | succ z =>
                          -- `(.o, 0) :: (.z, z + 1) :: rest2` -> `stepEL (pushZ z rest2) (bumpR 1 R)`
                          obtain ⟨a, r3, hr2_eq, hvo⟩ := validL_cons_z_inv (validL_tail hvL)
                          subst hr2_eq
                          have hpre_el : ((evalStackCfg ⟨.mCL, (.o, 0) :: (.z, z + 1) :: (.o, a) :: r3, R⟩) [target_tm]⊢^{2}
                              evalStackCfg ⟨.mEL, pushZ z ((.o, a) :: r3), bumpR 1 R⟩) := by
                            change (encGuardedHalf specL ((.o, 0) :: (.z, z + 1) :: (.o, a) :: r3) <{{2}} encGuardedHalf specR R) [target_tm]⊢^{2}
                              (encGuardedHalf specL (pushZ z ((.o, a) :: r3)) <{{4}} encGuardedHalf specR (bumpR 1 R))
                            rw [encL_cons_o, encL_cons_z, lb_pow_0_succ, encL_pushZ, encR_bumpR]
                            exact tm_CL_10 _ (encGuardedHalf specR R)
                          have hv_el : evalOneSidedValid guardSpec ⟨.mEL, pushZ z ((.o, a) :: r3), bumpR 1 R⟩ = true :=
                            mkValid (rfl) (headR_bumpR .mEL 1 R) (validL_pushZ z hvo) (validR_bumpR 1 hvR)
                          rcases step_sound_mEL hv_el hst with ⟨hvalid_out, n_el, _, _, hdir_el, htm_el⟩
                          match z with
                          | 0 =>
                              change stepEL (pushZ 0 ((.o, a) :: r3)) (bumpR 1 R) = some s' at hst
                              rw [stepEL_pushZ0_o a hvo (bumpR 1 R)] at hst
                              injection hst with hs'; subst hs'
                              rw [bumpR_bumpR 0 1 hvR, show (0 : ℕ) + 1 + 1 = 2 from rfl] at hvalid_out htm_el ⊢
                              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 2 hvR
                              have hhuL : HalfUpdate specL ((.o, 0) :: (.z, 1) :: (.o, a) :: r3) ((.o, a) :: r3) 3 0 false :=
                                Or.inl ⟨[(.o, 0), (.z, 1)], [], (.o, a) :: r3, rfl, rfl, rfl, rfl, rfl⟩
                              have hn_el_pos : 1 ≤ n_el := by
                                cases n_el with
                                | zero =>
                                    have heq : evalStackCfg ⟨.mEL, pushZ 0 ((.o, a) :: r3), bumpR 1 R⟩ =
                                        evalStackCfg ⟨.mBR1, (.o, a) :: r3, bumpR 2 R⟩ := Option.some.inj htm_el
                                    have hq := congrArg Cfg.q heq; nomatch hq
                                | succ _ => omega
                              refine mkStepSound hvalid_out (2 + n_el) ?_ (fun h => by nomatch h) (fun _ _ => gsDir_add hn_el_pos hpre_el (hdir_el rfl rfl)) (mstep_add hpre_el htm_el)
                              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                                (fun h => by nomatch h) (fun _ => ?_)
                              dsimp only; have hge := blR_bumpR_ge 2 R; omega
                          | 1 =>
                              change some ⟨.mCL, (.o, a) :: r3, bumpR 1 (bumpR 1 R)⟩ = some s' at hst
                              injection hst with hs'; subst hs'
                              rw [bumpR_bumpR 1 1 hvR, show (1 : ℕ) + 1 + 1 = 3 from rfl] at hvalid_out htm_el ⊢
                              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 3 hvR
                              have hhuL : HalfUpdate specL ((.o, 0) :: (.z, 2) :: (.o, a) :: r3) ((.o, a) :: r3) 4 0 false :=
                                Or.inl ⟨[(.o, 0), (.z, 2)], [], (.o, a) :: r3, rfl, rfl, rfl, rfl, rfl⟩
                              have hge := blR_bumpR_ge 3 R
                              refine mkStepSound hvalid_out (2 + n_el) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (mstep_add hpre_el htm_el)
                              exact jblu_same_L rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                                (by dsimp only; omega) (fun _ => by dsimp only; omega)
                          | 2 =>
                              change some ⟨.mFL, (.o, a) :: r3, bumpR 2 (bumpR 1 R)⟩ = some s' at hst
                              injection hst with hs'; subst hs'
                              rw [bumpR_bumpR 2 1 hvR, show (2 : ℕ) + 1 + 1 = 4 from rfl] at hvalid_out htm_el ⊢
                              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 4 hvR
                              have hhuL : HalfUpdate specL ((.o, 0) :: (.z, 3) :: (.o, a) :: r3) ((.o, a) :: r3) 5 0 false :=
                                Or.inl ⟨[(.o, 0), (.z, 3)], [], (.o, a) :: r3, rfl, rfl, rfl, rfl, rfl⟩
                              have hge := blR_bumpR_ge 4 R
                              refine mkStepSound hvalid_out (2 + n_el) ?_ (fun h => by nomatch h) (fun _ h => by nomatch h) (mstep_add hpre_el htm_el)
                              exact jblu_same_L rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                                (by dsimp only; omega) (fun _ => by dsimp only; omega)
                          | 3 =>
                              change some (sweepOnesFL a r3 (bumpR 4 (bumpR 1 R))) = some s' at hst
                              injection hst with hs'; subst hs'
                              rw [bumpR_bumpR 4 1 hvR, show (4 : ℕ) + 1 + 1 = 6 from rfl]
                              have hv_r3 := validL_tail hvo
                              have hno_r3 := validL_cons_o_notHeadO hvo
                              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_bumpR_sweepRMid (a / 2) 6 hneR hvR
                              have ⟨_, _, _, hblRm, _⟩ := sweepRMid_props (a / 2) (validR_bumpR 6 hvR) (fun _ => bumpR_ne_nil 6 R)
                              have hge6 := blR_bumpR_ge 6 R
                              have htm_el5 : ((evalStackCfg ⟨.mEL, pushZ 3 ((.o, a) :: r3), bumpR 1 R⟩) [target_tm]⊢^{5}
                                  ((((([1] : List (Fin 2)) ^ a) +> encGuardedHalf specL r3) <{{5}} encGuardedHalf specR (bumpR 6 R)))) := by
                                have hb41 : bumpR 6 R = bumpR 4 (bumpR 1 R) := (bumpR_bumpR 4 1 hvR).symm
                                rw [hb41]
                                change (encGuardedHalf specL ((.z, 3) :: (.o, a) :: r3) <{{4}} encGuardedHalf specR (bumpR 1 R)) [target_tm]⊢^{5} _
                                rw [encL_cons_z, encL_cons_o, lb_pow_1_succ, encR_bumpR 4]
                                exact tm_EL_00001 ((([1] : List (Fin 2)) ^ a) +> encGuardedHalf specL r3) (encGuardedHalf specR (bumpR 1 R))
                              exact sweepOnesFL_u_sound (u := [(.o, 0), (.z, 4), (.o, a)]) rfl (fun _ => by omega)
                                hv_r3 hno_r3 (validR_bumpR 6 hvR) (fun _ => bumpR_ne_nil 6 R) hhuR
                                (fun _ => by rw [hblRm]; omega) (by rw [hblRm]; omega)
                                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, blL_z]; omega)
                                (by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, blL_z]; omega)
                                (by omega) (mstep_add hpre_el htm_el5)
                          | 4 =>
                              change some ⟨.mBR1, pushO 0 ((.o, a) :: r3), bumpR 3 (bumpR 1 R)⟩ = some s' at hst
                              injection hst with hs'; subst hs'
                              rw [bumpR_bumpR 3 1 hvR, show (3 : ℕ) + 1 + 1 = 5 from rfl] at hvalid_out htm_el ⊢
                              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 5 hvR
                              have hhuL0 := hu_prepend specL [(.o, 0)] (hu_z_to_o 5 (validL_tail hvL))
                              have hb : guardedStackBitLen specL [(.o, 0)] + 6 = 7 := rfl
                              rw [hb] at hhuL0
                              have hn_el_pos : 1 ≤ n_el := by
                                cases n_el with
                                | zero =>
                                    have heq := Option.some.inj htm_el
                                    have hq := congrArg Cfg.q heq; nomatch hq
                                | succ _ => omega
                              -- Also note `n_el ≥ 5`? Wait: `rdL + rdR = 7 + 5 = 12 ≤ 2 + 16 = 18` EVEN FOR `n_el ≥ 0`!!
                              refine mkStepSound hvalid_out (2 + n_el) ?_ (fun h => by nomatch h) (fun _ _ => gsDir_add hn_el_pos hpre_el (hdir_el rfl rfl)) (mstep_add hpre_el htm_el)
                              refine jblu_flip_LR rfl rfl (by omega) hhuL0 hhuR (by omega) (by omega)
                                (fun h => by nomatch h) (fun _ => ?_)
                              dsimp only; have hge := blR_bumpR_ge 5 R; omega
                          | d0' + 5 =>
                              change some ⟨.mBR1, pushO 0 (pushZ d0' ((.o, a) :: r3)), bumpR 3 (bumpR 1 R)⟩ = some s' at hst
                              injection hst with hs'; subst hs'
                              rw [bumpR_bumpR 3 1 hvR, show (3 : ℕ) + 1 + 1 = 5 from rfl] at hvalid_out htm_el ⊢
                              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 5 hvR
                              have hhv5 : validL ((.z, 5 + d0' + 1) :: (.o, a) :: r3) = true := by
                                rw [show 5 + d0' + 1 = d0' + 6 by omega]; exact validL_tail hvL
                              obtain ⟨rdL1, wrL1, pL1, hhuL1, hrdL1, hwrL1⟩ := hu_z_to_o_pushZ 5 d0' hhv5
                              rw [show 5 + d0' + 1 = d0' + 6 by omega] at hhuL1
                              have hhuL := hu_prepend specL [(.o, 0)] hhuL1
                              have hn_el_pos : 1 ≤ n_el := by
                                cases n_el with
                                | zero =>
                                    have heq := Option.some.inj htm_el
                                    have hq := congrArg Cfg.q heq; nomatch hq
                                | succ _ => omega
                              refine mkStepSound hvalid_out (2 + n_el) ?_ (fun h => by nomatch h) (fun _ _ => gsDir_add hn_el_pos hpre_el (hdir_el rfl rfl)) (mstep_add hpre_el htm_el)
                              have hrd_tot : guardedStackBitLen specL [(.o, 0)] + rdL1 + rdR ≤ (2 + n_el) + 16 := by
                                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o]; omega
                              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR hrd_tot (by omega)
                                (fun _ => Or.inr ?_) (fun _ => ?_)
                              · dsimp only
                                have hge := blR_bumpR_ge 5 R
                                rw [blL_pushO, blL_pushZ_cons, bl_cons, bl_cons, blL_o, blL_z]; omega
                              · dsimp only; have hge := blR_bumpR_ge 5 R; omega
          | 1 =>
              cases restL with
              | cons f1 rest2 =>
                  injection hst with hs'; rw [← hs']
                  have hv_f1 := validL_tail hvL
                  have hvalid_out : evalOneSidedValid guardSpec ⟨.mDR, pushZ 0 (f1 :: rest2), bumpR 0 R⟩ = true :=
                    mkValid (headL_pushZ_cons .mDR 0 f1 rest2) (headR_bumpR .mDR 0 R) (validL_pushZ 0 hv_f1) (validR_bumpR 0 hvR)
                  obtain ⟨rdL1, wrL1, pL1, hhuL1, hrdL1, hwrL1, _⟩ := hu_pushZ 0 (f1 :: rest2)
                  have hhuL := hu_prepend specL [(.o, 1)] hhuL1
                  obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
                  have ⟨htm0, hdir0⟩ := tm_CL_11 (encGuardedHalf specL (f1 :: rest2)) (encGuardedHalf specR R)
                  have hcfg_eq : evalStackCfg ⟨.mCL, (.o, 1) :: f1 :: rest2, R⟩ =
                      (((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (f1 :: rest2)) <{{2}} encGuardedHalf specR R) := by
                    change (encGuardedHalf specL ((.o, 1) :: f1 :: rest2) <{{2}} encGuardedHalf specR R) = _
                    rw [encL_cons_o]; rfl
                  have htm : ((evalStackCfg ⟨.mCL, (.o, 1) :: f1 :: rest2, R⟩) [target_tm]⊢^{2}
                      evalStackCfg ⟨.mDR, pushZ 0 (f1 :: rest2), bumpR 0 R⟩) := by
                    rw [hcfg_eq]
                    change _ [target_tm]⊢^{2} (encGuardedHalf specL (pushZ 0 (f1 :: rest2)) {{3}}> encGuardedHalf specR (bumpR 0 R))
                    rw [encL_pushZ, encR_bumpR]; exact htm0
                  have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, (.o, 1) :: f1 :: rest2, R⟩) 2 Dir.right := by
                    rw [hcfg_eq]; exact hdir0
                  refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                  have hrd_tot : guardedStackBitLen specL [(.o, 1)] + rdL1 + rdR ≤ 2 + 16 := by
                    simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o]; omega
                  refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR hrd_tot (by omega)
                    (fun _ => Or.inr ?_) (fun _ => ?_)
                  · dsimp only
                    have hge := blR_bumpR_ge 0 R
                    rw [blL_pushZ_cons, bl_cons, blL_o]; omega
                  · dsimp only; have hge := blR_bumpR_ge 0 R; omega
              | nil =>
                  -- `L = [(.o, 1)]`: 8 sub-branches on `R`
                  have hhuL_10 : HalfUpdate specL [(.o, 1)] [(.o, 0)] 2 1 false :=
                    Or.inl ⟨[(.o, 1)], [(.o, 0)], [], rfl, rfl, rfl, rfl, rfl⟩
                  cases R with
                  | nil => nomatch hhdR
                  | cons rf restR =>
                      rcases rf with ⟨rt0, rd0⟩
                      cases rt0 with
                      | r10 =>
                          cases rd0 with
                          | zero =>
                              injection hst with hs'; rw [← hs']
                              have hvR' := validR_tail hvR
                              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, [(.o, 0)], bumpR 4 restR⟩ = true :=
                                mkValid (rfl) (headR_bumpR .mBR1 4 restR) (rfl) (validR_bumpR 4 hvR')
                              obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1, _⟩ := hu_bumpR 4 hvR'
                              have hhuR := hu_prepend specR [(.r10, 0)] hhuR1
                              have ⟨htm0, hdir0⟩ := tm_CL_11_nil_10 (encGuardedHalf specR restR)
                              have hcfg_eq : evalStackCfg ⟨.mCL, [(.o, 1)], (.r10, 0) :: restR⟩ =
                                  (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR)) := by
                                change (encGuardedHalf specL [(.o, 1)] <{{2}} encGuardedHalf specR ((.r10, 0) :: restR)) = _
                                rw [encL_cons_o, encL_nil, encR_cons_r10]; rfl
                              have htm : ((evalStackCfg ⟨.mCL, [(.o, 1)], (.r10, 0) :: restR⟩) [target_tm]⊢^{10}
                                  evalStackCfg ⟨.mBR1, [(.o, 0)], bumpR 4 restR⟩) := by
                                rw [hcfg_eq]
                                change _ [target_tm]⊢^{10} (encGuardedHalf specL [(.o, 0)] {{1}}> encGuardedHalf specR (bumpR 4 restR))
                                rw [encL_cons_o, encL_nil, encR_bumpR]; exact htm0
                              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, [(.o, 1)], (.r10, 0) :: restR⟩) 10 Dir.right := by
                                rw [hcfg_eq]; exact hdir0
                              refine mkStepSound hvalid_out (10) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                              have hrd_tot : 2 + (guardedStackBitLen specR [(.r10, 0)] + rdR1) ≤ 10 + 16 := by
                                simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_r10]; omega
                              refine jblu_flip_LR rfl rfl (by omega) hhuL_10 hhuR hrd_tot (by omega)
                                (fun h => by nomatch h) (fun _ => ?_)
                              dsimp only; have hge := blR_bumpR_ge 4 restR; rw [bl_cons, blR_r10]; omega
                          | succ rd0' =>
                              injection hst with hs'; rw [← hs']
                              have hvR_rem : validR ((.r10, rd0') :: restR) = true := validR_r10_any rd0' (rd0' + 1) hvR
                              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, rd0') :: restR)⟩ = true :=
                                mkValid (rfl) (headR_bumpR .mBR1 4 _) (rfl) (validR_bumpR 4 hvR_rem)
                              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_peel_r10_bumpR 4 rd0' (rest := restR)
                              have ⟨htm0, hdir0⟩ := tm_CL_11_nil_10 (encGuardedHalf specR ((.r10, rd0') :: restR))
                              have hcfg_eq : evalStackCfg ⟨.mCL, [(.o, 1)], (.r10, rd0' + 1) :: restR⟩ =
                                  (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.r10, rd0') :: restR))) := by
                                change (encGuardedHalf specL [(.o, 1)] <{{2}} encGuardedHalf specR ((.r10, rd0' + 1) :: restR)) = _
                                rw [encL_cons_o, encL_nil, encR_cons_r10 (rd0' + 1), lb_pow_10_succ, ← encR_cons_r10 rd0']; rfl
                              have htm : ((evalStackCfg ⟨.mCL, [(.o, 1)], (.r10, rd0' + 1) :: restR⟩) [target_tm]⊢^{10}
                                  evalStackCfg ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, rd0') :: restR)⟩) := by
                                rw [hcfg_eq]
                                change _ [target_tm]⊢^{10} (encGuardedHalf specL [(.o, 0)] {{1}}> encGuardedHalf specR (bumpR 4 ((.r10, rd0') :: restR)))
                                rw [encL_cons_o, encL_nil, encR_bumpR]; exact htm0
                              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, [(.o, 1)], (.r10, rd0' + 1) :: restR⟩) 10 Dir.right := by
                                rw [hcfg_eq]; exact hdir0
                              refine mkStepSound hvalid_out (10) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                              refine jblu_flip_LR rfl rfl (by omega) hhuL_10 hhuR (by omega) (by omega)
                                (fun h => by nomatch h) (fun _ => ?_)
                              dsimp only; rw [blR_bumpR_cons, bl_cons, bl_cons, blR_r10, blR_r10]; omega
                      | rw =>
                          cases rd0 with
                          | zero =>
                              injection hst with hs'; rw [← hs']
                              have hvR' := validR_tail hvR
                              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, [(.o, 0)], bumpR 4 (pushR10 0 restR)⟩ = true :=
                                mkValid (rfl) (headR_bumpR .mBR1 4 _) (rfl) (validR_bumpR 4 (validR_pushR10 0 hvR'))
                              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩ := hu_rw0_bumpR 4 restR
                              have ⟨htm0, hdir0⟩ := tm_CL_11_nil_rw ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR)
                              have hcfg_eq : evalStackCfg ⟨.mCL, [(.o, 1)], (.rw, 0) :: restR⟩ =
                                  (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}}
                                    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR restR))) := by
                                change (encGuardedHalf specL [(.o, 1)] <{{2}} encGuardedHalf specR ((.rw, 0) :: restR)) = _
                                rw [encL_cons_o, encL_nil, encR_cons_rw]; rfl
                              have htm : ((evalStackCfg ⟨.mCL, [(.o, 1)], (.rw, 0) :: restR⟩) [target_tm]⊢^{12}
                                  evalStackCfg ⟨.mBR1, [(.o, 0)], bumpR 4 (pushR10 0 restR)⟩) := by
                                rw [hcfg_eq]
                                change _ [target_tm]⊢^{12} (encGuardedHalf specL [(.o, 0)] {{1}}> encGuardedHalf specR (bumpR 4 (pushR10 0 restR)))
                                rw [encL_cons_o, encL_nil, encR_bumpR, encR_pushR10]; exact htm0
                              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, [(.o, 1)], (.rw, 0) :: restR⟩) 12 Dir.right := by
                                rw [hcfg_eq]; exact hdir0
                              refine mkStepSound hvalid_out (12) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                              refine jblu_flip_LR rfl rfl (by omega) hhuL_10 hhuR (by omega) (by omega)
                                (fun h => by nomatch h) (fun _ => ?_)
                              dsimp only; have hge := blR_bumpR_ge 4 (pushR10 0 restR)
                              rw [blR_pushR10] at hge; rw [bl_cons (spec := specR), blR_rw]; omega
                          | succ rd0' =>
                              injection hst with hs'; rw [← hs']
                              have hvR_rw : validR ((.rw, rd0') :: restR) = true := validR_rw_any rd0' (rd0' + 1) hvR
                              have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, 0) :: (.rw, rd0') :: restR)⟩ = true :=
                                mkValid (rfl) (headR_bumpR .mBR1 4 _) (rfl) (validR_bumpR 4 hvR_rw)
                              have hhuR := hu_rw_succ_bumpR 4 rd0' restR
                              have ⟨htm0, hdir0⟩ := tm_CL_11_nil_rw ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, rd0') :: restR))
                              have hcfg_eq : evalStackCfg ⟨.mCL, [(.o, 1)], (.rw, rd0' + 1) :: restR⟩ =
                                  (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}}
                                    ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.rw, rd0') :: restR)))) := by
                                change (encGuardedHalf specL [(.o, 1)] <{{2}} encGuardedHalf specR ((.rw, rd0' + 1) :: restR)) = _
                                rw [encL_cons_o, encL_nil, encR_cons_rw (rd0' + 1), lb_pow_rw_succ, ← encR_cons_rw rd0']; rfl
                              have htm : ((evalStackCfg ⟨.mCL, [(.o, 1)], (.rw, rd0' + 1) :: restR⟩) [target_tm]⊢^{12}
                                  evalStackCfg ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, 0) :: (.rw, rd0') :: restR)⟩) := by
                                rw [hcfg_eq]
                                change _ [target_tm]⊢^{12} (encGuardedHalf specL [(.o, 0)] {{1}}> encGuardedHalf specR (bumpR 4 ((.r10, 0) :: (.rw, rd0') :: restR)))
                                rw [encL_cons_o, encL_nil, encR_bumpR, encR_cons_r10]; exact htm0
                              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, [(.o, 1)], (.rw, rd0' + 1) :: restR⟩) 12 Dir.right := by
                                rw [hcfg_eq]; exact hdir0
                              refine mkStepSound hvalid_out (12) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                              refine jblu_flip_LR rfl rfl (by omega) hhuL_10 hhuR (by omega) (by omega)
                                (fun h => by nomatch h) (fun _ => ?_)
                              dsimp only; rw [blR_bumpR_cons, bl_cons, bl_cons, bl_cons, blR_rw, blR_r10, blR_rw]; omega
                      | o =>
                          cases restR with
                          | nil => nomatch hst
                          | cons rg rest2 =>
                              rcases rg with ⟨rt1, rd1⟩
                              cases rt1 with
                              | o => nomatch hst
                              | r10 =>
                                  cases rd1 with
                                  | zero =>
                                      -- Option B edge case: `⟨.mDR, [], (.r10, 0) :: rest2⟩` in `2 + (rd0 + 2)` steps!
                                      injection hst with hs'; rw [← hs']
                                      have hvR_tail := validR_tail hvR
                                      have hvalid_out : evalOneSidedValid guardSpec ⟨.mDR, [], (.r10, 0) :: rest2⟩ = true :=
                                        mkValid (rfl) (rfl) (rfl) (hvR_tail)
                                      have hhuL_nil := hu_pop_head specL (.o, 1) []
                                      have hhuR_pop := hu_pop_head specR (.o, rd0) ((.r10, 0) :: rest2)
                                      have hpre := tm_CL_11_nil_pre (encGuardedHalf specR ((.o, rd0) :: (.r10, 0) :: rest2))
                                      have hmid_eq : ((1 : Fin 2) >> encGuardedHalf specR ((.o, rd0) :: (.r10, 0) :: rest2)) =
                                          ((([1] : List (Fin 2)) ^ (rd0 + 2)) +> encGuardedHalf specR ((.r10, 0) :: rest2)) := by
                                        rw [encR_cons_o]; rfl
                                      rw [hmid_eq] at hpre
                                      have hsw := sweep_D1 (rd0 + 2) default (encGuardedHalf specR ((.r10, 0) :: rest2))
                                      rw [pow_0_default] at hsw
                                      have hdsw := sweep_D1_dir (rd0 + 1) default (encGuardedHalf specR ((.r10, 0) :: rest2))
                                      have hcfg_eq : evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.r10, 0) :: rest2⟩ =
                                          (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}} encGuardedHalf specR ((.o, rd0) :: (.r10, 0) :: rest2)) := by
                                        change (encGuardedHalf specL [(.o, 1)] <{{2}} _) = _
                                        rw [encL_cons_o, encL_nil]; rfl
                                      have htm : ((evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.r10, 0) :: rest2⟩) [target_tm]⊢^{2 + (rd0 + 2)}
                                          evalStackCfg ⟨.mDR, [], (.r10, 0) :: rest2⟩) := by
                                        rw [hcfg_eq]; exact mstep_add hpre hsw
                                      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.r10, 0) :: rest2⟩)
                                          (2 + (rd0 + 2)) Dir.right := by
                                        rw [hcfg_eq]; exact gsDir_add (by omega) hpre hdsw
                                      refine mkStepSound hvalid_out (2 + (rd0 + 2)) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                                      refine jblu_flip_LR rfl rfl (by omega) hhuL_nil hhuR_pop
                                        (by simp only [blL_o, blR_o] at hhuL_nil hhuR_pop ⊢; omega) (by omega)
                                        (fun h => by nomatch h) (fun h => by nomatch h)
                                  | succ rd1' =>
                                      cases rd0 with
                                      | succ _ => nomatch hvR
                                      | zero =>
                                          injection hst with hs'; rw [← hs']
                                          have hvR_rem : validR ((.r10, rd1') :: rest2) = true :=
                                            validR_r10_any rd1' (rd1' + 1) (validR_tail hvR)
                                          have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, rd1') :: rest2)⟩ = true :=
                                            mkValid (rfl) (headR_bumpR .mBR1 4 _) (rfl) (validR_bumpR 4 hvR_rem)
                                          obtain ⟨rdR1, wrR1, pR1, hhuR1, hrdR1, hwrR1⟩ := hu_peel_r10_bumpR 4 rd1' (rest := rest2)
                                          have hhuR := hu_prepend specR [(.o, 0)] hhuR1
                                          have hpre := tm_CL_11_nil_pre (encGuardedHalf specR ((.o, 0) :: (.r10, rd1' + 1) :: rest2))
                                          have hmid_eq : ((1 : Fin 2) >> encGuardedHalf specR ((.o, 0) :: (.r10, rd1' + 1) :: rest2)) =
                                              ((([1] : List (Fin 2)) ^ 3) +> ((0 : Fin 2) >> encGuardedHalf specR ((.r10, rd1') :: rest2))) := by
                                            rw [encR_cons_o, encR_cons_r10 (rd1' + 1), lb_pow_10_succ, ← encR_cons_r10 rd1']; rfl
                                          rw [hmid_eq] at hpre
                                          have hsw := sweep_D1 3 default ((0 : Fin 2) >> encGuardedHalf specR ((.r10, rd1') :: rest2))
                                          rw [pow_0_default] at hsw
                                          have ⟨hfin, hdirf⟩ := tm_DR0_to_BR1_5 (encGuardedHalf specR ((.r10, rd1') :: rest2))
                                          have hcfg_eq : evalStackCfg ⟨.mCL, [(.o, 1)], (.o, 0) :: (.r10, rd1' + 1) :: rest2⟩ =
                                              (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}} encGuardedHalf specR ((.o, 0) :: (.r10, rd1' + 1) :: rest2)) := by
                                            change (encGuardedHalf specL [(.o, 1)] <{{2}} _) = _
                                            rw [encL_cons_o, encL_nil]; rfl
                                          have htm : ((evalStackCfg ⟨.mCL, [(.o, 1)], (.o, 0) :: (.r10, rd1' + 1) :: rest2⟩) [target_tm]⊢^{(2 + 3) + 6}
                                              evalStackCfg ⟨.mBR1, [(.o, 0)], bumpR 4 ((.r10, rd1') :: rest2)⟩) := by
                                            rw [hcfg_eq]
                                            change _ [target_tm]⊢^{(2 + 3) + 6} (encGuardedHalf specL [(.o, 0)] {{1}}> encGuardedHalf specR (bumpR 4 ((.r10, rd1') :: rest2)))
                                            rw [encL_cons_o, encL_nil, encR_bumpR]
                                            exact mstep_add (mstep_add hpre hsw) hfin
                                          have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, [(.o, 1)], (.o, 0) :: (.r10, rd1' + 1) :: rest2⟩)
                                              ((2 + 3) + 6) Dir.right := by
                                            rw [hcfg_eq]; exact gsDir_add (by omega) (mstep_add hpre hsw) hdirf
                                          refine mkStepSound hvalid_out ((2 + 3) + 6) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                                          have hrd_tot : 2 + (guardedStackBitLen specR [(.o, 0)] + rdR1) ≤ ((2 + 3) + 6) + 16 := by
                                            simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o]; omega
                                          refine jblu_flip_LR rfl rfl (by omega) hhuL_10 hhuR hrd_tot (by omega)
                                            (fun h => by nomatch h) (fun _ => ?_)
                                          dsimp only; rw [blR_bumpR_cons, bl_cons, bl_cons, bl_cons, blR_o, blR_r10, blR_r10]; omega
                              | rw =>
                                  cases rd1 with
                                  | zero =>
                                      injection hst with hs'; rw [← hs']
                                      have hvR2 := validR_tail (validR_tail hvR)
                                      have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR0, [(.o, 6)], rest2⟩ = true :=
                                        mkValid (rfl) (rfl) (rfl) (hvR2)
                                      have hhuL_16 : HalfUpdate specL [(.o, 1)] [(.o, 6)] 2 7 false :=
                                        Or.inl ⟨[(.o, 1)], [(.o, 6)], [], rfl, rfl, rfl, rfl, rfl⟩
                                      have hhuR_pop : HalfUpdate specR ((.o, rd0) :: (.rw, 0) :: rest2) rest2 (rd0 + 7) 0 false :=
                                        Or.inl ⟨[(.o, rd0), (.rw, 0)], [], rest2, rfl, rfl,
                                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, blR_rw], rfl, rfl⟩
                                      have hpre := tm_CL_11_nil_pre (encGuardedHalf specR ((.o, rd0) :: (.rw, 0) :: rest2))
                                      have hmid_eq : ((1 : Fin 2) >> encGuardedHalf specR ((.o, rd0) :: (.rw, 0) :: rest2)) =
                                          ((([1] : List (Fin 2)) ^ (rd0 + 5)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)) := by
                                        rw [encR_cons_o, encR_cons_rw,
                                          show rd0 + 5 = 1 + (rd0 + 1) + 3 by omega,
                                          list_pow_add [1] (1 + (rd0 + 1)) 3, list_pow_add [1] 1 (rd0 + 1),
                                          append_assoc_lb, append_assoc_lb]; rfl
                                      rw [hmid_eq] at hpre
                                      have hsw := sweep_D1 (rd0 + 5) default ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)
                                      rw [pow_0_default] at hsw
                                      have ⟨hfin, hdirf⟩ := tm_DR_010_to_BR0 (encGuardedHalf specR rest2)
                                      have hcfg_eq : evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.rw, 0) :: rest2⟩ =
                                          (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}} encGuardedHalf specR ((.o, rd0) :: (.rw, 0) :: rest2)) := by
                                        change (encGuardedHalf specL [(.o, 1)] <{{2}} _) = _
                                        rw [encL_cons_o, encL_nil]; rfl
                                      have htm : ((evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.rw, 0) :: rest2⟩) [target_tm]⊢^{(2 + (rd0 + 5)) + 12}
                                          evalStackCfg ⟨.mBR0, [(.o, 6)], rest2⟩) := by
                                        rw [hcfg_eq]
                                        change _ [target_tm]⊢^{(2 + (rd0 + 5)) + 12} (encGuardedHalf specL [(.o, 6)] {{1}}> ((0 : Fin 2) >> encGuardedHalf specR rest2))
                                        rw [encL_cons_o, encL_nil]
                                        exact mstep_add (mstep_add hpre hsw) hfin
                                      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.rw, 0) :: rest2⟩)
                                          ((2 + (rd0 + 5)) + 12) Dir.right := by
                                        rw [hcfg_eq]; exact gsDir_add (by omega) (mstep_add hpre hsw) hdirf
                                      refine mkStepSound hvalid_out ((2 + (rd0 + 5)) + 12) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                                      exact jblu_flip_LR rfl rfl (by omega) hhuL_16 hhuR_pop (by omega) (by omega)
                                        (fun h => by nomatch h) (fun h => by nomatch h)
                                  | succ rd1' =>
                                      injection hst with hs'; rw [← hs']
                                      have hvR2 := validR_tail (validR_tail hvR)
                                      have hvalid_out : evalOneSidedValid guardSpec ⟨.mBR0, [(.o, 6), (.w, rd1')], rest2⟩ = true :=
                                        mkValid (rfl) (rfl) (rfl) (hvR2)
                                      have hhuL_16w : HalfUpdate specL [(.o, 1)] [(.o, 6), (.w, rd1')] 2 (7 + 6 * (rd1' + 1)) false :=
                                        Or.inl ⟨[(.o, 1)], [(.o, 6), (.w, rd1')], [], rfl, rfl, rfl,
                                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_o, blL_w]; omega, rfl⟩
                                      have hhuR_pop : HalfUpdate specR ((.o, rd0) :: (.rw, rd1' + 1) :: rest2) rest2 (rd0 + 1 + 6 * (rd1' + 2)) 0 false :=
                                        Or.inl ⟨[(.o, rd0), (.rw, rd1' + 1)], [], rest2, rfl, rfl,
                                          by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blR_o, blR_rw]; omega, rfl, rfl⟩
                                      set R_tail := (([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ (rd1' + 1)) +> encGuardedHalf specR rest2
                                      have hpre := tm_CL_11_nil_pre (encGuardedHalf specR ((.o, rd0) :: (.rw, rd1' + 1) :: rest2))
                                      have hmid_eq : ((1 : Fin 2) >> encGuardedHalf specR ((.o, rd0) :: (.rw, rd1' + 1) :: rest2)) =
                                          ((([1] : List (Fin 2)) ^ (rd0 + 5)) +> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R_tail)) := by
                                        rw [encR_cons_o, encR_cons_rw (rd1' + 1), lb_pow_rw_succ,
                                          show rd0 + 5 = 1 + (rd0 + 1) + 3 by omega,
                                          list_pow_add [1] (1 + (rd0 + 1)) 3, list_pow_add [1] 1 (rd0 + 1),
                                          append_assoc_lb, append_assoc_lb]; rfl
                                      rw [hmid_eq] at hpre
                                      have hsw := sweep_D1 (rd0 + 5) default ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> R_tail)
                                      rw [pow_0_default] at hsw
                                      have ⟨hfin12, _⟩ := tm_DR_010_to_BR0 R_tail
                                      -- Split `R_tail = [1,1,1,0,1,0]^rd1' +> ([1,1,1,0,1,0] +> encR rest2)` so the last 20 steps give `GSFinalStepDir`!
                                      have hrt_split : R_tail =
                                          ((([1, 1, 1, 0, 1, 0] : List (Fin 2)) ^ rd1') +>
                                            ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)) := by
                                        dsimp only [R_tail]
                                        rw [show rd1' + 1 = rd1' + 1 from rfl, list_pow_add [1, 1, 1, 0, 1, 0] rd1' 1, append_assoc_lb]; rfl
                                      have hsw_rw := sweep_BR0_rw_tail rd1' default
                                        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR rest2)
                                      have ⟨hlast20, hdir20⟩ := tm_BR0_rw_one
                                        ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                          ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ rd1') +> default))
                                        (encGuardedHalf specR rest2)
                                      have hcfg_eq : evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.rw, rd1' + 1) :: rest2⟩ =
                                          (((1 : Fin 2) >> (1 : Fin 2) >> default) <{{2}} encGuardedHalf specR ((.o, rd0) :: (.rw, rd1' + 1) :: rest2)) := by
                                        change (encGuardedHalf specL [(.o, 1)] <{{2}} _) = _
                                        rw [encL_cons_o, encL_nil]; rfl
                                      have hpre12 := mstep_add (mstep_add hpre hsw) hfin12
                                      rw [hrt_split] at hpre12
                                      have hpre_all := mstep_add hpre12 hsw_rw
                                      have hout_eq : ((([1] : List (Fin 2)) ^ 7) +> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                                          ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ rd1') +> default))) =
                                          encGuardedHalf specL [(.o, 6), (.w, rd1')] := by
                                        rw [encL_cons_o, encL_cons_w, encL_nil, lb_pow_w_succ]
                                      have htm : ((evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.rw, rd1' + 1) :: rest2⟩)
                                          [target_tm]⊢^{(((2 + (rd0 + 5)) + 12) + 20 * rd1') + 20}
                                          evalStackCfg ⟨.mBR0, [(.o, 6), (.w, rd1')], rest2⟩) := by
                                        rw [hcfg_eq]
                                        change _ [target_tm]⊢^{(((2 + (rd0 + 5)) + 12) + 20 * rd1') + 20}
                                          (encGuardedHalf specL [(.o, 6), (.w, rd1')] {{1}}> ((0 : Fin 2) >> encGuardedHalf specR rest2))
                                        rw [← hout_eq]
                                        exact mstep_add hpre_all hlast20
                                      have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, [(.o, 1)], (.o, rd0) :: (.rw, rd1' + 1) :: rest2⟩)
                                          ((((2 + (rd0 + 5)) + 12) + 20 * rd1') + 20) Dir.right := by
                                        rw [hcfg_eq]; exact gsDir_add (by omega) hpre_all hdir20
                                      refine mkStepSound hvalid_out ((((2 + (rd0 + 5)) + 12) + 20 * rd1') + 20) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
                                      exact jblu_flip_LR rfl rfl (by omega) hhuL_16w hhuR_pop (by omega) (by omega)
                                        (fun h => by nomatch h) (fun h => by nomatch h)
          | d0' + 2 =>
              injection hst with hs'; rw [← hs']
              have hvo_rem : validL ((.o, d0') :: restL) = true := validL_o_any d0' (d0' + 2) hvL
              have hvalid_out : evalOneSidedValid guardSpec ⟨.mDR, pushZ 0 ((.o, d0') :: restL), bumpR 0 R⟩ = true :=
                mkValid (headL_pushZ_cons .mDR 0 (.o, d0') restL) (headR_bumpR .mDR 0 R) (validL_pushZ 0 hvo_rem) (validR_bumpR 0 hvR)
              obtain ⟨rdL, wrL, pL, hhuL, hrdL, hwrL⟩ := hu_CL_o2_pushZ0 d0' restL
              obtain ⟨rdR, wrR, pR, hhuR, hrdR, hwrR, _⟩ := hu_bumpR 0 hvR
              have ⟨htm0, hdir0⟩ := tm_CL_11 ((([1] : List (Fin 2)) ^ (d0' + 1)) +> encGuardedHalf specL restL) (encGuardedHalf specR R)
              have hcfg_eq : evalStackCfg ⟨.mCL, (.o, d0' + 2) :: restL, R⟩ =
                  (((1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d0' + 1)) +> encGuardedHalf specL restL)) <{{2}} encGuardedHalf specR R) := by
                change (encGuardedHalf specL ((.o, d0' + 2) :: restL) <{{2}} encGuardedHalf specR R) = _
                rw [encL_cons_o (d0' + 2), show d0' + 2 + 1 = 2 + (d0' + 1) by omega,
                  list_pow_add [1] 2 (d0' + 1), append_assoc_lb]; rfl
              have htm : ((evalStackCfg ⟨.mCL, (.o, d0' + 2) :: restL, R⟩) [target_tm]⊢^{2}
                  evalStackCfg ⟨.mDR, pushZ 0 ((.o, d0') :: restL), bumpR 0 R⟩) := by
                rw [hcfg_eq]
                change _ [target_tm]⊢^{2} (encGuardedHalf specL (pushZ 0 ((.o, d0') :: restL)) {{3}}> encGuardedHalf specR (bumpR 0 R))
                rw [encL_pushZ, encL_cons_o, encR_bumpR]; exact htm0
              have hdir : GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, (.o, d0' + 2) :: restL, R⟩) 2 Dir.right := by
                rw [hcfg_eq]; exact hdir0
              refine mkStepSound hvalid_out (2) ?_ (fun h => by nomatch h) (fun _ _ => hdir) (htm)
              refine jblu_flip_LR rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
                (fun _ => Or.inr ?_) (fun _ => ?_)
              · dsimp only
                have hge := blR_bumpR_ge 0 R
                rw [blL_pushZ_cons, bl_cons, bl_cons, blL_o, blL_o]; omega
              · dsimp only; have hge := blR_bumpR_ge 0 R; omega

-- ============================================================================
-- Section 5e: Master Theorems `one_sided_word_stack_step_sound`,
--             `one_sided_word_stack_halt_sound`, & `audit_unbounded_sweep`
-- ============================================================================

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
  intro ⟨m, L, R⟩ s' hv hst
  cases m with
  | mBR0 => exact step_sound_mBR0 hv hst
  | mBR1 => exact step_sound_mBR1 hv hst
  | mDR  => exact step_sound_mDR hv hst
  | mEL  => exact step_sound_mEL hv hst
  | mFL  => exact step_sound_mFL hv hst
  | mCL  => exact step_sound_mCL hv hst

theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none →
      ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)),
        n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone := by
  intro ⟨m, L, R⟩ hv hnone
  have ⟨hhdL, hhdR, hvL, hvR⟩ := (evalValid_iff _).mp hv
  dsimp only at hhdL hhdR hvL hvR
  unfold stepStack at hnone; dsimp only at hnone
  cases m with
  | mBR0 =>
      cases L with
      | nil => nomatch hnone
      | cons fl restL =>
          rcases fl with ⟨tl, dl⟩
          cases tl with
          | z => nomatch hnone
          | w => nomatch hnone
          | o =>
              cases dl with
              | zero => nomatch hnone
              | succ a =>
                  cases R with
                  | nil => nomatch hnone
                  | cons fr restR =>
                      rcases fr with ⟨tr, d⟩
                      cases tr <;> nomatch hnone
  | mBR1 =>
      cases R with
      | nil => nomatch hhdR
      | cons rf restR =>
          rcases rf with ⟨rt0, rd0⟩
          cases rt0 with
          | r10 => cases rd0 <;> nomatch hnone
          | rw => cases rd0 <;> nomatch hnone
          | o =>
              cases restR with
              | nil => nomatch hvR
              | cons rg rest2 =>
                  rcases rg with ⟨rt1, rd1⟩
                  cases rt1 with
                  | o => nomatch hvR
                  | r10 => cases rd1 <;> nomatch hnone
                  | rw => cases rd1 <;> nomatch hnone
  | mDR =>
      cases L with
      | nil =>
          cases R with
          | nil => nomatch hnone
          | cons rf restR =>
              rcases rf with ⟨rt0, rd0⟩
              cases rt0 with
              | o => nomatch hnone
              | r10 => cases rd0 <;> nomatch hnone
              | rw => cases rd0 <;> nomatch hnone
      | cons l0 lRest =>
          cases R with
          | nil => nomatch hnone
          | cons rf restR =>
              rcases rf with ⟨rt0, rd0⟩
              cases rt0 with
              | r10 => cases rd0 <;> nomatch hnone
              | rw => cases rd0 <;> nomatch hnone
              | o =>
                  cases restR with
                  | nil => nomatch hvR
                  | cons rg rest2 =>
                      rcases rg with ⟨rt1, rd1⟩
                      cases rt1 with
                      | o => nomatch hvR
                      | r10 => cases rd1 <;> nomatch hnone
                      | rw => cases rd1 <;> nomatch hnone
  | mEL =>
      cases L with
      | nil => nomatch hnone
      | cons f restL =>
          rcases f with ⟨t0, d0⟩
          cases t0 with
          | o =>
              -- True raw-TM halt in `0` steps (`E1 -> ---`)!
              refine ⟨0, evalStackCfg ⟨.mEL, (.o, d0) :: restL, R⟩, by omega, mstep_0 _, ?_⟩
              have hst_none : step target_tm (evalStackCfg ⟨.mEL, (.o, d0) :: restL, R⟩) = none := by
                change step target_tm (encGuardedHalf specL ((.o, d0) :: restL) <{{4}} encGuardedHalf specR R) = none
                rw [encL_cons_o, lb_pow_1_succ, headLeft_cons]
                exact raw_E1 _ _
              rw [hst_none]; rfl
          | w => cases d0 <;> nomatch hnone
          | z =>
              match d0 with
              | 0 =>
                  obtain ⟨a, r3, hr, _⟩ := validL_cons_z_inv hvL
                  rw [hr] at hnone; nomatch hnone
              | 1 => nomatch hnone
              | 2 => nomatch hnone
              | 3 =>
                  obtain ⟨a, r3, hr, _⟩ := validL_cons_z_inv hvL
                  rw [hr] at hnone; nomatch hnone
              | 4 => nomatch hnone
              | _ + 5 => nomatch hnone
  | mFL =>
      cases L with
      | nil => nomatch hnone
      | cons f restL =>
          rcases f with ⟨t0, d0⟩
          cases t0 with
          | w => nomatch hnone
          | o => nomatch hnone
          | z =>
              match d0 with
              | 0 =>
                  obtain ⟨a, r3, hr, _⟩ := validL_cons_z_inv hvL
                  rw [hr] at hnone; nomatch hnone
              | 1 => nomatch hnone
              | _ + 2 => nomatch hnone
  | mCL =>
      cases L with
      | nil => nomatch hnone
      | cons f restL =>
          rcases f with ⟨t0, d0⟩
          cases t0 with
          | w =>
              cases d0 with
              | succ _ => nomatch hnone
              | zero =>
                  cases restL with
                  | nil => nomatch hnone
                  | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> nomatch hnone
          | z =>
              match d0 with
              | 0 => nomatch hnone
              | 1 =>
                  obtain ⟨a, r3, hr, _⟩ := validL_cons_z_inv hvL
                  rw [hr] at hnone; nomatch hnone
              | 2 => nomatch hnone
              | _ + 3 => nomatch hnone
          | o =>
              match d0 with
              | 0 =>
                  cases restL with
                  | nil => nomatch hnone
                  | cons g rest2 =>
                      rcases g with ⟨tg, dg⟩
                      cases tg with
                      | o => nomatch hvL
                      | w =>
                          -- True raw-TM halt in `2` steps (`C1 -> D0 -> E1 -> ---`)!
                          set cfg_h : Cfg (Fin 2) (Fin 6) :=
                            ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                              ((([0, 1, 1, 1, 1, 1] : List (Fin 2)) ^ dg) +> encGuardedHalf specL rest2)) <{{(4 : Fin 6)}}
                              ((1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR R)))
                          refine ⟨2, cfg_h, by omega, ?_, ?_⟩
                          · change (encGuardedHalf specL ((.o, 0) :: (.w, dg) :: rest2) <{{2}} encGuardedHalf specR R) [target_tm]⊢^{2} cfg_h
                            rw [encL_cons_o, encL_cons_w, lb_pow_w_succ]
                            exact tm_CL_10 _ (encGuardedHalf specR R)
                          · have hst_none : step target_tm cfg_h = none := by
                              dsimp only [cfg_h]; rw [headLeft_cons]; exact raw_E1 _ _
                            rw [hst_none]; rfl
                      | z =>
                          cases dg with
                          | zero => nomatch hnone
                          | succ z =>
                              obtain ⟨a, r3, hr, hvo⟩ := validL_cons_z_inv (validL_tail hvL)
                              rw [hr] at hnone
                              cases z with
                              | zero =>
                                  change stepEL (pushZ 0 ((.o, a) :: r3)) (bumpR 1 R) = none at hnone
                                  rw [stepEL_pushZ0_o a hvo (bumpR 1 R)] at hnone
                                  nomatch hnone
                              | succ z' =>
                                  match z' with
                                  | 0 | 1 | 2 | 3 | _ + 4 => nomatch hnone
              | 1 =>
                  cases restL with
                  | cons _ _ => nomatch hnone
                  | nil =>
                      cases R with
                      | nil => nomatch hhdR
                      | cons rf restR =>
                          rcases rf with ⟨rt0, rd0⟩
                          cases rt0 with
                          | r10 => cases rd0 <;> nomatch hnone
                          | rw => cases rd0 <;> nomatch hnone
                          | o =>
                              cases restR with
                              | nil => nomatch hvR
                              | cons rg rest2 =>
                                  rcases rg with ⟨rt1, rd1⟩
                                  cases rt1 with
                                  | o => nomatch hvR
                                  | r10 => cases rd1 <;> nomatch hnone
                                  | rw => cases rd1 <;> nomatch hnone
              | _ + 2 => nomatch hnone

private lemma specL_word_inj : Function.Injective specL.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | nomatch h

private lemma specR_word_inj : Function.Injective specR.word := by
  intro a b h; cases a <;> cases b <;> first | rfl | nomatch h

private lemma audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mBR0, .mBR1, .mDR, .mFL, .mCL, .mEL], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.z, .o, .w], [.o, .r10, .rw],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t; cases t <;> decide
  · intro t; cases t <;> decide

private lemma audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mBR0 => exact ⟨1, [], [0], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mBR1 => exact ⟨1, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mDR  => exact ⟨3, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mFL  => exact ⟨5, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mCL  => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mEL  => exact ⟨4, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

private lemma audit_frame_hygiene :
    ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hv
  have ⟨_, _, hvL, hvR⟩ := (evalValid_iff s).mp hv
  exact ⟨merged_L hvL, merged_R hvR, noAdjStride0_L s.L, noAdjStride0_R s.R,
    noTripleCommute_L hvL, noTripleCommute_R hvR, noAdjNonPrim_L hvL, noAdjNonPrim_R hvR,
    no3Distinct_L s.L, no3Distinct_R s.R, anchored_L hvL, anchored_R hvR⟩

private lemma audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨0, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m <;> intro h <;> nomatch h

private def depthLPair : ℕ → List (TokL × ℕ)
  | 0 => [(.o, 0)]
  | k + 1 => (.o, 0) :: (.w, 0) :: depthLPair k

private lemma validL_depthLPair : ∀ k : ℕ, validL (depthLPair k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      change validL ((.w, 0) :: (.o, 0) :: (.w, 0) :: depthLPair k) = true
      change validL (depthLPair (k + 1)) = true
      exact validL_depthLPair (k + 1)

private lemma length_depthLPair : ∀ k : ℕ, (depthLPair k).length = 2 * k + 1
  | 0 => rfl
  | k + 1 => by change (depthLPair k).length + 2 = 2 * (k + 1) + 1; rw [length_depthLPair k]; omega

private lemma audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mDR, depthLPair D, []⟩, fun D => ?_⟩
  have hhd : headL .mDR (depthLPair D) = true := by cases D <;> rfl
  refine ⟨(evalValid_iff _).mpr ⟨hhd, rfl, validL_depthLPair D, rfl⟩, ?_⟩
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
  refine ⟨fun D => ⟨.mFL, [(.w, D)], [(.r10, 0)]⟩, fun D => ?_⟩
  dsimp only
  have hval : evalOneSidedValid guardSpec ⟨.mFL, [(.w, D)], [(.r10, 0)]⟩ = true := rfl
  have hneR : ([(.r10, 0)] : List (TokR × ℕ)) ≠ [] := fun h => by nomatch h
  have ⟨_, _, hencR_out, hblR_lt, ⟨rdR, wrR, pR, hhuR, hrdR, hwrR⟩⟩ :=
    mFL_w_R_props D hneR (rfl : validR [(.r10, 0)] = true)
  have hhuL : HalfUpdate specL [(.w, D)] [] (6 * (D + 1)) 0 false := by
    have h := hu_pop_head specL (.w, D) []; rw [blL_w] at h; exact h
  have htm : ((evalStackCfg ⟨.mFL, [(.w, D)], [(.r10, 0)]⟩) [target_tm]⊢^{6 * (D + 1)}
      evalStackCfg ⟨.mFL, [], mFLOutR D [(.r10, 0)]⟩) := by
    change (encGuardedHalf specL [(.w, D)] <{{5}} encGuardedHalf specR [(.r10, 0)])
      [target_tm]⊢^{6 * (D + 1)}
      (encGuardedHalf specL [] <{{5}} encGuardedHalf specR (mFLOutR D [(.r10, 0)]))
    rw [encL_cons_w, hencR_out]
    exact sweep_FL_w_raw (D + 1) (encGuardedHalf specL []) (encGuardedHalf specR [(.r10, 0)])
  have hjblu : UnifiedJBLU specL specR (modeIsRight StackMode.mFL) (modeIsRight StackMode.mFL)
      (gsEffCushionLen specL (modePfxL StackMode.mFL) [(.w, D)])
      (gsEffCushionLen specR (modePfxR StackMode.mFL) [(.r10, 0)])
      (gsEffCushionLen specL (modePfxL StackMode.mFL) [])
      (gsEffCushionLen specR (modePfxR StackMode.mFL) (mFLOutR D [(.r10, 0)]))
      [(.w, D)] [] [(.r10, 0)] (mFLOutR D [(.r10, 0)]) (6 * (D + 1)) :=
    jblu_same_L rfl rfl (by omega) hhuL hhuR (by omega) (by omega)
      (Nat.le_of_lt hblR_lt) (fun _ => hblR_lt)
  refine ⟨hval, ⟨⟨.mFL, [], mFLOutR D [(.r10, 0)]⟩, ⟨6 * (D + 1), rfl, by omega, hjblu, ?_, ?_, htm, ?_⟩⟩⟩
  · intro h; nomatch h
  · intro _ h; nomatch h
  · exact Or.inl ⟨[(.w, D)], [], [], rfl, rfl, by simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blL_w]; omega⟩

-- ============================================================================
-- Section 6: Blank-Tape Entry & Verified 704-Step Macro Orbit
-- ============================================================================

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
  ⟨.mBR0, [(.o, 0)], []⟩
private def s_1 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 0)], [(.r10, 0)]⟩
private def s_2 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [], [(.o, 1), (.r10, 0)]⟩
private def s_3 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0)], [(.o, 5), (.r10, 0)]⟩
private def s_6 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.w, 0), (.o, 0)], [(.o, 0), (.r10, 0)]⟩
private def s_8 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.o, 5)], [(.o, 2), (.r10, 0)]⟩
private def s_10 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0)], [(.o, 0), (.r10, 2), (.o, 2), (.r10, 0)]⟩
private def s_24 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.z, 2), (.o, 3), (.z, 1), (.o, 6)], [(.r10, 0)]⟩
private def s_34 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0)], [(.o, 4), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_48 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.z, 9), (.o, 6)], [(.o, 9), (.r10, 0)]⟩
private def s_62 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 8), (.w, 0), (.o, 1)], [(.o, 0), (.r10, 3), (.o, 2), (.r10, 0)]⟩
private def s_76 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 6), (.w, 0), (.o, 1)], [(.o, 0), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 0), (.o, 2), (.r10, 0)]⟩
private def s_90 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 6), (.w, 0), (.o, 1)], [(.o, 10), (.rw, 0), (.r10, 0), (.o, 2), (.r10, 0)]⟩
private def s_104 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR0, [(.o, 17), (.z, 6), (.o, 4), (.w, 0), (.o, 1)], []⟩
private def s_118 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.z, 3), (.o, 6), (.z, 2), (.o, 4), (.w, 0), (.o, 1)], [(.o, 0), (.r10, 3), (.o, 2), (.r10, 0)]⟩
private def s_132 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0)], [(.o, 6), (.r10, 0), (.rw, 0), (.o, 7), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 1), (.o, 2), (.r10, 0)]⟩
private def s_146 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.z, 3), (.o, 0), (.z, 4), (.o, 4), (.w, 0), (.o, 1)], [(.o, 0), (.r10, 2), (.o, 3), (.rw, 0), (.o, 2), (.r10, 0)]⟩
private def s_160 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0)], [(.o, 0), (.r10, 2), (.rw, 0), (.o, 7), (.r10, 0), (.o, 5), (.r10, 0), (.o, 3), (.rw, 0), (.o, 2), (.r10, 0)]⟩
private def s_174 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.w, 0), (.o, 5), (.z, 6), (.o, 4), (.w, 0), (.o, 1)], [(.o, 5), (.rw, 0), (.o, 2), (.r10, 0)]⟩
private def s_188 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 5), (.z, 4), (.o, 10), (.z, 6), (.o, 4), (.w, 0), (.o, 1)], [(.o, 0), (.r10, 1), (.o, 2), (.r10, 0)]⟩
private def s_202 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 7)], [(.o, 0), (.r10, 4), (.o, 3), (.rw, 0), (.r10, 0), (.o, 3), (.rw, 0), (.o, 8), (.r10, 0)]⟩
private def s_216 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.z, 3), (.o, 0)], [(.o, 0), (.r10, 0), (.o, 9), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 0), (.o, 3), (.rw, 0), (.o, 8), (.r10, 0)]⟩
private def s_230 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.z, 0), (.o, 0), (.z, 8), (.o, 6)], [(.o, 1), (.r10, 0), (.o, 5), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 0), (.o, 3), (.rw, 0), (.o, 8), (.r10, 0)]⟩
private def s_244 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 2), (.z, 2), (.o, 12), (.z, 6), (.o, 6)], [(.o, 0), (.r10, 0), (.o, 9), (.rw, 0), (.o, 8), (.r10, 0)]⟩
private def s_258 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.z, 3), (.o, 0), (.z, 4), (.o, 6)], [(.o, 0), (.r10, 3), (.rw, 0), (.r10, 6), (.o, 14), (.r10, 0)]⟩
private def s_272 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0)], [(.o, 0), (.r10, 2), (.o, 7), (.r10, 0), (.o, 3), (.rw, 1), (.r10, 6), (.o, 14), (.r10, 0)]⟩
private def s_286 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.z, 6), (.o, 6)], [(.r10, 4), (.o, 5), (.rw, 0), (.r10, 6), (.o, 14), (.r10, 0)]⟩
private def s_300 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.z, 3), (.o, 0), (.w, 0), (.o, 1)], [(.o, 0), (.r10, 0), (.o, 5), (.r10, 0), (.o, 5), (.rw, 0), (.r10, 6), (.o, 14), (.r10, 0)]⟩
private def s_314 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0), (.z, 6), (.o, 6)], [(.o, 10), (.r10, 0), (.o, 5), (.rw, 0), (.r10, 6), (.o, 14), (.r10, 0)]⟩
private def s_328 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.z, 4), (.o, 10), (.z, 6), (.o, 6)], [(.o, 9), (.rw, 0), (.r10, 3), (.o, 14), (.r10, 0)]⟩
private def s_342 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 2), (.z, 4), (.o, 6)], [(.o, 0), (.r10, 3), (.o, 5), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 1), (.o, 14), (.r10, 0)]⟩
private def s_356 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.o, 1)], [(.r10, 1), (.o, 7), (.r10, 0), (.o, 5), (.r10, 0), (.o, 5), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 1), (.o, 14), (.r10, 0)]⟩
private def s_370 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 12), (.z, 6), (.o, 6)], [(.o, 6), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 1), (.o, 14), (.r10, 0)]⟩
private def s_384 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR0, [(.o, 14), (.z, 2), (.o, 10), (.z, 6), (.o, 6)], [(.o, 3), (.rw, 0), (.r10, 1), (.o, 14), (.r10, 0)]⟩
private def s_398 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0), (.w, 0), (.o, 7), (.z, 2), (.o, 10), (.z, 6), (.o, 6)], [(.o, 12), (.r10, 0), (.o, 14), (.r10, 0)]⟩
private def s_412 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.z, 0), (.o, 0), (.z, 11), (.o, 12), (.w, 0), (.o, 7), (.z, 2), (.o, 10), (.z, 6), (.o, 6)], [(.o, 1), (.r10, 0), (.o, 2), (.r10, 0)]⟩
private def s_426 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.z, 7), (.o, 12), (.w, 0), (.o, 7), (.z, 2), (.o, 10), (.z, 6), (.o, 6)], [(.o, 3), (.rw, 0), (.r10, 0), (.o, 2), (.r10, 0)]⟩
private def s_440 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.w, 0), (.o, 1), (.z, 1), (.o, 12), (.w, 0), (.o, 7), (.z, 2), (.o, 10), (.z, 6), (.o, 6)], [(.o, 7), (.r10, 0), (.o, 2), (.r10, 0)]⟩
private def s_454 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0), (.w, 0), (.o, 1), (.z, 1), (.o, 12), (.w, 0), (.o, 7), (.z, 2), (.o, 10), (.z, 6), (.o, 6)], [(.o, 4), (.rw, 0), (.o, 2), (.r10, 0)]⟩
private def s_468 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.z, 3), (.o, 11), (.z, 2), (.o, 10), (.z, 6), (.o, 6)], [(.o, 0), (.r10, 4), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_482 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 0)], [(.o, 0), (.r10, 5), (.o, 3), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 2), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_496 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.o, 8)], [(.o, 4), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 2), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_510 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR0, [(.o, 14), (.w, 0), (.o, 1)], [(.o, 3), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 2), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_524 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0), (.w, 0), (.o, 7), (.w, 0), (.o, 1)], [(.o, 12), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 2), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_538 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.z, 2), (.o, 12), (.w, 0), (.o, 7), (.w, 0), (.o, 1)], [(.o, 15), (.rw, 0), (.r10, 2), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_552 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.z, 0), (.o, 0)], [(.rw, 1), (.r10, 3), (.rw, 0), (.r10, 3), (.rw, 0), (.r10, 6), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_566 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.z, 0), (.o, 0)], [(.rw, 1), (.o, 3), (.rw, 0), (.r10, 0), (.rw, 0), (.r10, 3), (.rw, 0), (.r10, 6), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_580 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0), (.z, 2), (.o, 4), (.w, 0), (.o, 1)], [(.o, 0), (.r10, 1), (.o, 5), (.rw, 0), (.r10, 3), (.rw, 0), (.r10, 6), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_594 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.z, 0), (.o, 0)], [(.rw, 2), (.r10, 4), (.o, 3), (.rw, 0), (.r10, 1), (.rw, 0), (.r10, 6), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_608 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.z, 0), (.o, 0)], [(.rw, 2), (.o, 3), (.rw, 0), (.r10, 1), (.o, 3), (.rw, 0), (.r10, 1), (.rw, 0), (.r10, 6), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_622 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR1, [(.o, 0), (.z, 2), (.o, 4), (.w, 1), (.o, 1)], [(.o, 0), (.r10, 1), (.o, 5), (.r10, 0), (.o, 3), (.rw, 0), (.r10, 1), (.rw, 0), (.r10, 6), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_636 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.z, 4), (.o, 12), (.w, 2), (.o, 1)], [(.r10, 1), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 6), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_650 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.w, 0), (.o, 7), (.w, 2), (.o, 1)], [(.r10, 5), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_664 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.w, 3), (.o, 1)], [(.rw, 0), (.r10, 1), (.rw, 0), (.r10, 3), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_678 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.w, 3), (.o, 1)], [(.o, 5), (.rw, 0), (.r10, 0), (.rw, 0), (.r10, 3), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_692 : GuardedStackState StackMode TokL TokR :=
  ⟨.mDR, [(.w, 0), (.o, 9), (.w, 3), (.o, 1)], [(.rw, 0), (.r10, 2), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_694 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.w, 3), (.o, 1)], [(.r10, 6), (.o, 3), (.rw, 0), (.r10, 1), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_695 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.o, 1)], [(.r10, 1), (.rw, 3), (.r10, 4), (.o, 3), (.rw, 0), (.r10, 1), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_703 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR0, [(.o, 8)], [(.rw, 3), (.r10, 4), (.o, 3), (.rw, 0), (.r10, 1), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩
private def s_704 : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR0, [(.o, 6), (.w, 3), (.o, 1)], [(.r10, 4), (.o, 3), (.rw, 0), (.r10, 1), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3), (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)]⟩

private lemma hop_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := rfl
private lemma hop_1_2 : iterGuardedStack stepStack 1 s_1 = some s_2 := rfl
private lemma hop_2_3 : iterGuardedStack stepStack 1 s_2 = some s_3 := rfl
private lemma hop_3_6 : iterGuardedStack stepStack 3 s_3 = some s_6 := rfl
private lemma hop_6_8 : iterGuardedStack stepStack 2 s_6 = some s_8 := rfl
private lemma hop_8_10 : iterGuardedStack stepStack 2 s_8 = some s_10 := rfl
private lemma hop_10_24 : iterGuardedStack stepStack 14 s_10 = some s_24 := rfl
private lemma hop_24_34 : iterGuardedStack stepStack 10 s_24 = some s_34 := rfl
private lemma hop_34_48 : iterGuardedStack stepStack 14 s_34 = some s_48 := rfl
private lemma hop_48_62 : iterGuardedStack stepStack 14 s_48 = some s_62 := rfl
private lemma hop_62_76 : iterGuardedStack stepStack 14 s_62 = some s_76 := rfl
private lemma hop_76_90 : iterGuardedStack stepStack 14 s_76 = some s_90 := rfl
private lemma hop_90_104 : iterGuardedStack stepStack 14 s_90 = some s_104 := rfl
private lemma hop_104_118 : iterGuardedStack stepStack 14 s_104 = some s_118 := rfl
private lemma hop_118_132 : iterGuardedStack stepStack 14 s_118 = some s_132 := rfl
private lemma hop_132_146 : iterGuardedStack stepStack 14 s_132 = some s_146 := rfl
private lemma hop_146_160 : iterGuardedStack stepStack 14 s_146 = some s_160 := rfl
private lemma hop_160_174 : iterGuardedStack stepStack 14 s_160 = some s_174 := rfl
private lemma hop_174_188 : iterGuardedStack stepStack 14 s_174 = some s_188 := rfl
private lemma hop_188_202 : iterGuardedStack stepStack 14 s_188 = some s_202 := rfl
private lemma hop_202_216 : iterGuardedStack stepStack 14 s_202 = some s_216 := rfl
private lemma hop_216_230 : iterGuardedStack stepStack 14 s_216 = some s_230 := rfl
private lemma hop_230_244 : iterGuardedStack stepStack 14 s_230 = some s_244 := rfl
private lemma hop_244_258 : iterGuardedStack stepStack 14 s_244 = some s_258 := rfl
private lemma hop_258_272 : iterGuardedStack stepStack 14 s_258 = some s_272 := rfl
private lemma hop_272_286 : iterGuardedStack stepStack 14 s_272 = some s_286 := rfl
private lemma hop_286_300 : iterGuardedStack stepStack 14 s_286 = some s_300 := rfl
private lemma hop_300_314 : iterGuardedStack stepStack 14 s_300 = some s_314 := rfl
private lemma hop_314_328 : iterGuardedStack stepStack 14 s_314 = some s_328 := rfl
private lemma hop_328_342 : iterGuardedStack stepStack 14 s_328 = some s_342 := rfl
private lemma hop_342_356 : iterGuardedStack stepStack 14 s_342 = some s_356 := rfl
private lemma hop_356_370 : iterGuardedStack stepStack 14 s_356 = some s_370 := rfl
private lemma hop_370_384 : iterGuardedStack stepStack 14 s_370 = some s_384 := rfl
private lemma hop_384_398 : iterGuardedStack stepStack 14 s_384 = some s_398 := rfl
private lemma hop_398_412 : iterGuardedStack stepStack 14 s_398 = some s_412 := rfl
private lemma hop_412_426 : iterGuardedStack stepStack 14 s_412 = some s_426 := rfl
private lemma hop_426_440 : iterGuardedStack stepStack 14 s_426 = some s_440 := rfl
private lemma hop_440_454 : iterGuardedStack stepStack 14 s_440 = some s_454 := rfl
private lemma hop_454_468 : iterGuardedStack stepStack 14 s_454 = some s_468 := rfl
private lemma hop_468_482 : iterGuardedStack stepStack 14 s_468 = some s_482 := rfl
private lemma hop_482_496 : iterGuardedStack stepStack 14 s_482 = some s_496 := rfl
private lemma hop_496_510 : iterGuardedStack stepStack 14 s_496 = some s_510 := rfl
private lemma hop_510_524 : iterGuardedStack stepStack 14 s_510 = some s_524 := rfl
private lemma hop_524_538 : iterGuardedStack stepStack 14 s_524 = some s_538 := rfl
private lemma hop_538_552 : iterGuardedStack stepStack 14 s_538 = some s_552 := rfl
private lemma hop_552_566 : iterGuardedStack stepStack 14 s_552 = some s_566 := rfl
private lemma hop_566_580 : iterGuardedStack stepStack 14 s_566 = some s_580 := rfl
private lemma hop_580_594 : iterGuardedStack stepStack 14 s_580 = some s_594 := rfl
private lemma hop_594_608 : iterGuardedStack stepStack 14 s_594 = some s_608 := rfl
private lemma hop_608_622 : iterGuardedStack stepStack 14 s_608 = some s_622 := rfl
private lemma hop_622_636 : iterGuardedStack stepStack 14 s_622 = some s_636 := rfl
private lemma hop_636_650 : iterGuardedStack stepStack 14 s_636 = some s_650 := rfl
private lemma hop_650_664 : iterGuardedStack stepStack 14 s_650 = some s_664 := rfl
private lemma hop_664_678 : iterGuardedStack stepStack 14 s_664 = some s_678 := rfl
private lemma hop_678_692 : iterGuardedStack stepStack 14 s_678 = some s_692 := rfl
private lemma hop_692_694 : iterGuardedStack stepStack 2 s_692 = some s_694 := rfl
private lemma hop_694_703 : iterGuardedStack stepStack 9 s_694 = some s_703 := rfl

private lemma orb_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := hop_0_1
private lemma orb_2 : iterGuardedStack stepStack 2 s₀ = some s_2 :=
  iterStack_trans_eq 1 1 2 s₀ s_1 s_2 rfl orb_1 hop_1_2
private lemma orb_3 : iterGuardedStack stepStack 3 s₀ = some s_3 :=
  iterStack_trans_eq 2 1 3 s₀ s_2 s_3 rfl orb_2 hop_2_3
private lemma orb_6 : iterGuardedStack stepStack 6 s₀ = some s_6 :=
  iterStack_trans_eq 3 3 6 s₀ s_3 s_6 rfl orb_3 hop_3_6
private lemma orb_8 : iterGuardedStack stepStack 8 s₀ = some s_8 :=
  iterStack_trans_eq 6 2 8 s₀ s_6 s_8 rfl orb_6 hop_6_8
private lemma orb_10 : iterGuardedStack stepStack 10 s₀ = some s_10 :=
  iterStack_trans_eq 8 2 10 s₀ s_8 s_10 rfl orb_8 hop_8_10
private lemma orb_24 : iterGuardedStack stepStack 24 s₀ = some s_24 :=
  iterStack_trans_eq 10 14 24 s₀ s_10 s_24 rfl orb_10 hop_10_24
private lemma orb_34 : iterGuardedStack stepStack 34 s₀ = some s_34 :=
  iterStack_trans_eq 24 10 34 s₀ s_24 s_34 rfl orb_24 hop_24_34
private lemma orb_48 : iterGuardedStack stepStack 48 s₀ = some s_48 :=
  iterStack_trans_eq 34 14 48 s₀ s_34 s_48 rfl orb_34 hop_34_48
private lemma orb_62 : iterGuardedStack stepStack 62 s₀ = some s_62 :=
  iterStack_trans_eq 48 14 62 s₀ s_48 s_62 rfl orb_48 hop_48_62
private lemma orb_76 : iterGuardedStack stepStack 76 s₀ = some s_76 :=
  iterStack_trans_eq 62 14 76 s₀ s_62 s_76 rfl orb_62 hop_62_76
private lemma orb_90 : iterGuardedStack stepStack 90 s₀ = some s_90 :=
  iterStack_trans_eq 76 14 90 s₀ s_76 s_90 rfl orb_76 hop_76_90
private lemma orb_104 : iterGuardedStack stepStack 104 s₀ = some s_104 :=
  iterStack_trans_eq 90 14 104 s₀ s_90 s_104 rfl orb_90 hop_90_104
private lemma orb_118 : iterGuardedStack stepStack 118 s₀ = some s_118 :=
  iterStack_trans_eq 104 14 118 s₀ s_104 s_118 rfl orb_104 hop_104_118
private lemma orb_132 : iterGuardedStack stepStack 132 s₀ = some s_132 :=
  iterStack_trans_eq 118 14 132 s₀ s_118 s_132 rfl orb_118 hop_118_132
private lemma orb_146 : iterGuardedStack stepStack 146 s₀ = some s_146 :=
  iterStack_trans_eq 132 14 146 s₀ s_132 s_146 rfl orb_132 hop_132_146
private lemma orb_160 : iterGuardedStack stepStack 160 s₀ = some s_160 :=
  iterStack_trans_eq 146 14 160 s₀ s_146 s_160 rfl orb_146 hop_146_160
private lemma orb_174 : iterGuardedStack stepStack 174 s₀ = some s_174 :=
  iterStack_trans_eq 160 14 174 s₀ s_160 s_174 rfl orb_160 hop_160_174
private lemma orb_188 : iterGuardedStack stepStack 188 s₀ = some s_188 :=
  iterStack_trans_eq 174 14 188 s₀ s_174 s_188 rfl orb_174 hop_174_188
private lemma orb_202 : iterGuardedStack stepStack 202 s₀ = some s_202 :=
  iterStack_trans_eq 188 14 202 s₀ s_188 s_202 rfl orb_188 hop_188_202
private lemma orb_216 : iterGuardedStack stepStack 216 s₀ = some s_216 :=
  iterStack_trans_eq 202 14 216 s₀ s_202 s_216 rfl orb_202 hop_202_216
private lemma orb_230 : iterGuardedStack stepStack 230 s₀ = some s_230 :=
  iterStack_trans_eq 216 14 230 s₀ s_216 s_230 rfl orb_216 hop_216_230
private lemma orb_244 : iterGuardedStack stepStack 244 s₀ = some s_244 :=
  iterStack_trans_eq 230 14 244 s₀ s_230 s_244 rfl orb_230 hop_230_244
private lemma orb_258 : iterGuardedStack stepStack 258 s₀ = some s_258 :=
  iterStack_trans_eq 244 14 258 s₀ s_244 s_258 rfl orb_244 hop_244_258
private lemma orb_272 : iterGuardedStack stepStack 272 s₀ = some s_272 :=
  iterStack_trans_eq 258 14 272 s₀ s_258 s_272 rfl orb_258 hop_258_272
private lemma orb_286 : iterGuardedStack stepStack 286 s₀ = some s_286 :=
  iterStack_trans_eq 272 14 286 s₀ s_272 s_286 rfl orb_272 hop_272_286
private lemma orb_300 : iterGuardedStack stepStack 300 s₀ = some s_300 :=
  iterStack_trans_eq 286 14 300 s₀ s_286 s_300 rfl orb_286 hop_286_300
private lemma orb_314 : iterGuardedStack stepStack 314 s₀ = some s_314 :=
  iterStack_trans_eq 300 14 314 s₀ s_300 s_314 rfl orb_300 hop_300_314
private lemma orb_328 : iterGuardedStack stepStack 328 s₀ = some s_328 :=
  iterStack_trans_eq 314 14 328 s₀ s_314 s_328 rfl orb_314 hop_314_328
private lemma orb_342 : iterGuardedStack stepStack 342 s₀ = some s_342 :=
  iterStack_trans_eq 328 14 342 s₀ s_328 s_342 rfl orb_328 hop_328_342
private lemma orb_356 : iterGuardedStack stepStack 356 s₀ = some s_356 :=
  iterStack_trans_eq 342 14 356 s₀ s_342 s_356 rfl orb_342 hop_342_356
private lemma orb_370 : iterGuardedStack stepStack 370 s₀ = some s_370 :=
  iterStack_trans_eq 356 14 370 s₀ s_356 s_370 rfl orb_356 hop_356_370
private lemma orb_384 : iterGuardedStack stepStack 384 s₀ = some s_384 :=
  iterStack_trans_eq 370 14 384 s₀ s_370 s_384 rfl orb_370 hop_370_384
private lemma orb_398 : iterGuardedStack stepStack 398 s₀ = some s_398 :=
  iterStack_trans_eq 384 14 398 s₀ s_384 s_398 rfl orb_384 hop_384_398
private lemma orb_412 : iterGuardedStack stepStack 412 s₀ = some s_412 :=
  iterStack_trans_eq 398 14 412 s₀ s_398 s_412 rfl orb_398 hop_398_412
private lemma orb_426 : iterGuardedStack stepStack 426 s₀ = some s_426 :=
  iterStack_trans_eq 412 14 426 s₀ s_412 s_426 rfl orb_412 hop_412_426
private lemma orb_440 : iterGuardedStack stepStack 440 s₀ = some s_440 :=
  iterStack_trans_eq 426 14 440 s₀ s_426 s_440 rfl orb_426 hop_426_440
private lemma orb_454 : iterGuardedStack stepStack 454 s₀ = some s_454 :=
  iterStack_trans_eq 440 14 454 s₀ s_440 s_454 rfl orb_440 hop_440_454
private lemma orb_468 : iterGuardedStack stepStack 468 s₀ = some s_468 :=
  iterStack_trans_eq 454 14 468 s₀ s_454 s_468 rfl orb_454 hop_454_468
private lemma orb_482 : iterGuardedStack stepStack 482 s₀ = some s_482 :=
  iterStack_trans_eq 468 14 482 s₀ s_468 s_482 rfl orb_468 hop_468_482
private lemma orb_496 : iterGuardedStack stepStack 496 s₀ = some s_496 :=
  iterStack_trans_eq 482 14 496 s₀ s_482 s_496 rfl orb_482 hop_482_496
private lemma orb_510 : iterGuardedStack stepStack 510 s₀ = some s_510 :=
  iterStack_trans_eq 496 14 510 s₀ s_496 s_510 rfl orb_496 hop_496_510
private lemma orb_524 : iterGuardedStack stepStack 524 s₀ = some s_524 :=
  iterStack_trans_eq 510 14 524 s₀ s_510 s_524 rfl orb_510 hop_510_524
private lemma orb_538 : iterGuardedStack stepStack 538 s₀ = some s_538 :=
  iterStack_trans_eq 524 14 538 s₀ s_524 s_538 rfl orb_524 hop_524_538
private lemma orb_552 : iterGuardedStack stepStack 552 s₀ = some s_552 :=
  iterStack_trans_eq 538 14 552 s₀ s_538 s_552 rfl orb_538 hop_538_552
private lemma orb_566 : iterGuardedStack stepStack 566 s₀ = some s_566 :=
  iterStack_trans_eq 552 14 566 s₀ s_552 s_566 rfl orb_552 hop_552_566
private lemma orb_580 : iterGuardedStack stepStack 580 s₀ = some s_580 :=
  iterStack_trans_eq 566 14 580 s₀ s_566 s_580 rfl orb_566 hop_566_580
private lemma orb_594 : iterGuardedStack stepStack 594 s₀ = some s_594 :=
  iterStack_trans_eq 580 14 594 s₀ s_580 s_594 rfl orb_580 hop_580_594
private lemma orb_608 : iterGuardedStack stepStack 608 s₀ = some s_608 :=
  iterStack_trans_eq 594 14 608 s₀ s_594 s_608 rfl orb_594 hop_594_608
private lemma orb_622 : iterGuardedStack stepStack 622 s₀ = some s_622 :=
  iterStack_trans_eq 608 14 622 s₀ s_608 s_622 rfl orb_608 hop_608_622
private lemma orb_636 : iterGuardedStack stepStack 636 s₀ = some s_636 :=
  iterStack_trans_eq 622 14 636 s₀ s_622 s_636 rfl orb_622 hop_622_636
private lemma orb_650 : iterGuardedStack stepStack 650 s₀ = some s_650 :=
  iterStack_trans_eq 636 14 650 s₀ s_636 s_650 rfl orb_636 hop_636_650
private lemma orb_664 : iterGuardedStack stepStack 664 s₀ = some s_664 :=
  iterStack_trans_eq 650 14 664 s₀ s_650 s_664 rfl orb_650 hop_650_664
private lemma orb_678 : iterGuardedStack stepStack 678 s₀ = some s_678 :=
  iterStack_trans_eq 664 14 678 s₀ s_664 s_678 rfl orb_664 hop_664_678
private lemma orb_692 : iterGuardedStack stepStack 692 s₀ = some s_692 :=
  iterStack_trans_eq 678 14 692 s₀ s_678 s_692 rfl orb_678 hop_678_692
private lemma orb_694 : iterGuardedStack stepStack 694 s₀ = some s_694 :=
  iterStack_trans_eq 692 2 694 s₀ s_692 s_694 rfl orb_692 hop_692_694
private lemma orb_703 : iterGuardedStack stepStack 703 s₀ = some s_703 :=
  iterStack_trans_eq 694 9 703 s₀ s_694 s_703 rfl orb_694 hop_694_703

theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨1, by decide, ?_⟩
  change step target_tm (init []) = some (evalStackCfg s₀)
  have h0 : step target_tm (init []) = some (((1 : Fin 2) >> default) {{1}}> default) := rfl
  have hs0 : evalStackCfg s₀ = (((1 : Fin 2) >> default) {{1}}> default) := by
    change ((encGuardedHalf specL [(.o, 0)]) {{1}}> ((0 : Fin 2) >> encGuardedHalf specR [])) = _
    rw [encL_cons_o, encL_nil, encR_nil, zero_cons_default]; rfl
  rw [hs0]; exact h0

private lemma orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨10, 34, s_10, s_34, by decide, by decide, by decide, orb_10, orb_34,
    by decide, by decide, by decide⟩

private lemma orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.R.length ∧
       12 ≤ guardedStackBitLen specR s_nd1.R ∧
       guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) :=
  ⟨10, 34, s_10, s_34, by decide, by decide, by decide, orb_10, orb_34,
    by decide, by decide, by decide⟩

private lemma orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.w, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨694, s_694, s_695, by decide, orb_694, rfl,
    3, [(.o, 1)], rfl, by decide, ⟨(.w, 3), rfl⟩⟩

private lemma orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.rw, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨703, s_703, s_704, by decide, orb_703, rfl,
    3, [(.r10, 4), (.o, 3), (.rw, 0), (.r10, 1), (.rw, 0), (.o, 3), (.rw, 0), (.r10, 3),
        (.o, 3), (.rw, 0), (.r10, 0), (.o, 5), (.r10, 0), (.rw, 0), (.r10, 0), (.o, 8), (.r10, 0)],
    rfl, by decide, ⟨(.rw, 3), rfl⟩⟩

private lemma orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mBR0 => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mCL  => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mEL  => exact ⟨2, s_2, by decide, orb_2, rfl⟩
  | mBR1 => exact ⟨3, s_3, by decide, orb_3, rfl⟩
  | mDR  => exact ⟨6, s_6, by decide, orb_6, rfl⟩
  | mFL  => exact ⟨8, s_8, by decide, orb_8, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .w, .rw,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    right_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_L ((evalValid_iff s).mp hv).2.2.1⟩,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_R ((evalValid_iff s).mp hv).2.2.2⟩,
    audit_state_eliminated,
    one_sided_word_stack_step_sound,
    one_sided_word_stack_halt_sound,
    audit_unbounded_depth,
    audit_unbounded_sweep,
    s₀, (evalValid_iff s₀).mpr ⟨rfl, rfl, rfl, rfl⟩, by decide,
    init_reaches_one_sided_word_stack_system,
    orbit_growth_witness,
    orbit_nd_growth_witness,
    orbit_word_sweep_L_witness,
    orbit_word_sweep_R_witness,
    orbit_modes_visited⟩


/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA` admits a verified `HasOneSidedWordStackReduction`. -/
theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target :=
  target_eq_target_tm ▸ has_one_sided_word_stack_reduction_tm

end BusyBeaver.M_1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LBHHH_1LA0LA
