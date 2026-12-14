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
# Busy Beaver Machine `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RBHHH_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => none
  | 1, 0 => some (some 2, Stmt.write 1 Dir.right)
  | 1, 1 => some (some 5, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 3, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 3, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 4, 0 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 1 => some (some 2, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 5, 1 => some (some 5, Stmt.write 0 Dir.left)

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# Holdout `797:#470 / 608:#354` (`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`) — Official One-Sided Word-Stack Reduction

Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm`
with ZERO dependency on `PriorGuarded` or extra options:
- **5 nullary control modes (`StackMode`, `5 ≤ 6`):** `mAL`, `mCR`, `mCR3`, `mEL`, `mFR`.
- **1 cushion on `mCR3` (`[1, 1, 1]` on the dense side, `0` on all other modes).**
- **Dense word-stack alphabet (`3 ≤ 5`):** `R0 = [0]`, `R1 = [1]`, `RW = [0, 0, 0, 1]` (designated).
- **Nowhere-dense word-stack alphabet (`2 ≤ 5`, `NoFactor [0, 0, 1]`):** `L1 = [1]`, `L10 = [1, 0]` (designated).
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** sliding-window, head, and tail checks.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- ============================================================================

inductive StackMode
  | mAL
  | mCR
  | mCR3
  | mEL
  | mFR
  deriving DecidableEq, Repr

inductive TokL
  | L1
  | L10
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | RW
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | _, [] => false
  | _, _ :: _ => true

def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | .mCR, (.R1, (c, _)) :: _ => c.val != 2 && c.val != 3
  | .mCR3, (.R1, (c, _)) :: _ => c.val == 0
  | _, _ => true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L1, _), (.L1, _), _ => false
  | (.L10, _), (.L10, _), _ => false
  | _, _, _ => true

def tailOkL : (TokL × WordStackCountTag) → Bool
  | (.L1, _) => false
  | _ => true

def winOkR :
    (TokR × WordStackCountTag) → (TokR × WordStackCountTag) →
      Option (TokR × WordStackCountTag) → Bool
  | (.R0, _), (.R0, _), _ => false
  | (.R1, _), (.R1, _), _ => false
  | (.RW, _), (.RW, _), _ => false
  | (.R0, (c, _)), (.R1, _), _ => c.val == 0 || c.val == 1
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

def pushD1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, xs => (.R1, n) :: xs

def pushDW : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.RW, d) :: rest => (.RW, d + n + 1) :: rest
  | n + 1, xs => (.RW, n) :: xs

def decD1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R1, d) :: rest

def decD0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R0, d) :: rest

def decDW : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.RW, d) :: rest

def decN10 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L10, d) :: rest

def pushD0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, (.RW, d) :: rest => (.R0, n) :: (.RW, d) :: rest
  | n + 1, (.R1, d) :: rest =>
      if n + 1 < 3 then (.R0, n) :: (.R1, d) :: rest
      else if n + 1 = 3 then pushDW 1 (decD1 d rest)
      else (.R0, n - 3) :: pushDW 1 (decD1 d rest)
  | n + 1, (.R0, d) :: rest =>
      match rest with
      | (.R1, od) :: rest2 =>
          let tot := n + d + 2
          if tot < 3 then (.R0, tot - 1) :: (.R1, od) :: rest2
          else if tot = 3 then pushDW 1 (decD1 od rest2)
          else (.R0, tot - 4) :: pushDW 1 (decD1 od rest2)
      | _ => (.R0, n + d + 1) :: rest

def pushN10 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L10, d) :: rest => (.L10, d + n + 1) :: rest
  | n + 1, xs => (.L10, n) :: xs

def pushN1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, [] =>
      match n with
      | 0 => [(.L10, 0)]
      | n' + 1 => [(.L1, n'), (.L10, 0)]
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, (.L10, d) :: rest => (.L1, n) :: (.L10, d) :: rest

def mkCL (Ds : List (TokR × ℕ)) (Ns : List (TokL × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match Ds with
  | (.R1, 2) :: rest => ⟨.mCR3, Ns, rest⟩
  | (.R1, 3) :: rest => ⟨.mCR3, Ns, (.R1, 0) :: rest⟩
  | _ => ⟨.mCR, Ns, Ds⟩

def consumeZeros (need : ℕ) : List (TokR × ℕ) → Option (List (TokR × ℕ))
  | [] => some []
  | (.R0, d) :: rest =>
      if Nat.ble need (d + 1) then
        let rem := d + 1 - need
        some (if rem == 0 then rest else (.R0, rem - 1) :: rest)
      else none
  | _ => none

def mkDAsweepOdd (k : ℕ) (rem_tail : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushD1 (4 * k) (pushD0 (4 * k - 1) (pushD1 1 rem_tail))

def mkDAsweepEven (k : ℕ) (rem_tail : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushD0 1 (pushD1 (4 * k + 1) (pushD0 (4 * k - 1) (pushD1 1 rem_tail)))

def stepCLOnes (n_ones : ℕ) (Ds : List (TokR × ℕ)) (Ns : List (TokL × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  if n_ones % 2 == 1 then
    let q := n_ones / 2
    let n1 := pushN10 q (pushN1 1 Ns)
    match Ds with
    | [] => some ⟨.mCR, pushN10 1 n1, []⟩
    | (.RW, d) :: ds2 =>
        some ⟨.mAL, pushN10 1 n1, pushD1 2 (decDW d ds2)⟩
    | (.R0, 0) :: ds2 =>
        match ds2 with
        | (.RW, d2) :: ds3 =>
            some ⟨.mAL, pushN10 1 n1, (.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 ds3)⟩
        | (.R1, 0) :: ds3 =>
            let n2 := pushN1 1 (pushN10 1 n1)
            match ds3 with
            | [] => some ⟨.mFR, n2, []⟩
            | (.R0, 0) :: ds4 => some ⟨.mFR, n2, ds4⟩
            | (.R0, 1) :: ds4 => some ⟨.mFR, n2, (.R0, 0) :: ds4⟩
            | (.R0, 2) :: ds4 => some (mkCL ds4 (pushN1 2 n2))
            | (.R0, d3 + 3) :: ds4 => some ⟨.mAL, pushN1 2 n2, pushD1 1 (decD0 d3 ds4)⟩
            | (.RW, 0) :: ds4 => some (mkCL (pushD1 1 ds4) (pushN1 2 n2))
            | (.RW, d3 + 1) :: ds4 =>
                some ⟨.mAL, pushN10 1 (pushN1 3 n2), pushD1 2 (decDW d3 ds4)⟩
            | _ => none
        | (.R1, d2 + 1) :: ds3 =>
            some ⟨.mEL, pushN10 1 n1, pushD0 1 (decD1 d2 ds3)⟩
        | _ => none
    | (.R0, 1) :: ds2 => some (mkCL ds2 (pushN10 1 n1))
    | (.R0, d + 2) :: ds2 => some ⟨.mAL, pushN10 1 n1, pushD1 1 (decD0 d ds2)⟩
    | _ => none
  else
    let q := n_ones / 2 - 1
    let n1 := pushN10 q (pushN1 1 Ns)
    match Ds with
    | [] => some ⟨.mEL, n1, [(.R0, 0), (.R1, 0)]⟩
    | (.R0, 0) :: ds2 => some ⟨.mEL, n1, pushD0 1 (pushD1 1 ds2)⟩
    | (.R0, d + 1) :: ds2 =>
        some ⟨.mEL, n1, (.R0, 0) :: (.R1, 0) :: (.R0, d) :: ds2⟩
    | (.RW, d) :: ds2 =>
        some ⟨.mEL, n1, (.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d ds2)⟩
    | _ => none

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAL =>
      match s.L with
      | [] => none
      | (.L1, dn) :: (.L10, 0) :: [] =>
          some (mkCL (pushD1 (dn + 3) s.R) [(.L10, 0)])
      | (.L1, dn) :: (.L10, 0) :: f :: ns2 =>
          some ⟨.mEL, f :: ns2, pushD0 1 (pushD1 (dn + 2) s.R)⟩
      | (.L1, dn) :: (.L10, e + 1) :: ns2 =>
          some ⟨.mFR, pushN1 1 (decN10 e ns2), pushD0 2 (pushD1 (dn + 2) s.R)⟩
      | (.L1, _) :: _ => none
      | (.L10, 0) :: [] =>
          some (mkCL (pushD1 2 s.R) [(.L10, 0)])
      | (.L10, 0) :: f :: ns =>
          some ⟨.mEL, f :: ns, pushD0 1 (pushD1 1 s.R)⟩
      | (.L10, 1) :: ns =>
          some ⟨.mFR, pushN1 1 ns, pushD0 2 (pushD1 1 s.R)⟩
      | (.L10, dn' + 2) :: ns =>
          let k := dn' / 2 + 1
          match ns, s.R with
          | _ :: _, (.R1, 0) :: restD =>
              match consumeZeros (4 * k - 3) restD with
              | some rem_tail =>
                  if (dn' + 3) % 2 == 1 then
                    some ⟨.mAL, ns, mkDAsweepOdd k rem_tail⟩
                  else
                    some ⟨.mEL, ns, mkDAsweepEven k rem_tail⟩
              | none =>
                  some ⟨.mFR, pushN1 1 (decN10 (dn' + 1) ns), pushD0 2 (pushD1 1 s.R)⟩
          | _, _ =>
              some ⟨.mFR, pushN1 1 (decN10 (dn' + 1) ns), pushD0 2 (pushD1 1 s.R)⟩
  | .mEL =>
      match s.L with
      | [] => none
      | (.L1, dn) :: ns =>
          match s.R with
          | [] => some ⟨.mEL, ns, []⟩
          | _ :: _ =>
              match ns with
              | (.L10, e) :: ns2 =>
                  some ⟨.mFR, pushN1 1 (decN10 e ns2), pushD0 (dn + 2) s.R⟩
              | _ => none
      | (.L10, dn) :: ns =>
          match s.R with
          | [] => some ⟨.mCR, pushN1 3 (decN10 dn ns), []⟩
          | _ :: _ => some ⟨.mFR, pushN1 1 (decN10 dn ns), pushD0 1 s.R⟩
  | .mFR =>
      match s.R with
      | [] => some ⟨.mAL, pushN1 2 s.L, [(.R1, 0)]⟩
      | (.R1, _) :: _ => none
      | (.RW, d) :: rest => some ⟨.mAL, pushN1 2 s.L, pushD1 2 (decDW d rest)⟩
      | (.R0, 0) :: rest =>
          match rest with
          | (.RW, d2) :: rest2 =>
              some ⟨.mAL, pushN1 2 s.L, (.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 rest2)⟩
          | (.R1, 0) :: rest2 =>
              match rest2 with
              | [] => some ⟨.mFR, pushN1 3 s.L, []⟩
              | (.R0, 0) :: rest3 => some ⟨.mFR, pushN1 3 s.L, rest3⟩
              | (.R0, 1) :: rest3 => some ⟨.mFR, pushN1 3 s.L, (.R0, 0) :: rest3⟩
              | (.R0, 2) :: rest3 => some (mkCL rest3 (pushN1 5 s.L))
              | (.R0, d3 + 3) :: rest3 => some ⟨.mAL, pushN1 5 s.L, pushD1 1 (decD0 d3 rest3)⟩
              | (.RW, 0) :: rest3 => some (mkCL (pushD1 1 rest3) (pushN1 5 s.L))
              | (.RW, d3 + 1) :: rest3 =>
                  some ⟨.mAL, pushN10 1 (pushN1 6 s.L), pushD1 2 (decDW d3 rest3)⟩
              | _ => none
          | (.R1, d2 + 1) :: rest2 =>
              some ⟨.mEL, pushN1 2 s.L, pushD0 1 (decD1 d2 rest2)⟩
          | _ => none
      | (.R0, 1) :: rest => some (mkCL rest (pushN1 2 s.L))
      | (.R0, d + 2) :: rest => some ⟨.mAL, pushN1 2 s.L, pushD1 1 (decD0 d rest)⟩
  | .mCR =>
      match s.R with
      | [] => some ⟨.mAL, s.L, [(.R1, 0)]⟩
      | (.R0, d) :: rest => some ⟨.mAL, s.L, pushD1 1 (decD0 d rest)⟩
      | (.RW, d) :: rest => some ⟨.mAL, s.L, (.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d rest)⟩
      | (.R1, d) :: rest => stepCLOnes (d + 1) rest s.L
  | .mCR3 =>
      match s.R with
      | [] => stepCLOnes 3 [] s.L
      | (.RW, d) :: rest =>
          match rest with
          | (.R1, d1 + 1) :: rest2 =>
              some ⟨.mCR, pushN1 (4 * (d + 1)) s.L, (.R1, d1 + 4) :: rest2⟩
          | _ =>
              some ⟨.mCR3, pushN1 (4 * (d + 1)) s.L, rest⟩
      | (.R1, d) :: rest => stepCLOnes (d + 4) rest s.L
      | (.R0, d) :: rest => stepCLOnes 3 ((.R0, d) :: rest) s.L

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L1 => [1]
    | .L10 => [1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0 => [0]
    | .R1 => [1]
    | .RW => [0, 0, 0, 1]
  stride _ := 1
  offset _ := 1
  base := []

def modeIsRight : StackMode → Bool
  | .mAL => false
  | .mCR => true
  | .mCR3 => true
  | .mEL => false
  | .mFR => true

def modePfxL (_ : StackMode) : List (Fin 2) := []

def modePfxR : StackMode → List (Fin 2)
  | .mCR3 => [1, 1, 1]
  | _ => []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mAL => l <{{3}} r
  | .mCR => l {{2}}> r
  | .mCR3 => l {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> r)
  | .mEL => l <{{5}} r
  | .mFR => l {{0}}> r

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Structural Validity Mirrors & `ListBlank` / `^` Algebra
-- ============================================================================

private def headD : StackMode → List (TokR × ℕ) → Bool
  | .mCR, (.R1, d) :: _ => decide (d ≠ 2 ∧ d ≠ 3)
  | .mCR3, (.R1, d) :: _ => decide (d = 0)
  | _, _ => true

private def validD : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, _)] => true
  | [(.RW, _)] => true
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.RW, _) :: (.RW, _) :: _ => false
  | (.R0, d) :: (.R1, d₂) :: rest => decide (d < 2) && validD ((.R1, d₂) :: rest)
  | _ :: f :: rest => validD (f :: rest)

private def validN : List (TokL × ℕ) → Bool
  | [] => false
  | [(.L1, _)] => false
  | [(.L10, _)] => true
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L10, _) :: (.L10, _) :: _ => false
  | _ :: f :: rest => validN (f :: rest)

private lemma validD_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validD (f :: rest) = true → validD rest = true
  | _, [], _ => rfl
  | (.R0, _), (.R0, _) :: _, hv => by nomatch hv
  | (.R0, _), (.R1, _) :: _, hv => (Bool.and_eq_true _ _ |>.mp hv).2
  | (.R0, _), (.RW, _) :: _, hv => hv
  | (.R1, _), (.R1, _) :: _, hv => by nomatch hv
  | (.R1, _), (.R0, _) :: _, hv => hv
  | (.R1, _), (.RW, _) :: _, hv => hv
  | (.RW, _), (.RW, _) :: _, hv => by nomatch hv
  | (.RW, _), (.R0, _) :: _, hv => hv
  | (.RW, _), (.R1, _) :: _, hv => hv

private lemma validN_tail_cons : ∀ {f g : TokL × ℕ} {rest : List (TokL × ℕ)},
    validN (f :: g :: rest) = true → validN (g :: rest) = true
  | (.L1, _), (.L1, _), _, hv => by nomatch hv
  | (.L10, _), (.L10, _), _, hv => by nomatch hv
  | (.L1, _), (.L10, _), _, hv => hv
  | (.L10, _), (.L1, _), _, hv => hv

private lemma validN_ne_nil : ∀ {xs : List (TokL × ℕ)}, validN xs = true → xs ≠ []
  | [], hv => by nomatch hv
  | _ :: _, _ => List.cons_ne_nil _ _

private lemma headTag_CL_eq (d : ℕ) :
    ((tagWordStackCount d).1.val != 2 && (tagWordStackCount d).1.val != 3) = decide (d ≠ 2 ∧ d ≠ 3) := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | d' + 4 =>
      have h4 : (tagWordStackCount (d' + 4)).1.val = 4 := by
        change min (d' + 4) 4 = 4
        omega
      have hne : decide (d' + 4 ≠ 2 ∧ d' + 4 ≠ 3) = true := decide_eq_true (by omega)
      rw [h4, hne]; rfl

private lemma headTag_CL3_eq (d : ℕ) :
    ((tagWordStackCount d).1.val == 0) = decide (d = 0) := by
  cases d with
  | zero => rfl
  | succ d' =>
      have hm : 1 ≤ min (d' + 1) 4 := by omega
      simp only [tagWordStackCount, Fin.val_mk]
      have hne : decide (d' + 1 = 0) = false := decide_eq_false (by omega)
      rw [hne]
      cases hmin : min (d' + 1) 4 with
      | zero => omega
      | succ _ => rfl

private lemma winTagD01_eq (d : ℕ) :
    ((tagWordStackCount d).1.val == 0 || (tagWordStackCount d).1.val == 1) = decide (d < 2) := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · have hm : 2 ≤ min d 4 := by omega
    simp only [tagWordStackCount, Fin.val_mk]
    rw [decide_eq_false (by omega)]
    cases hmin : min d 4 with
    | zero => omega
    | succ k =>
        cases k with
        | zero => omega
        | succ _ => rfl

private lemma checkWinTailD_eq : ∀ xs : List (TokR × ℕ),
    (checkWordStackWindows winOkR xs && checkWordStackTail tailOkR xs) = validD xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      cases t₁ with
      | R0 =>
          cases t₂ with
          | R0 | RW => rfl
          | R1 =>
              change (winOkR (.R0, tagWordStackCount d₁) (.R1, tagWordStackCount d₂) none && true) =
                (decide (d₁ < 2) && true)
              congr 1
              exact winTagD01_eq d₁
      | R1 => cases t₂ <;> rfl
      | RW => cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailD_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkR (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkR ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ with
      | R0 =>
          cases t₂ with
          | R0 | RW => rfl
          | R1 =>
              rw [show (winOkR (.R0, tagWordStackCount d₁) (.R1, tagWordStackCount d₂)
                (some (t₃, tagWordStackCount d₃))) = decide (d₁ < 2) from winTagD01_eq d₁]
              rfl
      | R1 => cases t₂ <;> rfl
      | RW => cases t₂ <;> rfl

private lemma checkWinTailN_eq : ∀ xs : List (TokL × ℕ),
    (checkWordStackWindows winOkL xs && checkWordStackTail tailOkL xs) =
      match xs with | [] => true | _ => validN xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, _), (t₂, _)] => by cases t₁ <;> cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailN_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ <;> cases t₂ <;> rfl

private lemma evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = (headD s.mode s.R && validD s.R && validN s.L) := by
  have hD := checkWinTailD_eq s.R
  have hN := checkWinTailN_eq s.L
  have hdfa : evalOneSidedDfa trivialDfa s.mode s.L s.R = true := rfl
  have hhdD : headOkR s.mode (s.R.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = headD s.mode s.R := by
    cases s.mode with
    | mAL | mEL | mFR => rfl
    | mCR =>
        cases s.R with
        | nil => rfl
        | cons f _ =>
            rcases f with ⟨t, d⟩
            cases t with
            | R0 | RW => rfl
            | R1 => exact headTag_CL_eq d
    | mCR3 =>
        cases s.R with
        | nil => rfl
        | cons f _ =>
            rcases f with ⟨t, d⟩
            cases t with
            | R0 | RW => rfl
            | R1 => exact headTag_CL3_eq d
  have hhdN : headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = !(s.L.isEmpty) := by
    cases s.L <;> rfl
  change (headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) &&
    headOkR s.mode (s.R.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) &&
    checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R &&
    checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R &&
    evalOneSidedDfa trivialDfa s.mode s.L s.R) = (headD s.mode s.R && validD s.R && validN s.L)
  rw [hhdD, hhdN, hdfa]
  cases headD s.mode s.R <;> cases hsL : s.L with
  | nil => simp [validN]
  | cons f rs =>
      rw [hsL] at hN
      dsimp only at hN
      rw [← hD, ← hN]
      simp only [List.isEmpty_cons, Bool.not_false]
      cases checkWordStackWindows winOkL (f :: rs) <;> cases checkWordStackTail tailOkL (f :: rs) <;>
        cases checkWordStackWindows winOkR s.R <;> cases checkWordStackTail tailOkR s.R <;>
        rfl

private lemma evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      headD s.mode s.R = true ∧ validD s.R = true ∧ validN s.L = true := by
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
private lemma lb_pow_W_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> t =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_10_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ (d + 1)) +> t = (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ d) +> t) := rfl
private lemma lb_pow_01_succ (d : ℕ) (t : ListBlank (Fin 2)) :
    (([0, 1] : List (Fin 2)) ^ (d + 1)) +> t = (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ d) +> t) := rfl

private lemma pow_0_add_default (n : ℕ) :
    (([0] : List (Fin 2)) ^ n) +> (default : ListBlank (Fin 2)) = default := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lb_pow_0_succ, ih, zero_cons_default]

private lemma lb_cons_inj {a b : Fin 2} {t₁ t₂ : ListBlank (Fin 2)}
    (h : a >> t₁ = b >> t₂) : a = b ∧ t₁ = t₂ := by
  have h1 := congrArg ListBlank.head h
  have h2 := congrArg ListBlank.tail h
  simp only [ListBlank.head_cons, ListBlank.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

private lemma encD_nil : encGuardedHalf specR [] = default := rfl
private lemma encN_nil : encGuardedHalf specL [] = default := rfl

private lemma encD_cons_D0 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: xs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encD_cons_D1 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encD_cons_DW (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RW, d) :: xs) =
      (([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([0, 0, 0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encN_cons_N1 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encN_cons_N10 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L10, d) :: xs) = (([1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encN_single_N10_0 :
    encGuardedHalf specL [(.L10, 0)] = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := by
  rw [encN_cons_N10, encN_nil]
  change (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)) = _
  rw [zero_cons_default]

private lemma blD_D0 (d : ℕ) : guardedFrameBitLen specR (.R0, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blD_D1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blD_DW (d : ℕ) : guardedFrameBitLen specR (.RW, d) = 4 * (d + 1) := by
  change 4 * (1 * d + 1) = 4 * (d + 1); omega
private lemma blN_N1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blN_N10 (d : ℕ) : guardedFrameBitLen specL (.L10, d) = 2 * (d + 1) := by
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

private lemma merged_D : ∀ {xs : List (TokR × ℕ)}, validD xs = true → GuardedMergedFrames specR xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_D (validD_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma merged_N : ∀ {xs : List (TokL × ℕ)}, validN xs = true → GuardedMergedFrames specL xs
  | [], hv => by nomatch hv
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_N (validN_tail_cons hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma noAdjStride0_D : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_D (f :: rest)⟩

private lemma noAdjStride0_N : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_N (f :: rest)⟩

private lemma noTripleCommute_D : ∀ {xs : List (TokR × ℕ)}, validD xs = true → NoTripleCommute specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_D (validD_tail hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | R0 =>
          cases t₂ with
          | R0 => nomatch hv
          | R1 => exact absurd h12 (by decide)
          | RW => exact absurd h12 (by decide)
      | R1 =>
          cases t₂ with
          | R0 => exact absurd h12 (by decide)
          | R1 => nomatch hv
          | RW => exact absurd h12 (by decide)
      | RW =>
          cases t₂ with
          | R0 => exact absurd h12 (by decide)
          | R1 => exact absurd h12 (by decide)
          | RW => nomatch hv

private lemma noTripleCommute_N : ∀ {xs : List (TokL × ℕ)}, validN xs = true → NoTripleCommute specL xs
  | [], hv => by nomatch hv
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_N (validN_tail_cons hv)⟩
      intro ⟨h12, _⟩
      cases t₁ with
      | L1 =>
          cases t₂ with
          | L1 => nomatch hv
          | L10 => exact absurd h12 (by decide)
      | L10 =>
          cases t₂ with
          | L1 => exact absurd h12 (by decide)
          | L10 => nomatch hv

private lemma no3Distinct_D : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_D ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma no3Distinct_N : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_N ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma anchored_D : ∀ {xs : List (TokR × ℕ)}, validD xs = true → GuardedAnchoredFrames specR xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | R0 => nomatch hv
      | R1 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | RW => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_D (validD_tail hv)

private lemma anchored_N : ∀ {xs : List (TokL × ℕ)}, validN xs = true → GuardedAnchoredFrames specL xs
  | [], hv => by nomatch hv
  | [(t, _)], hv => by
      cases t with
      | L1 => nomatch hv
      | L10 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_N (validN_tail_cons hv)

-- Cyclic-shift helpers for `NoAdjNonPrimRawNonComm`

private lemma getElem_pow_bit (b : Fin 2) (n i : ℕ) (hi : i < n) :
    (([b] : List (Fin 2)) ^ n)[i]? = some b := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by omega)

private lemma getElem_powW (n i : ℕ) (hi : i < 4 * n) :
    (([0, 0, 0, 1] : List (Fin 2)) ^ n)[i]? = some (if i % 4 = 3 then (1 : Fin 2) else 0) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | i + 4 =>
          change (([0, 0, 0, 1] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 4) % 4 = i % 4 by omega]

private lemma getElem_pow01 (n i : ℕ) (hi : i < 2 * n) :
    (([0, 1] : List (Fin 2)) ^ n)[i]? = some (if i % 2 = 0 then (0 : Fin 2) else 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      match i with
      | 0 | 1 => rfl
      | i + 2 =>
          change (([0, 1] : List (Fin 2)) ^ n)[i]? = _
          rw [ih i (by omega), show (i + 2) % 2 = i % 2 by omega]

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

private lemma not_pp_0_W (a b : ℕ) :
    gsIsProperPower (([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = (a + 1) + 4 * (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < a + 1 then (0 : Fin 2) else if (i - (a + 1)) % 4 = 3 then 1 else 0) := by
    intro i hi
    by_cases hlt : i < a + 1
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 1; omega),
        getElem_pow_bit 0 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 1 ≤ i; omega),
        list_pow_length, getElem_powW (b + 1) _ (by change i - (a + 1) * 1 < 4 * (b + 1); omega),
        if_neg hlt]
      simp only [List.length_singleton, Nat.mul_one]
  by_cases hsmall : p ≤ a + 4
  · have hlast : u[u.length - 1]? = some 1 := by
      rw [hget (u.length - 1) (by omega), if_neg (by omega), if_pos (by omega)]
    have hr := rot_getElem hp (i := u.length - 1) (by omega) hrot
    rw [hlast, show (u.length - 1 + p) % u.length = p - 1 by
      have : u.length - 1 + p = (p - 1) + u.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
      hget (p - 1) (by omega)] at hr
    by_cases hpa : p - 1 < a + 1
    · rw [if_pos hpa] at hr; nomatch hr
    · rw [if_neg hpa, if_neg (by omega)] at hr; nomatch hr
  · have h3 : p + 3 < u.length := by omega
    have hrz : ∀ r : ℕ, r < 4 → u[r]? = some 0 := by
      intro r hr
      rw [hget r (by omega)]
      by_cases hra : r < a + 1
      · rw [if_pos hra]
      · rw [if_neg hra, if_neg (by omega)]
    have hz : ∀ r : ℕ, r < 4 → u[p + r]? = some 0 := by
      intro r hr
      have hr1 := rot_getElem hp (i := r) (by omega) hrot
      rw [hrz r hr, show (r + p) % u.length = p + r by rw [Nat.mod_eq_of_lt (by omega)]; omega] at hr1
      exact hr1.symm
    have h0 := hz 0 (by omega); rw [hget (p + 0) (by omega), if_neg (by omega)] at h0
    have h1 := hz 1 (by omega); rw [hget (p + 1) (by omega), if_neg (by omega)] at h1
    have h2 := hz 2 (by omega); rw [hget (p + 2) (by omega), if_neg (by omega)] at h2
    have h3z := hz 3 (by omega); rw [hget (p + 3) (by omega), if_neg (by omega)] at h3z
    have hmod4 : (p - (a + 1)) % 4 = 0 ∨ (p - (a + 1)) % 4 = 1 ∨
        (p - (a + 1)) % 4 = 2 ∨ (p - (a + 1)) % 4 = 3 := by omega
    rcases hmod4 with hm | hm | hm | hm
    · rw [if_pos (by omega)] at h3z; nomatch h3z
    · rw [if_pos (by omega)] at h2; nomatch h2
    · rw [if_pos (by omega)] at h1; nomatch h1
    · rw [if_pos (by omega)] at h0; nomatch h0

private lemma not_pp_W_0 (a b : ℕ) :
    gsIsProperPower (([0, 0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0, 0, 0, 1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_0_W b a)

private lemma not_pp_1_W (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (b + 1)) = true → False := by
  refine not_pp_of_shift fun p hp1 h2p _ hrot => ?_
  set u := ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (b + 1)
  have hlen : u.length = (a + 1) + 4 * (b + 1) := by simp [u, list_pow_length]; omega
  have hp : p < u.length := by omega
  have hget : ∀ i : ℕ, i < u.length → u[i]? =
      some (if i < a + 1 then (1 : Fin 2) else if (i - (a + 1)) % 4 = 3 then 1 else 0) := by
    intro i hi
    by_cases hlt : i < a + 1
    · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < (a + 1) * 1; omega),
        getElem_pow_bit 1 (a + 1) i hlt, if_pos hlt]
    · rw [List.getElem?_append_right (by rw [list_pow_length]; change (a + 1) * 1 ≤ i; omega),
        list_pow_length, getElem_powW (b + 1) _ (by change i - (a + 1) * 1 < 4 * (b + 1); omega),
        if_neg hlt]
      simp only [List.length_singleton, Nat.mul_one]
  by_cases hpa : p ≤ a + 1
  · have hi : u[a + 1 - p]? = some 1 := by rw [hget (a + 1 - p) (by omega), if_pos (by omega)]
    have hr := rot_getElem hp (i := a + 1 - p) (by omega) hrot
    rw [hi, show (a + 1 - p + p) % u.length = a + 1 by
      rw [Nat.sub_add_cancel hpa, Nat.mod_eq_of_lt (by omega)],
      hget (a + 1) (by omega), if_neg (by omega), if_neg (by omega)] at hr
    nomatch hr
  · have h01 : u[0]? = some 1 := by rw [hget 0 (by omega), if_pos (by omega)]
    have hr0 := rot_getElem hp (i := 0) (by omega) hrot
    rw [h01, Nat.zero_add, Nat.mod_eq_of_lt hp, hget p hp, if_neg (by omega)] at hr0
    have hmod3 : (p - (a + 1)) % 4 = 3 := by
      by_cases hm : (p - (a + 1)) % 4 = 3
      · exact hm
      · rw [if_neg hm] at hr0; nomatch hr0
    have hlast : u[u.length - 1]? = some 1 := by
      rw [hget (u.length - 1) (by omega), if_neg (by omega), if_pos (by omega)]
    have hrl := rot_getElem hp (i := u.length - 1) (by omega) hrot
    rw [hlast, show (u.length - 1 + p) % u.length = p - 1 by
      have : u.length - 1 + p = (p - 1) + u.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
      hget (p - 1) (by omega), if_neg (by omega), if_neg (by omega)] at hrl
    nomatch hrl

private lemma not_pp_W_1 (a b : ℕ) :
    gsIsProperPower (([0, 0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([0, 0, 0, 1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_1_W b a)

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

private lemma not_pp_1_10 (a b : ℕ) :
    gsIsProperPower (([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1)) = true → False :=
  not_pp_of_rot (([1] : List (Fin 2)) ^ (a + 1)).length (by simp)
    (rot_append_swap _ _) (not_pp_10_1 b a)

private lemma noAdjNonPrim_D : ∀ {xs : List (TokR × ℕ)}, validD xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.R0, _) :: (.R0, _) :: _, hv => by nomatch hv
  | (.R1, _) :: (.R1, _) :: _, hv => by nomatch hv
  | (.RW, _) :: (.RW, _) :: _, hv => by nomatch hv
  | (.R0, a) :: (.R1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .R0 ^ (specR.stride .R0 * a + specR.offset .R0) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_1 a b hp
  | (.R0, a) :: (.RW, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .R0 ^ (specR.stride .R0 * a + specR.offset .R0) ++
          specR.word .RW ^ (specR.stride .RW * b + specR.offset .RW) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_W a b hp
  | (.R1, a) :: (.R0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .R0 ^ (specR.stride .R0 * b + specR.offset .R0) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_0 a b hp
  | (.R1, a) :: (.RW, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .RW ^ (specR.stride .RW * b + specR.offset .RW) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_W a b hp
  | (.RW, a) :: (.R0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .RW ^ (specR.stride .RW * a + specR.offset .RW) ++
          specR.word .R0 ^ (specR.stride .R0 * b + specR.offset .R0) =
          ([0, 0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 0, 0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_W_0 a b hp
  | (.RW, a) :: (.R1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specR.word .RW ^ (specR.stride .RW * a + specR.offset .RW) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([0, 0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 0, 0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_W_1 a b hp

private lemma noAdjNonPrim_N : ∀ {xs : List (TokL × ℕ)}, validN xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], hv => by nomatch hv
  | [_], _ => trivial
  | (.L1, _) :: (.L1, _) :: _, hv => by nomatch hv
  | (.L10, _) :: (.L10, _) :: _, hv => by nomatch hv
  | (.L1, a) :: (.L10, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_N (validN_tail_cons hv)⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .L10 ^ (specL.stride .L10 * b + specL.offset .L10) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_10 a b hp
  | (.L10, a) :: (.L1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_N (validN_tail_cons hv)⟩
      have h1 : specL.word .L10 ^ (specL.stride .L10 * a + specL.offset .L10) ++
          specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
          ([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_10_1 a b hp

-- `takeNonTwPrefix` & `GuardedCoalescedWord`

private lemma takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by
  cases xs <;> rfl

private lemma takeNonTw_DW (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RW ((.RW, d) :: rest) (f + 1) = [] := by
  change (if specR.word .RW ≠ specR.word .RW then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma takeNonTw_D1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RW ((.R1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .RW rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R1 * d + specR.offset .R1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .RW ((.R1, d) :: rest) (f + 1) =
      if specR.word .R1 ≠ specR.word .RW then
        ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)) ++
          takeNonTwPrefix specR .RW rest
            (f + 1 - ((specR.word .R1 ^ (specR.stride .R1 * d + specR.offset .R1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R1 ≠ specR.word .RW), he]; rfl

private lemma takeNonTw_D0 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .RW ((.R0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specR .RW rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specR.stride .R0 * d + specR.offset .R0 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specR .RW ((.R0, d) :: rest) (f + 1) =
      if specR.word .R0 ≠ specR.word .RW then
        ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)) ++
          takeNonTwPrefix specR .RW rest
            (f + 1 - ((specR.word .R0 ^ (specR.stride .R0 * d + specR.offset .R0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specR.word .R0 ≠ specR.word .RW), he]; rfl

private lemma takeNonTw_N10 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L10 ((.L10, d) :: rest) (f + 1) = [] := by
  change (if specL.word .L10 ≠ specL.word .L10 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma takeNonTw_N1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .L10 ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .L10 rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .L10 ((.L1, d) :: rest) (f + 1) =
      if specL.word .L1 ≠ specL.word .L10 then
        ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
          takeNonTwPrefix specL .L10 rest
            (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L1 ≠ specL.word .L10), he]; rfl

-- Dense side coalescing (`No0001`: valid non-`DW` runs never contain `[0, 0, 0, 1]`)
private def No0001 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, ¬ (xs[i]? = some (0 : Fin 2) ∧ xs[i + 1]? = some 0 ∧
    xs[i + 2]? = some 0 ∧ xs[i + 3]? = some 1)

private lemma no0001_nil : No0001 [] :=
  fun i ⟨h, _, _, _⟩ => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private lemma no0001_take {xs : List (Fin 2)} (h : No0001 xs) (n : ℕ) : No0001 (xs.take n) := by
  intro i ⟨h0, h1, h2, h3⟩
  by_cases hi : i + 3 < n
  · rw [List.getElem?_take_of_lt (by omega)] at h0 h1 h2 h3
    exact h i ⟨h0, h1, h2, h3⟩
  · have hnone : (xs.take n)[i + 3]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at h3; nomatch h3

private lemma no0001_pow0 (n : ℕ) : No0001 (([0] : List (Fin 2)) ^ n) := by
  intro i ⟨_, _, _, h3⟩
  by_cases hlt : i + 3 < n
  · rw [getElem_pow_bit 0 n (i + 3) hlt] at h3; nomatch h3
  · rw [List.getElem?_eq_none (by rw [list_pow_length]; change n * 1 ≤ i + 3; omega)] at h3; nomatch h3

private lemma no0001_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No0001 xs) :
    No0001 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1, h2, h3⟩
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 1 n i hlt] at h0; nomatch h0
  · rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i; omega), list_pow_length] at h0
    rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i + 1; omega), list_pow_length] at h1
    rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i + 2; omega), list_pow_length] at h2
    rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i + 3; omega), list_pow_length] at h3
    change xs[i - n * 1]? = some 0 at h0
    change xs[i + 1 - n * 1]? = some 0 at h1
    change xs[i + 2 - n * 1]? = some 0 at h2
    change xs[i + 3 - n * 1]? = some 1 at h3
    rw [show i - n * 1 = i - n by omega] at h0
    rw [show i + 1 - n * 1 = (i - n) + 1 by omega] at h1
    rw [show i + 2 - n * 1 = (i - n) + 2 by omega] at h2
    rw [show i + 3 - n * 1 = (i - n) + 3 by omega] at h3
    exact h (i - n) ⟨h0, h1, h2, h3⟩

private lemma no0001_pow0_le2_pow1 (k n : ℕ) (hk : k ≤ 2) (hn : 1 ≤ n)
    {xs : List (Fin 2)} (hxs : No0001 xs) :
    No0001 (([0] : List (Fin 2)) ^ k ++ ([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i ⟨h0, h1, h2, h3⟩
  rw [List.append_assoc] at h0 h1 h2 h3
  by_cases hlt : i < k
  · have huk : (([0] : List (Fin 2)) ^ k ++ (([1] : List (Fin 2)) ^ n ++ xs))[k]? = some 1 := by
      rw [List.getElem?_append_right (by rw [list_pow_length]; change k * 1 ≤ k; omega), list_pow_length,
        show k - k * ([0] : List (Fin 2)).length = 0 by simp,
        List.getElem?_append_left (by rw [list_pow_length]; change 0 < n * 1; omega),
        getElem_pow_bit 1 n 0 hn]
    have hcases : i + 1 = k ∨ i + 2 = k := by omega
    rcases hcases with h1k | h2k
    · rw [h1k, huk] at h1; nomatch h1
    · rw [h2k, huk] at h2; nomatch h2
  · rw [List.getElem?_append_right (by rw [list_pow_length]; change k * 1 ≤ i; omega), list_pow_length] at h0
    rw [List.getElem?_append_right (by rw [list_pow_length]; change k * 1 ≤ i + 1; omega), list_pow_length] at h1
    rw [List.getElem?_append_right (by rw [list_pow_length]; change k * 1 ≤ i + 2; omega), list_pow_length] at h2
    rw [List.getElem?_append_right (by rw [list_pow_length]; change k * 1 ≤ i + 3; omega), list_pow_length] at h3
    change (([1] : List (Fin 2)) ^ n ++ xs)[i - k * 1]? = some 0 at h0
    change (([1] : List (Fin 2)) ^ n ++ xs)[i + 1 - k * 1]? = some 0 at h1
    change (([1] : List (Fin 2)) ^ n ++ xs)[i + 2 - k * 1]? = some 0 at h2
    change (([1] : List (Fin 2)) ^ n ++ xs)[i + 3 - k * 1]? = some 1 at h3
    rw [show i - k * 1 = i - k by omega] at h0
    rw [show i + 1 - k * 1 = (i - k) + 1 by omega] at h1
    rw [show i + 2 - k * 1 = (i - k) + 2 by omega] at h2
    rw [show i + 3 - k * 1 = (i - k) + 3 by omega] at h3
    exact no0001_pow1 n hxs (i - k) ⟨h0, h1, h2, h3⟩

private lemma take_pow1 (n m : ℕ) (hm : m ≤ n) :
    ((([1] : List (Fin 2)) ^ n).take m) = ([1] : List (Fin 2)) ^ m := by
  induction n generalizing m with
  | zero => simp [show m = 0 by omega, list_pow_zero]
  | succ n ih =>
      cases m with
      | zero => rfl
      | succ m =>
          rw [list_pow_succ_left, list_pow_succ_left]
          change ((1 : Fin 2) :: ([1] ^ n)).take (m + 1) = (1 : Fin 2) :: ([1] ^ m)
          rw [List.take_succ_cons, ih m (by omega)]

private lemma takeNonTw_D_no0001 : ∀ (xs : List (TokR × ℕ)) (fuel : ℕ),
    validD xs = true → No0001 (takeNonTwPrefix specR .RW xs fuel)
  | [], f, _ => by cases f <;> exact no0001_nil
  | _ :: _, 0, _ => no0001_nil
  | (.RW, _) :: _, _ + 1, _ => by rw [takeNonTw_DW]; exact no0001_nil
  | (.R1, d) :: rest, f + 1, hv => by
      rw [takeNonTw_D1]
      by_cases hf : f + 1 ≤ d + 1
      · have hrem : f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
          rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 1) = 0; omega
        rw [hrem, takeNonTw_zero, List.append_nil]
        exact no0001_take (by simpa using no0001_pow1 (d + 1) no0001_nil) (f + 1)
      · have htk : (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([1] : List (Fin 2)) ^ (d + 1) :=
          List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 1 ≤ f + 1; omega)
        rw [htk]
        have hdec : f + 1 - (([1] : List (Fin 2)) ^ (d + 1)).length < f + 1 := by
          rw [list_pow_length]; change f + 1 - (d + 1) * 1 < f + 1; omega
        exact no0001_pow1 (d + 1) (takeNonTw_D_no0001 rest _ (validD_tail hv))
  | (.R0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_D0]
      cases rest with
      | nil => nomatch hv
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | R0 => nomatch hv
          | RW =>
              have hnil : ∀ m, takeNonTwPrefix specR .RW ((.RW, dg) :: rest2) m = [] := by
                intro m; cases m with
                | zero => exact takeNonTw_zero _ _ _
                | succ _ => exact takeNonTw_DW _ _ _
              rw [hnil, List.append_nil]
              exact no0001_take (no0001_pow0 (d + 1)) (f + 1)
          | R1 =>
              have hd2 : d < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
              have hv1 : validD ((.R1, dg) :: rest2) = true := (Bool.and_eq_true _ _ |>.mp hv).2
              by_cases hf : f + 1 ≤ d + 1
              · have hrem : f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length = 0 := by
                  rw [List.length_take, list_pow_length]; change f + 1 - min (f + 1) ((d + 1) * 1) = 0; omega
                rw [hrem, takeNonTw_zero, List.append_nil]
                exact no0001_take (no0001_pow0 (d + 1)) (f + 1)
              · have htk0 : (([0] : List (Fin 2)) ^ (d + 1)).take (f + 1) = ([0] : List (Fin 2)) ^ (d + 1) :=
                  List.take_of_length_le (by rw [list_pow_length]; change (d + 1) * 1 ≤ f + 1; omega)
                rw [htk0]
                have hlen0 : (([0] : List (Fin 2)) ^ (d + 1)).length = d + 1 := by simp [list_pow_length]
                rw [hlen0]
                set f' := f + 1 - (d + 1)
                have hf'pos : 1 ≤ f' := by omega
                have hfeq : f' = (f' - 1) + 1 := by omega
                rw [hfeq, takeNonTw_D1]
                by_cases hf2 : f' ≤ dg + 1
                · have htk1 : (([1] : List (Fin 2)) ^ (dg + 1)).take ((f' - 1) + 1) =
                      ([1] : List (Fin 2)) ^ f' := by
                    rw [show f' - 1 + 1 = f' by omega]
                    exact take_pow1 (dg + 1) f' hf2
                  have hrem2 : (f' - 1) + 1 - ((([1] : List (Fin 2)) ^ (dg + 1)).take ((f' - 1) + 1)).length = 0 := by
                    rw [htk1, list_pow_length, List.length_singleton, Nat.mul_one]; omega
                  rw [hrem2, takeNonTw_zero, List.append_nil, htk1]
                  have hres := no0001_pow0_le2_pow1 (d + 1) f' (by omega) hf'pos no0001_nil
                  rwa [List.append_nil] at hres
                · have htk1 : (([1] : List (Fin 2)) ^ (dg + 1)).take ((f' - 1) + 1) =
                      ([1] : List (Fin 2)) ^ (dg + 1) :=
                    List.take_of_length_le (by rw [list_pow_length]; change (dg + 1) * 1 ≤ f' - 1 + 1; omega)
                  rw [htk1, ← List.append_assoc]
                  have hdec : (f' - 1) + 1 - (([1] : List (Fin 2)) ^ (dg + 1)).length < f + 1 := by
                    rw [list_pow_length]
                    change (f' - 1) + 1 - (dg + 1) * 1 < f + 1; omega
                  exact no0001_pow0_le2_pow1 (d + 1) (dg + 1) (by omega) (by omega)
                    (takeNonTw_D_no0001 rest2 _ (validD_tail hv1))
termination_by _ fuel _ => fuel

private lemma coalesced_D : ∀ {xs : List (TokR × ℕ)},
    validD xs = true → GuardedCoalescedWord specR .RW xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_D (validD_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_D_no0001 (f :: rest) (3 * (specR.word .RW).length) hv
      have hpow : (specR.word .RW ^ 2) = [(0 : Fin 2), 0, 0, 1, 0, 0, 0, 1] := rfl
      have get_eq : ∀ k, k < 4 →
          (takeNonTwPrefix specR .RW (f :: rest) (3 * (specR.word .RW).length))[p.length + k]? =
            ([(0 : Fin 2), 0, 0, 1, 0, 0, 0, 1])[k]? := by
        intro k hk
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + k]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + k - p.length = k by omega, hpow,
          List.getElem?_append_left (by change k < 8; omega)] at hq
        exact hq.symm
      exact hno p.length ⟨get_eq 0 (by omega), get_eq 1 (by omega), get_eq 2 (by omega), get_eq 3 (by omega)⟩

-- Nowhere-dense side coalescing (`No0`)
private def No0 (xs : List (Fin 2)) : Prop :=
  ∀ i : ℕ, xs[i]? ≠ some (0 : Fin 2)

private lemma no0_nil : No0 [] :=
  fun i h => by rw [List.getElem?_eq_none (Nat.zero_le i)] at h; nomatch h

private lemma no0_pow1 (n : ℕ) {xs : List (Fin 2)} (h : No0 xs) :
    No0 (([1] : List (Fin 2)) ^ n ++ xs) := by
  intro i hi
  by_cases hlt : i < n
  · rw [List.getElem?_append_left (by rw [list_pow_length]; change i < n * 1; omega),
      getElem_pow_bit 1 n i hlt] at hi; nomatch hi
  · rw [List.getElem?_append_right (by rw [list_pow_length]; change n * 1 ≤ i; omega), list_pow_length] at hi
    exact h _ hi

private lemma no0_take {xs : List (Fin 2)} (h : No0 xs) (n : ℕ) : No0 (xs.take n) := by
  intro i hi
  by_cases hlt : i < n
  · rw [List.getElem?_take_of_lt hlt] at hi; exact h i hi
  · have hnone : (xs.take n)[i]? = none := List.getElem?_eq_none (by rw [List.length_take]; omega)
    rw [hnone] at hi; nomatch hi

private lemma takeNonTw_N_no0 : ∀ (xs : List (TokL × ℕ)) (fuel : ℕ),
    No0 (takeNonTwPrefix specL .L10 xs fuel)
  | [], f => by cases f <;> exact no0_nil
  | _ :: _, 0 => no0_nil
  | (.L10, _) :: _, _ + 1 => by rw [takeNonTw_N10]; exact no0_nil
  | (.L1, d) :: rest, f + 1 => by
      rw [takeNonTw_N1]
      intro i hi
      set p := (([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)
      by_cases hlt : i < p.length
      · rw [List.getElem?_append_left hlt] at hi
        exact no0_take (by simpa using no0_pow1 (d + 1) no0_nil) (f + 1) i hi
      · rw [List.getElem?_append_right (by omega)] at hi
        exact takeNonTw_N_no0 rest _ (i - p.length) hi

private lemma coalesced_N : ∀ (xs : List (TokL × ℕ)), GuardedCoalescedWord specL .L10 xs
  | [] => trivial
  | f :: rest => by
      refine ⟨?_, coalesced_N rest⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_N_no0 (f :: rest) (3 * (specL.word .L10).length)
      have hpow : (specL.word .L10 ^ 2) = [(1 : Fin 2), 0, 1, 0] := rfl
      have h1 : (takeNonTwPrefix specL .L10 (f :: rest) (3 * (specL.word .L10).length))[p.length + 1]? = some (0 : Fin 2) := by
        have hq := congrArg (fun l : List (Fin 2) => l[p.length + 1]?) hpq
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show p.length + 1 - p.length = 1 by omega, hpow] at hq
        exact hq.symm
      exact hno (p.length + 1) h1

-- ============================================================================
-- Section 5: Global Injectivity (`evalStackCfg_inj`) & Nowhere-Density (`NoFactor [0, 0, 1]`)
-- ============================================================================

private def notHeadD (t : TokR) : List (TokR × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private def notHeadN (t : TokL) : List (TokL × ℕ) → Prop
  | (t', _) :: _ => t' ≠ t
  | [] => True

private def validNTail : List (TokL × ℕ) → Prop
  | [] => True
  | xs => validN xs = true

private lemma validNTail_of_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validN (f :: rest) = true → validNTail rest
  | _, [], _ => trivial
  | _, _ :: _, hv => validN_tail_cons hv

private lemma validNTail_of_validN : ∀ {xs : List (TokL × ℕ)},
    validN xs = true → validNTail xs
  | [], _ => trivial
  | _ :: _, hv => hv

private lemma encD_head_zero_of_D0 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R0, d) :: xs)).head = 0 := by
  rw [encD_cons_D0, lb_pow_0_succ, ListBlank.head_cons]
private lemma encD_head_one_of_D1 (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.R1, d) :: xs)).head = 1 := by
  rw [encD_cons_D1, lb_pow_1_succ, ListBlank.head_cons]
private lemma encD_head_zero_of_DW (d : ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR ((.RW, d) :: xs)).head = 0 := by
  rw [encD_cons_DW, lb_pow_W_succ, ListBlank.head_cons]

private lemma encD_ne_default_of_valid_cons : ∀ {f : TokR × ℕ} {xs : List (TokR × ℕ)},
    validD (f :: xs) = true → encGuardedHalf specR (f :: xs) ≠ default
  | (.R1, _), _, _ => by
      intro heq
      have h0 := congrArg ListBlank.head heq
      rw [encD_head_one_of_D1, head_default] at h0; nomatch h0
  | (.RW, d), xs, _ => by
      intro heq
      rw [encD_cons_DW, lb_pow_W_succ] at heq
      have h3 := congrArg (fun t : ListBlank (Fin 2) => t.tail.tail.tail.head) heq
      simp only [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at h3
      nomatch h3
  | (.R0, d), [], hv => by nomatch hv
  | (.R0, d), _ :: _, hv => by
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

private lemma encD_D1_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (h1 : notHeadD .R1 xs₁) (h2 : notHeadD .R1 xs₂)
    (heq : encGuardedHalf specR ((.R1, d₁) :: xs₁) = encGuardedHalf specR ((.R1, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> encGuardedHalf specR xs₁ = (1 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> encGuardedHalf specR xs₁ =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases xs₁ with
          | nil => rw [encD_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | R1 => exact False.elim (h1 rfl)
              | R0 => rw [encD_head_zero_of_D0] at hhd; nomatch hhd
              | RW => rw [encD_head_zero_of_DW] at hhd; nomatch hhd
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
          rw [lb_pow_1_succ, ListBlank.head_cons] at hhd
          cases xs₂ with
          | nil => rw [encD_nil, head_default] at hhd; nomatch hhd
          | cons g _ =>
              rcases g with ⟨tg, _⟩
              cases tg with
              | R1 => exact False.elim (h2 rfl)
              | R0 => rw [encD_head_zero_of_D0] at hhd; nomatch hhd
              | RW => rw [encD_head_zero_of_DW] at hhd; nomatch hhd
      | succ d₂' =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encD_cons_D1, ← encD_cons_D1] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encD_eq_0001_absurd {xs : List (TokR × ℕ)} (hv : validD xs = true)
    (hnt : notHeadD .RW xs) (t : ListBlank (Fin 2))
    (heq : encGuardedHalf specR xs = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) :
    False := by
  cases xs with
  | nil =>
      rw [encD_nil] at heq
      have h3 := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.tail.head) heq
      simp only [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h3; nomatch h3
  | cons g rest =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | RW => exact hnt rfl
      | R1 =>
          have h0 := congrArg ListBlank.head heq
          rw [encD_head_one_of_D1, ListBlank.head_cons] at h0; nomatch h0
      | R0 =>
          cases rest with
          | nil => nomatch hv
          | cons g2 rest2 =>
              rcases g2 with ⟨tg2, dg2⟩
              cases tg2 with
              | R0 => nomatch hv
              | R1 =>
                  have hd2 : dg < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                  match dg with
                  | 0 =>
                      rw [encD_cons_D0, lb_pow_0_succ, list_pow_zero, ListBlank.append_nil] at heq
                      have ht1 := (lb_cons_inj heq).2
                      have hhd := congrArg ListBlank.head ht1
                      rw [encD_head_one_of_D1, ListBlank.head_cons] at hhd; nomatch hhd
                  | 1 =>
                      rw [encD_cons_D0] at heq
                      change (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR ((.R1, dg2) :: rest2) = _ at heq
                      have hhd := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.head) heq
                      simp only [ListBlank.tail_cons, ListBlank.head_cons, encD_head_one_of_D1] at hhd
                      nomatch hhd
                  | _ + 2 => omega
              | RW =>
                  rw [encD_cons_D0, lb_pow_0_succ, encD_cons_DW, lb_pow_W_succ] at heq
                  have ht3 := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.tail.head) heq
                  cases dg with
                  | zero =>
                      rw [list_pow_zero, ListBlank.append_nil] at ht3
                      simp only [ListBlank.tail_cons, ListBlank.head_cons] at ht3
                      nomatch ht3
                  | succ dg' =>
                      cases dg' with
                      | zero =>
                          rw [lb_pow_0_succ, list_pow_zero, ListBlank.append_nil] at ht3
                          simp only [ListBlank.tail_cons, ListBlank.head_cons] at ht3
                          nomatch ht3
                      | succ dg'' =>
                          rw [lb_pow_0_succ, lb_pow_0_succ] at ht3
                          cases dg'' with
                          | zero =>
                              rw [list_pow_zero, ListBlank.append_nil] at ht3
                              simp only [ListBlank.tail_cons, ListBlank.head_cons] at ht3
                              nomatch ht3
                          | succ _ =>
                              rw [lb_pow_0_succ] at ht3
                              simp only [ListBlank.tail_cons, ListBlank.head_cons] at ht3
                              nomatch ht3

private lemma encD_D0_vs_DW_absurd {d₁ d₂ : ℕ} {xs₁ xs₂ : List (TokR × ℕ)}
    (hv1 : validD ((.R0, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specR ((.R0, d₁) :: xs₁) = encGuardedHalf specR ((.RW, d₂) :: xs₂)) :
    False := by
  rw [encD_cons_DW, lb_pow_W_succ] at heq
  exact encD_eq_0001_absurd hv1 (fun h => nomatch h) _ heq

private lemma encD_DW_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (h1 : notHeadD .RW xs₁) (h2 : notHeadD .RW xs₂)
    (hv1 : validD xs₁ = true) (hv2 : validD xs₂ = true)
    (heq : encGuardedHalf specR ((.RW, d₁) :: xs₁) = encGuardedHalf specR ((.RW, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encD_cons_DW, encD_cons_DW, lb_pow_W_succ 0, lb_pow_W_succ 0, list_pow_zero] at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2⟩
      | succ d₂' =>
          rw [encD_cons_DW, encD_cons_DW, lb_pow_W_succ 0, lb_pow_W_succ (d₂' + 1), list_pow_zero] at heq
          have ht := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
          change encGuardedHalf specR xs₁ =
            ((([0, 0, 0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at ht
          rw [lb_pow_W_succ] at ht
          exact False.elim (encD_eq_0001_absurd hv1 h1 _ ht)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encD_cons_DW, encD_cons_DW, lb_pow_W_succ (d₁' + 1), lb_pow_W_succ 0, list_pow_zero] at heq
          have ht := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
          change ((([0, 0, 0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            encGuardedHalf specR xs₂ at ht
          rw [lb_pow_W_succ] at ht
          exact False.elim (encD_eq_0001_absurd hv2 h2 _ ht.symm)
      | succ d₂' =>
          rw [encD_cons_DW, encD_cons_DW, lb_pow_W_succ (d₁' + 1), lb_pow_W_succ (d₂' + 1)] at heq
          have ht := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
          rw [← encD_cons_DW, ← encD_cons_DW] at ht
          have ⟨hd, hr⟩ := ih d₂' ht
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encD_D0_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (hv1 : validD ((.R0, d₁) :: xs₁) = true) (hv2 : validD ((.R0, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specR ((.R0, d₁) :: xs₁) = encGuardedHalf specR ((.R0, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D0, encD_cons_D0] at heq
          change (0 : Fin 2) >> encGuardedHalf specR xs₁ = (0 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encD_cons_D0, encD_cons_D0] at heq
          change (0 : Fin 2) >> encGuardedHalf specR xs₁ =
            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have ht := (lb_cons_inj heq).2
          rw [← encD_cons_D0] at ht
          cases xs₁ with
          | nil => nomatch hv1
          | cons g₁ rest1 =>
              rcases g₁ with ⟨tg1, dg1⟩
              cases tg1 with
              | R0 => nomatch hv1
              | R1 =>
                  have hhd := congrArg ListBlank.head ht
                  rw [encD_head_one_of_D1, encD_head_zero_of_D0] at hhd; nomatch hhd
              | RW =>
                  have hv2' : validD ((.R0, d₂') :: xs₂) = true := by
                    cases xs₂ with
                    | nil => nomatch hv2
                    | cons g₂ _ =>
                        rcases g₂ with ⟨tg2, _⟩
                        cases tg2 with
                        | R0 => nomatch hv2
                        | RW => exact hv2
                        | R1 =>
                            have h2 : d₂' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv2).1
                            have hv2r := (Bool.and_eq_true _ _ |>.mp hv2).2
                            change (decide (d₂' < 2) && validD _) = true
                            rw [decide_eq_true (by omega), hv2r]; rfl
                  exact False.elim (encD_D0_vs_DW_absurd hv2' ht.symm)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D0, encD_cons_D0] at heq
          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (0 : Fin 2) >> encGuardedHalf specR xs₂ at heq
          have ht := (lb_cons_inj heq).2
          rw [← encD_cons_D0] at ht
          cases xs₂ with
          | nil => nomatch hv2
          | cons g₂ rest2 =>
              rcases g₂ with ⟨tg2, dg2⟩
              cases tg2 with
              | R0 => nomatch hv2
              | R1 =>
                  have hhd := congrArg ListBlank.head ht
                  rw [encD_head_zero_of_D0, encD_head_one_of_D1] at hhd; nomatch hhd
              | RW =>
                  have hv1' : validD ((.R0, d₁') :: xs₁) = true := by
                    cases xs₁ with
                    | nil => nomatch hv1
                    | cons g₁ _ =>
                        rcases g₁ with ⟨tg1, _⟩
                        cases tg1 with
                        | R0 => nomatch hv1
                        | RW => exact hv1
                        | R1 =>
                            have h1 : d₁' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv1).1
                            have hv1r := (Bool.and_eq_true _ _ |>.mp hv1).2
                            change (decide (d₁' < 2) && validD _) = true
                            rw [decide_eq_true (by omega), hv1r]; rfl
                  exact False.elim (encD_D0_vs_DW_absurd hv1' ht)
      | succ d₂' =>
          rw [encD_cons_D0, encD_cons_D0] at heq
          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR xs₁) =
            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specR xs₂) at heq
          have ht := (lb_cons_inj heq).2
          rw [← encD_cons_D0, ← encD_cons_D0] at ht
          have hv1' : validD ((.R0, d₁') :: xs₁) = true := by
            cases xs₁ with
            | nil => nomatch hv1
            | cons g₁ _ =>
                rcases g₁ with ⟨tg1, _⟩
                cases tg1 with
                | R0 => nomatch hv1
                | RW => exact hv1
                | R1 =>
                    have h1 : d₁' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv1).1
                    have hv1r := (Bool.and_eq_true _ _ |>.mp hv1).2
                    change (decide (d₁' < 2) && validD _) = true
                    rw [decide_eq_true (by omega), hv1r]; rfl
          have hv2' : validD ((.R0, d₂') :: xs₂) = true := by
            cases xs₂ with
            | nil => nomatch hv2
            | cons g₂ _ =>
                rcases g₂ with ⟨tg2, _⟩
                cases tg2 with
                | R0 => nomatch hv2
                | RW => exact hv2
                | R1 =>
                    have h2 : d₂' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv2).1
                    have hv2r := (Bool.and_eq_true _ _ |>.mp hv2).2
                    change (decide (d₂' < 2) && validD _) = true
                    rw [decide_eq_true (by omega), hv2r]; rfl
          have ⟨hd, hr⟩ := ih d₂' hv1' hv2' ht
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encD_inj : ∀ {xs₁ xs₂ : List (TokR × ℕ)},
    validD xs₁ = true → validD xs₂ = true →
    encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv2, heq => absurd heq.symm (encD_ne_default_of_valid_cons hv2)
  | _ :: _, [], hv1, _, heq => absurd heq (encD_ne_default_of_valid_cons hv1)
  | (.R1, _) :: _, (.R0, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_one_of_D1, encD_head_zero_of_D0] at h; nomatch h
  | (.R1, _) :: _, (.RW, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_one_of_D1, encD_head_zero_of_DW] at h; nomatch h
  | (.R0, _) :: _, (.R1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_zero_of_D0, encD_head_one_of_D1] at h; nomatch h
  | (.RW, _) :: _, (.R1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_zero_of_DW, encD_head_one_of_D1] at h; nomatch h
  | (.R0, _) :: _, (.RW, _) :: _, hv1, _, heq => False.elim (encD_D0_vs_DW_absurd hv1 heq)
  | (.RW, _) :: _, (.R0, _) :: _, _, hv2, heq => False.elim (encD_D0_vs_DW_absurd hv2 heq.symm)
  | (.R1, d₁) :: rest₁, (.R1, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadD .R1 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => nomatch hv1 | R0 | RW => exact fun h => nomatch h
      have h2 : notHeadD .R1 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => nomatch hv2 | R0 | RW => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encD_D1_cancel d₁ d₂ h1 h2 heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]
  | (.RW, d₁) :: rest₁, (.RW, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadD .RW rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | RW => nomatch hv1 | R0 | R1 => exact fun h => nomatch h
      have h2 : notHeadD .RW rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | RW => nomatch hv2 | R0 | R1 => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encD_DW_cancel d₁ d₂ h1 h2 (validD_tail hv1) (validD_tail hv2) heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]
  | (.R0, d₁) :: rest₁, (.R0, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encD_D0_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]

-- Disjointness between `mCL` (`0, 1, 2, ≥ 5` leading `1`s) and `mCL3` (`3, 4` leading `1`s)
private lemma encD_ne_pfx3_of_valid {D₁ D₂ : List (TokR × ℕ)}
    (hh1 : headD .mCR D₁ = true) (hv1 : validD D₁ = true)
    (hh2 : headD .mCR3 D₂ = true) (hv2 : validD D₂ = true)
    (heq : encGuardedHalf specR D₁ = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR D₂) :
    False := by
  have encD_head_zero_of_noD1 : ∀ {xs : List (TokR × ℕ)}, notHeadD .R1 xs →
      (encGuardedHalf specR xs).head = 0 := by
    intro xs hno
    cases xs with
    | nil => rfl
    | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t with
        | R1 => exact False.elim (hno rfl)
        | R0 => exact encD_head_zero_of_D0 d rest
        | RW => exact encD_head_zero_of_DW d rest
  cases D₁ with
  | nil =>
      rw [encD_nil] at heq
      have h0 := congrArg ListBlank.head heq
      rw [head_default, ListBlank.head_cons] at h0; nomatch h0
  | cons f₁ rest₁ =>
      rcases f₁ with ⟨t₁, d₁⟩
      cases t₁ with
      | R0 =>
          have h0 := congrArg ListBlank.head heq
          rw [encD_head_zero_of_D0, ListBlank.head_cons] at h0; nomatch h0
      | RW =>
          have h0 := congrArg ListBlank.head heq
          rw [encD_head_zero_of_DW, ListBlank.head_cons] at h0; nomatch h0
      | R1 =>
          have hno1 : notHeadD .R1 rest₁ := by
            cases rest₁ with
            | nil => trivial
            | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => nomatch hv1 | R0 | RW => exact fun h => nomatch h
          have hne23 : d₁ ≠ 2 ∧ d₁ ≠ 3 := decide_eq_true_eq.mp hh1
          match d₁ with
          | 0 =>
              rw [encD_cons_D1] at heq
              change (1 : Fin 2) >> encGuardedHalf specR rest₁ = _ at heq
              have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
              rw [encD_head_zero_of_noD1 hno1, ListBlank.head_cons] at hhd; nomatch hhd
          | 1 =>
              rw [encD_cons_D1] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR rest₁ = _ at heq
              have hhd := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj heq).2).2
              rw [encD_head_zero_of_noD1 hno1, ListBlank.head_cons] at hhd; nomatch hhd
          | 2 => exact False.elim (hne23.1 rfl)
          | 3 => exact False.elim (hne23.2 rfl)
          | d₁' + 4 =>
              rw [encD_cons_D1] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                  ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR rest₁) = _ at heq
              have ht3 := (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
              cases D₂ with
              | nil =>
                  rw [encD_nil] at ht3
                  have h0 := congrArg ListBlank.head ht3
                  rw [ListBlank.head_cons, head_default] at h0; nomatch h0
              | cons f₂ rest₂ =>
                  rcases f₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | R0 =>
                      have h0 := congrArg ListBlank.head ht3
                      rw [ListBlank.head_cons, encD_head_zero_of_D0] at h0; nomatch h0
                  | RW =>
                      have h0 := congrArg ListBlank.head ht3
                      rw [ListBlank.head_cons, encD_head_zero_of_DW] at h0; nomatch h0
                  | R1 =>
                      have hd2z : d₂ = 0 := decide_eq_true_eq.mp hh2
                      subst hd2z
                      have hno2 : notHeadD .R1 rest₂ := by
                        cases rest₂ with
                        | nil => trivial
                        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => nomatch hv2 | R0 | RW => exact fun h => nomatch h
                      rw [encD_cons_D1] at ht3
                      change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specR rest₁) =
                          (1 : Fin 2) >> encGuardedHalf specR rest₂ at ht3
                      have ht4 := (lb_cons_inj ht3).2
                      have hhd := congrArg ListBlank.head ht4
                      rw [lb_pow_1_succ, ListBlank.head_cons, encD_head_zero_of_noD1 hno2] at hhd
                      nomatch hhd

-- Nowhere-dense side injectivity

private lemma encN_head_one (f : TokL × ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL (f :: xs)).head = 1 := by
  rcases f with ⟨t, d⟩
  cases t with
  | L1 => rw [encN_cons_N1, lb_pow_1_succ, ListBlank.head_cons]
  | L10 => rw [encN_cons_N10, lb_pow_10_succ, ListBlank.head_cons]

private lemma encN_ne_default_of_cons (f : TokL × ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (f :: xs) ≠ default := by
  intro heq
  have h0 := congrArg ListBlank.head heq
  rw [encN_head_one, head_default] at h0; nomatch h0

private lemma encN_N1_vs_N10_absurd {d₁ d₂ : ℕ} {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validN ((.L1, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specL ((.L1, d₁) :: xs₁) = encGuardedHalf specL ((.L10, d₂) :: xs₂)) :
    False := by
  cases xs₁ with
  | nil => nomatch hv1
  | cons g rest1 =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | L1 => nomatch hv1
      | L10 =>
          conv_lhs at heq => rw [encN_cons_N1, lb_pow_1_succ]
          conv_rhs at heq => rw [encN_cons_N10, lb_pow_10_succ]
          have ht1 := (lb_cons_inj heq).2
          have h1 : (([1] : List (Fin 2)) ^ d₁ +> encGuardedHalf specL ((.L10, dg) :: rest1)).head = 1 := by
            cases d₁ with
            | zero => exact encN_head_one _ _
            | succ _ => rw [lb_pow_1_succ, ListBlank.head_cons]
          have hhd := congrArg ListBlank.head ht1
          rw [h1, ListBlank.head_cons] at hhd; nomatch hhd

private lemma encN_N10_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (h1 : notHeadN .L10 xs₁) (h2 : notHeadN .L10 xs₂)
    (hv1 : validNTail xs₁) (hv2 : validNTail xs₂)
    (heq : encGuardedHalf specL ((.L10, d₁) :: xs₁) = encGuardedHalf specL ((.L10, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  have hnot10 : ∀ {xs : List (TokL × ℕ)}, validNTail xs → notHeadN .L10 xs →
      ∀ t, encGuardedHalf specL xs = (1 : Fin 2) >> (0 : Fin 2) >> t → False := by
    intro xs hv hnt t h
    cases xs with
    | nil =>
        rw [encN_nil] at h
        have h0 := congrArg ListBlank.head h
        rw [head_default, ListBlank.head_cons] at h0; nomatch h0
    | cons g rest =>
        rcases g with ⟨tg, dg⟩
        cases tg with
        | L10 => exact False.elim (hnt rfl)
        | L1 =>
            cases rest with
            | nil => change validN [(.L1, dg)] = true at hv; nomatch hv
            | cons g2 rest2 =>
                rcases g2 with ⟨tg2, dg2⟩
                cases tg2 with
                | L1 => change validN ((.L1, dg) :: (.L1, dg2) :: rest2) = true at hv; nomatch hv
                | L10 =>
                    rw [encN_cons_N1, lb_pow_1_succ] at h
                    have ht1 := (lb_cons_inj h).2
                    have h1' : (([1] : List (Fin 2)) ^ dg +> encGuardedHalf specL ((.L10, dg2) :: rest2)).head = 1 := by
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
          change (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL xs₁ =
            (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj heq).2).2⟩
      | succ d₂' =>
          rw [encN_cons_N10, encN_cons_N10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL xs₁ =
            (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_10_succ] at htail
          exact False.elim (hnot10 hv1 h1 _ htail)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encN_cons_N10, encN_cons_N10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [lb_pow_10_succ] at htail
          exact False.elim (hnot10 hv2 h2 _ htail.symm)
      | succ d₂' =>
          rw [encN_cons_N10, encN_cons_N10] at heq
          change (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> (0 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj (lb_cons_inj heq).2).2
          rw [← encN_cons_N10, ← encN_cons_N10] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encN_N1_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validN ((.L1, d₁) :: xs₁) = true) (hv2 : validN ((.L1, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specL ((.L1, d₁) :: xs₁) = encGuardedHalf specL ((.L1, d₂) :: xs₂)) :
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
          | L1 => nomatch hv1
          | L10 =>
              cases tg₂ with
              | L1 => nomatch hv2
              | L10 =>
                  induction d₁ generalizing d₂ with
                  | zero =>
                      cases d₂ with
                      | zero =>
                          rw [encN_cons_N1, encN_cons_N1] at heq
                          change (1 : Fin 2) >> encGuardedHalf specL ((.L10, dg₁) :: rest₁) =
                            (1 : Fin 2) >> encGuardedHalf specL ((.L10, dg₂) :: rest₂) at heq
                          exact ⟨rfl, (lb_cons_inj heq).2⟩
                      | succ d₂' =>
                          rw [encN_cons_N1, encN_cons_N1] at heq
                          change (1 : Fin 2) >> encGuardedHalf specL ((.L10, dg₁) :: rest₁) =
                            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL ((.L10, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encN_cons_N1] at ht
                          have hv2' : validN ((.L1, d₂') :: (.L10, dg₂) :: rest₂) = true := hv2
                          exact False.elim (encN_N1_vs_N10_absurd hv2' ht.symm)
                  | succ d₁' ih =>
                      cases d₂ with
                      | zero =>
                          rw [encN_cons_N1, encN_cons_N1] at heq
                          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL ((.L10, dg₁) :: rest₁)) =
                            (1 : Fin 2) >> encGuardedHalf specL ((.L10, dg₂) :: rest₂) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encN_cons_N1] at ht
                          have hv1' : validN ((.L1, d₁') :: (.L10, dg₁) :: rest₁) = true := hv1
                          exact False.elim (encN_N1_vs_N10_absurd hv1' ht)
                      | succ d₂' =>
                          rw [encN_cons_N1, encN_cons_N1] at heq
                          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL ((.L10, dg₁) :: rest₁)) =
                            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL ((.L10, dg₂) :: rest₂)) at heq
                          have ht := (lb_cons_inj heq).2
                          rw [← encN_cons_N1, ← encN_cons_N1] at ht
                          have ⟨hd, hr⟩ := ih d₂' hv1 hv2 ht
                          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encN_inj_tail : ∀ {xs₁ xs₂ : List (TokL × ℕ)},
    validNTail xs₁ → validNTail xs₂ →
    encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, _, heq => absurd heq.symm (encN_ne_default_of_cons f _)
  | f :: _, [], _, _, heq => absurd heq (encN_ne_default_of_cons f _)
  | (.L1, d₁) :: rest₁, (.L10, d₂) :: rest₂, hv1, _, heq => by
      change validN ((.L1, d₁) :: rest₁) = true at hv1
      exact False.elim (encN_N1_vs_N10_absurd hv1 heq)
  | (.L10, d₁) :: rest₁, (.L1, d₂) :: rest₂, _, hv2, heq => by
      change validN ((.L1, d₂) :: rest₂) = true at hv2
      exact False.elim (encN_N1_vs_N10_absurd hv2 heq.symm)
  | (.L1, d₁) :: rest₁, (.L1, d₂) :: rest₂, hv1, hv2, heq => by
      change validN ((.L1, d₁) :: rest₁) = true at hv1
      change validN ((.L1, d₂) :: rest₂) = true at hv2
      have ⟨hd, hr⟩ := encN_N1_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encN_inj_tail (validNTail_of_tail hv1) (validNTail_of_tail hv2) hr]
  | (.L10, d₁) :: rest₁, (.L10, d₂) :: rest₂, hv1, hv2, heq => by
      change validN ((.L10, d₁) :: rest₁) = true at hv1
      change validN ((.L10, d₂) :: rest₂) = true at hv2
      have h1 : notHeadN .L10 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => exact fun h => nomatch h | L10 => nomatch hv1
      have h2 : notHeadN .L10 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => exact fun h => nomatch h | L10 => nomatch hv2
      have hv1t := validNTail_of_tail hv1
      have hv2t := validNTail_of_tail hv2
      have ⟨hd, hr⟩ := encN_N10_cancel d₁ d₂ h1 h2 hv1t hv2t heq
      rw [hd, encN_inj_tail hv1t hv2t hr]

private lemma encN_inj {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validN xs₁ = true) (hv2 : validN xs₂ = true)
    (heq : encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂) : xs₁ = xs₂ := by
  have ht1 : validNTail xs₁ := by cases xs₁ with | nil => nomatch hv1 | cons _ _ => exact hv1
  have ht2 : validNTail xs₂ := by cases xs₂ with | nil => nomatch hv2 | cons _ _ => exact hv2
  exact encN_inj_tail ht1 ht2 heq

private lemma listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private lemma evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro ⟨m₁, N₁, D₁⟩ ⟨m₂, N₂, D₂⟩ hv1 hv2 heq
  have ⟨hhd1, hvD1, hvN1⟩ := (evalValid_iff _).mp hv1
  have ⟨hhd2, hvD2, hvN2⟩ := (evalValid_iff _).mp hv2
  dsimp only at hhd1 hvD1 hvN1 hhd2 hvD2 hvN2
  cases m₁ with
  | mAL =>
      cases m₂ with
      | mAL =>
          simp only [evalStackCfg] at heq
          have hN := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.left) heq)
          have hD := congrArg (fun c => c.tape.right) heq
          rw [encN_inj hvN1 hvN2 hN, encD_inj hvD1 hvD2 hD]
      | mCR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCR3 =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mEL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mCR =>
      cases m₂ with
      | mAL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCR =>
          simp only [evalStackCfg] at heq
          have hN := congrArg (fun c => c.tape.left) heq
          have hD := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.right) heq)
          rw [encN_inj hvN1 hvN2 hN, encD_inj hvD1 hvD2 hD]
      | mCR3 =>
          simp only [evalStackCfg] at heq
          have hD := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.right) heq)
          exact False.elim (encD_ne_pfx3_of_valid hhd1 hvD1 hhd2 hvD2 hD)
      | mEL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mCR3 =>
      cases m₂ with
      | mAL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCR =>
          simp only [evalStackCfg] at heq
          have hD := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.right) heq)
          exact False.elim (encD_ne_pfx3_of_valid hhd2 hvD2 hhd1 hvD1 hD.symm)
      | mCR3 =>
          simp only [evalStackCfg] at heq
          have hN := congrArg (fun c => c.tape.left) heq
          have hD3 := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.right) heq)
          have hD : encGuardedHalf specR D₁ = encGuardedHalf specR D₂ :=
            (lb_cons_inj (lb_cons_inj (lb_cons_inj hD3).2).2).2
          rw [encN_inj hvN1 hvN2 hN, encD_inj hvD1 hvD2 hD]
      | mEL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mEL =>
      cases m₂ with
      | mAL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCR3 =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mEL =>
          simp only [evalStackCfg] at heq
          have hN := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.left) heq)
          have hD := congrArg (fun c => c.tape.right) heq
          rw [encN_inj hvN1 hvN2 hN, encD_inj hvD1 hvD2 hD]
      | mFR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mFR =>
      cases m₂ with
      | mAL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCR3 =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mEL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFR =>
          simp only [evalStackCfg] at heq
          have hN := congrArg (fun c => c.tape.left) heq
          have hD := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.right) heq)
          rw [encN_inj hvN1 hvN2 hN, encD_inj hvD1 hvD2 hD]

-- Nowhere-dense side constructive `NoFactor [0, 0, 1]`

private def No001LB (t : ListBlank (Fin 2)) : Prop :=
  ∀ pos : ℕ, ¬ (t.nth pos = 0 ∧ t.nth (pos + 1) = 0 ∧ t.nth (pos + 2) = 1)

private def IsNStream (t : ListBlank (Fin 2)) : Prop :=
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

private lemma no001LB_cons0_stream {t : ListBlank (Fin 2)} (hs : IsNStream t) (h : No001LB t) :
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
  | succ n ih => rw [lb_pow_1_succ]; exact no001LB_cons1 ih

private lemma no001LB_pow10 (n : ℕ) {t : ListBlank (Fin 2)} (hs : IsNStream t) (h : No001LB t) :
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

private lemma isNStream_encN (xs : List (TokL × ℕ)) : IsNStream (encGuardedHalf specL xs) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 => exact Or.inr ⟨_, by rw [encN_cons_N1, lb_pow_1_succ]⟩
      | L10 => exact Or.inr ⟨_, by rw [encN_cons_N10, lb_pow_10_succ]⟩

private lemma no001LB_encN : ∀ xs : List (TokL × ℕ), No001LB (encGuardedHalf specL xs)
  | [] => no001LB_default
  | (.L1, d) :: rs => by rw [encN_cons_N1]; exact no001LB_pow1 (d + 1) (no001LB_encN rs)
  | (.L10, d) :: rs => by
      rw [encN_cons_N10]
      exact no001LB_pow10 (d + 1) (isNStream_encN rs) (no001LB_encN rs)

private theorem nd_truly_nowhere_dense :
    IsTrulyNowhereDenseFamily (fun s => evalOneSidedValid guardSpec s = true)
      (fun s => encGuardedHalf specL s.L) := by
  refine BusyBeaver.isTrulyNowhereDenseFamily_of_noFactor _ _ [(0 : Fin 2), 0, 1] (by decide) ?_
  intro s _ pos hmatch
  have h0 : (encGuardedHalf specL s.L).nth pos = 0 := hmatch 0 (by decide)
  have h1 : (encGuardedHalf specL s.L).nth (pos + 1) = 0 := hmatch 1 (by decide)
  have h2 : (encGuardedHalf specL s.L).nth (pos + 2) = 1 := hmatch 2 (by decide)
  exact no001LB_encN s.L pos ⟨h0, h1, h2⟩

-- ============================================================================
-- Section 6: Push / Dec Validity, Encoding, Bit-Length, & `HalfUpdate` Lemmas
-- ============================================================================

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

-- `pushD1`

private lemma validD_pushD1 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (pushD1 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              change validD ((.R1, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R0 => exact hv
          | RW => exact hv

private lemma headD1_pushD1 (n : ℕ) (xs : List (TokR × ℕ)) (hn : 1 ≤ n) :
    ∃ a rest, pushD1 n xs = (.R1, a) :: rest := by
  cases n with
  | zero => omega
  | succ n' =>
      cases xs with
      | nil => exact ⟨n', [], rfl⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 => exact ⟨d + n' + 1, rest, rfl⟩
          | R0 => exact ⟨n', (.R0, d) :: rest, rfl⟩
          | RW => exact ⟨n', (.RW, d) :: rest, rfl⟩

private lemma encD_pushD1 (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushD1 n xs) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushD1]; rw [encD_cons_D1, encD_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              simp only [pushD1]; rw [encD_cons_D1, encD_cons_D1,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | R0 => simp only [pushD1]; rw [encD_cons_D1]
          | RW => simp only [pushD1]; rw [encD_cons_D1]

private lemma blD_pushD1 (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushD1 n xs) = n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp [pushD1]
  | succ n' =>
      cases xs with
      | nil => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]; omega
          | R0 => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]
          | RW => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]

private lemma huD_pushD1 (n : ℕ) (xs : List (TokR × ℕ)) :
    HalfUpdate specR xs (pushD1 n xs) 0 n false := by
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
          | RW =>
              refine Or.inl ⟨[], [(.R1, n')], (.RW, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

-- `pushDW`

private lemma headDW_pushDW_1 (xs : List (TokR × ℕ)) :
    ∃ w rest, pushDW 1 xs = (.RW, w) :: rest := by
  cases xs with
  | nil => exact ⟨0, [], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | RW => exact ⟨d + 1, rest, rfl⟩
      | R0 => exact ⟨0, (.R0, d) :: rest, rfl⟩
      | R1 => exact ⟨0, (.R1, d) :: rest, rfl⟩

private lemma validD_pushDW (n : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (pushDW n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RW =>
              change validD ((.RW, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R0 => exact hv
          | R1 => exact hv

private lemma encD_pushDW (n : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (pushDW n xs) = (([0, 0, 0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushDW]; rw [encD_cons_DW, encD_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RW =>
              simp only [pushDW]; rw [encD_cons_DW, encD_cons_DW,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | R0 => simp only [pushDW]; rw [encD_cons_DW]
          | R1 => simp only [pushDW]; rw [encD_cons_DW]

private lemma blD_pushDW (n : ℕ) (xs : List (TokR × ℕ)) :
    guardedStackBitLen specR (pushDW n xs) = 4 * n + guardedStackBitLen specR xs := by
  cases n with
  | zero => simp [pushDW]
  | succ n' =>
      cases xs with
      | nil => simp [pushDW, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RW => simp [pushDW, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW]; omega
          | R0 => simp [pushDW, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW]
          | R1 => simp [pushDW, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW]

-- `decD1`, `decD0`, `decDW`, `decN10`

private lemma validD_decD1 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validD ((.R1, d) :: rest) = true) :
    validD (decD1 d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encD_cons_D1_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: rest) =
      (1 : Fin 2) >> encGuardedHalf specR (decD1 d rest) := by
  cases d with
  | zero => rw [encD_cons_D1]; rfl
  | succ _ => rw [encD_cons_D1, decD1, encD_cons_D1, lb_pow_1_succ]

private lemma blD_decD1_cons (d : ℕ) (rest : List (TokR × ℕ)) :
    1 + guardedStackBitLen specR (decD1 d rest) = guardedStackBitLen specR ((.R1, d) :: rest) := by
  cases d with
  | zero => change 1 + guardedStackBitLen specR rest = guardedFrameBitLen specR (.R1, 0) + guardedStackBitLen specR rest; rw [blD_D1]
  | succ d' =>
      change 1 + (guardedFrameBitLen specR (.R1, d') + guardedStackBitLen specR rest) =
        guardedFrameBitLen specR (.R1, d' + 1) + guardedStackBitLen specR rest
      simp only [blD_D1]; omega

private lemma validD_decD0 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validD ((.R0, d) :: rest) = true) :
    validD (decD0 d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ d' =>
      cases rest with
      | nil => nomatch hv
      | cons g _ =>
          rcases g with ⟨tg, _⟩
          cases tg with
          | R0 => nomatch hv
          | RW => exact hv
          | R1 =>
              have h1 : d' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
              have hvr := (Bool.and_eq_true _ _ |>.mp hv).2
              change (decide (d' < 2) && validD _) = true
              rw [decide_eq_true (by omega), hvr]; rfl

private lemma encD_cons_D0_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d) :: rest) =
      (0 : Fin 2) >> encGuardedHalf specR (decD0 d rest) := by
  cases d with
  | zero => rw [encD_cons_D0]; rfl
  | succ _ => rw [encD_cons_D0, decD0, encD_cons_D0, lb_pow_0_succ]

private lemma validD_decDW (d : ℕ) {rest : List (TokR × ℕ)} (hv : validD ((.RW, d) :: rest) = true) :
    validD (decDW d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encD_cons_DW_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RW, d) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decDW d rest) := by
  cases d with
  | zero => rw [encD_cons_DW, lb_pow_W_succ]; rfl
  | succ _ => rw [encD_cons_DW, decDW, encD_cons_DW, lb_pow_W_succ]

private lemma validN_decN10 (d : ℕ) {rest : List (TokL × ℕ)} (hv : validN ((.L10, d) :: rest) = true) :
    validNTail (decN10 d rest) := by
  cases d with
  | zero => exact validNTail_of_tail hv
  | succ _ =>
      change validN ((.L10, _) :: rest) = true
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma validN_decN10_succ (d : ℕ) {rest : List (TokL × ℕ)}
    (hv : validN ((.L10, d + 1) :: rest) = true) :
    validNTail (decN10 d rest) :=
  validN_decN10 d (by cases rest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv)

private lemma encN_cons_N10_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L10, d) :: rest) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (decN10 d rest) := by
  cases d with
  | zero => rw [encN_cons_N10]; rfl
  | succ _ => rw [encN_cons_N10, decN10, encN_cons_N10, lb_pow_10_succ]

-- `pushD0`

private lemma validD_pushD0 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (pushD0 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RW => exact hv
          | R1 =>
              by_cases hlt : n' + 1 < 3
              · change validD (if n' + 1 < 3 then (.R0, n') :: (.R1, d) :: rest else _) = true
                rw [if_pos hlt]
                change (decide (n' < 2) && validD ((.R1, d) :: rest)) = true
                rw [decide_eq_true (by omega), hv]; rfl
              · by_cases heq : n' + 1 = 3
                · change validD (if n' + 1 < 3 then _ else if n' + 1 = 3 then pushDW 1 (decD1 d rest) else _) = true
                  rw [if_neg hlt, if_pos heq]
                  exact validD_pushDW 1 (validD_decD1 d hv)
                · change validD (if n' + 1 < 3 then _ else if n' + 1 = 3 then _ else (.R0, n' - 3) :: pushDW 1 (decD1 d rest)) = true
                  rw [if_neg hlt, if_neg heq]
                  obtain ⟨w, r2, hw⟩ := headDW_pushDW_1 (decD1 d rest)
                  have hvw := validD_pushDW 1 (validD_decD1 d hv)
                  rw [hw] at hvw ⊢
                  exact hvw
          | R0 =>
              cases rest with
              | nil => nomatch hv
              | cons g rest2 =>
                  rcases g with ⟨tg, od⟩
                  cases tg with
                  | R0 => nomatch hv
                  | RW => exact hv
                  | R1 =>
                      have hd2 : d < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                      have hv1 : validD ((.R1, od) :: rest2) = true := (Bool.and_eq_true _ _ |>.mp hv).2
                      set tot := n' + d + 2
                      by_cases hlt : tot < 3
                      · change validD (if tot < 3 then (.R0, tot - 1) :: (.R1, od) :: rest2 else _) = true
                        rw [if_pos hlt]
                        change (decide (tot - 1 < 2) && validD ((.R1, od) :: rest2)) = true
                        rw [decide_eq_true (by omega), hv1]; rfl
                      · by_cases heq : tot = 3
                        · change validD (if tot < 3 then _ else if tot = 3 then pushDW 1 (decD1 od rest2) else _) = true
                          rw [if_neg hlt, if_pos heq]
                          exact validD_pushDW 1 (validD_decD1 od hv1)
                        · change validD (if tot < 3 then _ else if tot = 3 then _ else (.R0, tot - 4) :: pushDW 1 (decD1 od rest2)) = true
                          rw [if_neg hlt, if_neg heq]
                          obtain ⟨w, r3, hw⟩ := headDW_pushDW_1 (decD1 od rest2)
                          have hvw := validD_pushDW 1 (validD_decD1 od hv1)
                          rw [hw] at hvw ⊢
                          exact hvw

private lemma encD_pushD0_aux_D1 (m d : ℕ) (rest : List (TokR × ℕ)) :
    (([0] : List (Fin 2)) ^ (m + 3)) +> encGuardedHalf specR ((.R1, d) :: rest) =
      (([0] : List (Fin 2)) ^ m) +> encGuardedHalf specR (pushDW 1 (decD1 d rest)) := by
  rw [list_pow_add, append_assoc_lb, encD_pushDW, encD_cons_D1_dec]
  rfl

private lemma encD_pushD0 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    encGuardedHalf specR (pushD0 n xs) = (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specR xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushD0, encD_nil]; exact (pow_0_add_default (n' + 1)).symm
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | RW => simp only [pushD0]; rw [encD_cons_D0]
          | R1 =>
              by_cases hlt : n' + 1 < 3
              · change encGuardedHalf specR (if n' + 1 < 3 then (.R0, n') :: (.R1, d) :: rest else _) = _
                rw [if_pos hlt, encD_cons_D0]
              · by_cases heq : n' + 1 = 3
                · change encGuardedHalf specR (if n' + 1 < 3 then _ else if n' + 1 = 3 then pushDW 1 (decD1 d rest) else _) = _
                  rw [if_neg hlt, if_pos heq]
                  have hn2 : n' + 1 = 0 + 3 := by omega
                  rw [hn2, encD_pushD0_aux_D1 0 d rest]; rfl
                · change encGuardedHalf specR (if n' + 1 < 3 then _ else if n' + 1 = 3 then _ else (.R0, n' - 3) :: pushDW 1 (decD1 d rest)) = _
                  rw [if_neg hlt, if_neg heq, encD_cons_D0, show n' + 1 = (n' - 2) + 3 by omega,
                    encD_pushD0_aux_D1 (n' - 2) d rest, show n' - 3 + 1 = n' - 2 by omega]
          | R0 =>
              cases rest with
              | nil => nomatch hv
              | cons g rest2 =>
                  rcases g with ⟨tg, od⟩
                  cases tg with
                  | R0 => nomatch hv
                  | RW =>
                      change encGuardedHalf specR ((.R0, n' + d + 1) :: (.RW, od) :: rest2) = _
                      rw [encD_cons_D0, encD_cons_D0, show n' + d + 1 + 1 = (n' + 1) + (d + 1) by omega,
                        list_pow_add, append_assoc_lb]
                  | R1 =>
                      set tot := n' + d + 2
                      by_cases hlt : tot < 3
                      · change encGuardedHalf specR (if tot < 3 then (.R0, tot - 1) :: (.R1, od) :: rest2 else _) = _
                        rw [if_pos hlt, encD_cons_D0, encD_cons_D0, show tot - 1 + 1 = (n' + 1) + (d + 1) by omega,
                          list_pow_add, append_assoc_lb]
                      · by_cases heq : tot = 3
                        · change encGuardedHalf specR (if tot < 3 then _ else if tot = 3 then pushDW 1 (decD1 od rest2) else _) = _
                          rw [if_neg hlt, if_pos heq, encD_cons_D0, ← append_assoc_lb, ← list_pow_add,
                            show (n' + 1) + (d + 1) = 0 + 3 by omega, encD_pushD0_aux_D1 0 od rest2]; rfl
                        · change encGuardedHalf specR (if tot < 3 then _ else if tot = 3 then _ else (.R0, tot - 4) :: pushDW 1 (decD1 od rest2)) = _
                          rw [if_neg hlt, if_neg heq, encD_cons_D0, encD_cons_D0, ← append_assoc_lb, ← list_pow_add,
                            show (n' + 1) + (d + 1) = (tot - 3) + 3 by omega,
                            encD_pushD0_aux_D1 (tot - 3) od rest2, show tot - 4 + 1 = tot - 3 by omega]

private lemma blD_pushD0_cons (n : ℕ) {f : TokR × ℕ} {rest : List (TokR × ℕ)}
    (hv : validD (f :: rest) = true) :
    guardedStackBitLen specR (pushD0 n (f :: rest)) = n + guardedStackBitLen specR (f :: rest) := by
  cases n with
  | zero => simp [pushD0]
  | succ n' =>
      rcases f with ⟨t, d⟩
      cases t with
      | RW => simp [pushD0, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]
      | R1 =>
          by_cases hlt : n' + 1 < 3
          · change guardedStackBitLen specR (if n' + 1 < 3 then (.R0, n') :: (.R1, d) :: rest else _) = _
            rw [if_pos hlt]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]
          · by_cases heq : n' + 1 = 3
            · change guardedStackBitLen specR (if n' + 1 < 3 then _ else if n' + 1 = 3 then pushDW 1 (decD1 d rest) else _) = _
              rw [if_neg hlt, if_pos heq, blD_pushDW]
              have hdec := blD_decD1_cons d rest
              omega
            · change guardedStackBitLen specR (if n' + 1 < 3 then _ else if n' + 1 = 3 then _ else (.R0, n' - 3) :: pushDW 1 (decD1 d rest)) = _
              rw [if_neg hlt, if_neg heq]
              change guardedFrameBitLen specR (.R0, n' - 3) + guardedStackBitLen specR (pushDW 1 (decD1 d rest)) = _
              rw [blD_D0, blD_pushDW]
              have hdec := blD_decD1_cons d rest
              omega
      | R0 =>
          cases rest with
          | nil => nomatch hv
          | cons g rest2 =>
              rcases g with ⟨tg, od⟩
              cases tg with
              | R0 => nomatch hv
              | RW =>
                  change guardedStackBitLen specR ((.R0, n' + d + 1) :: (.RW, od) :: rest2) = _
                  simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
              | R1 =>
                  set tot := n' + d + 2
                  by_cases hlt : tot < 3
                  · change guardedStackBitLen specR (if tot < 3 then (.R0, tot - 1) :: (.R1, od) :: rest2 else _) = _
                    rw [if_pos hlt]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
                  · by_cases heq : tot = 3
                    · change guardedStackBitLen specR (if tot < 3 then _ else if tot = 3 then pushDW 1 (decD1 od rest2) else _) = _
                      rw [if_neg hlt, if_pos heq, blD_pushDW]
                      change _ = (n' + 1) + (guardedFrameBitLen specR (.R0, d) + guardedStackBitLen specR ((.R1, od) :: rest2))
                      rw [blD_D0]; have hdec := blD_decD1_cons od rest2; omega
                    · change guardedStackBitLen specR (if tot < 3 then _ else if tot = 3 then _ else (.R0, tot - 4) :: pushDW 1 (decD1 od rest2)) = _
                      rw [if_neg hlt, if_neg heq]
                      change guardedFrameBitLen specR (.R0, tot - 4) + guardedStackBitLen specR (pushDW 1 (decD1 od rest2)) =
                        (n' + 1) + (guardedFrameBitLen specR (.R0, d) + guardedStackBitLen specR ((.R1, od) :: rest2))
                      rw [blD_D0, blD_pushDW, blD_D0]; have hdec := blD_decD1_cons od rest2; omega

private lemma huD_pushDW_1_decD1 (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR ((.R1, d) :: rest) (pfx ++ pushDW 1 (decD1 d rest)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ guardedStackBitLen specR pfx + 4 ∧
      (p = true → rd = 1 ∧ wr = guardedStackBitLen specR pfx + 4) := by
  cases d with
  | zero =>
      cases rest with
      | nil =>
          refine ⟨1, guardedStackBitLen specR pfx + 4, false,
            Or.inl ⟨[(.R1, 0)], pfx ++ [(.RW, 0)], [], rfl, by simp [pushDW, decD1], rfl,
              by rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW], rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | RW =>
              refine ⟨1, guardedStackBitLen specR pfx + 4, false,
                Or.inr ⟨[(.R1, 0)], pfx, .RW, dg, dg + 1, r2, rfl, rfl, by decide,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
                  (decide_eq_false (by omega)).symm⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | R0 =>
              refine ⟨1, guardedStackBitLen specR pfx + 4, false,
                Or.inl ⟨[(.R1, 0)], pfx ++ [(.RW, 0)], (.R0, dg) :: r2, rfl,
                  by simp [pushDW, decD1], rfl,
                  by rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW], rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | R1 =>
              refine ⟨1, guardedStackBitLen specR pfx + 4, false,
                Or.inl ⟨[(.R1, 0)], pfx ++ [(.RW, 0)], (.R1, dg) :: r2, rfl,
                  by simp [pushDW, decD1], rfl,
                  by rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW], rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
  | succ d' =>
      refine ⟨1, guardedStackBitLen specR pfx + 4, decide (2 ≤ d' + 1),
        Or.inr ⟨[], pfx ++ [(.RW, 0)], .R1, d' + 1, d', rest, rfl,
          by simp [pushDW, decD1], by decide,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR],
          by rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR],
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD0 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    ∃ rd wr p, HalfUpdate specR xs (pushD0 n xs) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ n + 3 ∧ (p = true → xs ≠ [] ∧ guardedStackBitLen specR xs < guardedStackBitLen specR (pushD0 n xs)) := by
  cases n with
  | zero => exact ⟨0, 0, false, hu_id specR xs, by omega, by omega, fun h => by nomatch h⟩
  | succ n' =>
      cases xs with
      | nil => exact ⟨0, 0, false, hu_id specR [], by omega, by omega, fun h => by nomatch h⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          have hbl_gt : guardedStackBitLen specR ((t, d) :: rest) <
              guardedStackBitLen specR (pushD0 (n' + 1) ((t, d) :: rest)) := by
            rw [blD_pushD0_cons (n' + 1) hv]; omega
          cases t with
          | RW =>
              refine ⟨0, n' + 1, false,
                Or.inl ⟨[], [(.R0, n')], (.RW, d) :: rest, rfl, rfl, rfl,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0], rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | R1 =>
              by_cases hlt : n' + 1 < 3
              · change ∃ rd wr p, HalfUpdate specR ((.R1, d) :: rest)
                    (if n' + 1 < 3 then (.R0, n') :: (.R1, d) :: rest else _) rd wr p ∧ _
                rw [if_pos hlt]
                refine ⟨0, n' + 1, false,
                  Or.inl ⟨[], [(.R0, n')], (.R1, d) :: rest, rfl, rfl, rfl,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0], rfl⟩,
                  by omega, by omega, fun h => by nomatch h⟩
              · by_cases heq : n' + 1 = 3
                · change ∃ rd wr p, HalfUpdate specR ((.R1, d) :: rest)
                      (if n' + 1 < 3 then _ else if n' + 1 = 3 then pushDW 1 (decD1 d rest) else _) rd wr p ∧ _
                  rw [if_neg hlt, if_pos heq]
                  have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huD_pushDW_1_decD1 [] d rest
                  refine ⟨rd, wr, p, ?_, by omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwr; omega, fun _ => ⟨List.cons_ne_nil _ _, hbl_gt⟩⟩
                  simpa using hhu
                · change ∃ rd wr p, HalfUpdate specR ((.R1, d) :: rest)
                      (if n' + 1 < 3 then _ else if n' + 1 = 3 then _ else (.R0, n' - 3) :: pushDW 1 (decD1 d rest)) rd wr p ∧ _
                  rw [if_neg hlt, if_neg heq]
                  have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huD_pushDW_1_decD1 [(.R0, n' - 3)] d rest
                  have hblp : guardedStackBitLen specR [(.R0, n' - 3)] = n' - 2 := by
                    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
                  rw [hblp] at hwr
                  refine ⟨rd, wr, p, hhu, by omega, by omega, fun _ => ⟨List.cons_ne_nil _ _, hbl_gt⟩⟩
          | R0 =>
              cases rest with
              | nil => nomatch hv
              | cons g rest2 =>
                  rcases g with ⟨tg, od⟩
                  cases tg with
                  | R0 => nomatch hv
                  | RW =>
                      refine ⟨0, n' + 1, false,
                        Or.inr ⟨[], [], .R0, d, n' + d + 1, (.RW, od) :: rest2, rfl, rfl, by decide,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, (decide_eq_false (by omega)).symm⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                  | R1 =>
                      have hd2 : d < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                      set tot := n' + d + 2
                      by_cases hlt : tot < 3
                      · change ∃ rd wr p, HalfUpdate specR ((.R0, d) :: (.R1, od) :: rest2)
                            (if tot < 3 then (.R0, tot - 1) :: (.R1, od) :: rest2 else _) rd wr p ∧ _
                        rw [if_pos hlt]
                        refine ⟨0, n' + 1, false,
                          Or.inr ⟨[], [], .R0, d, tot - 1, (.R1, od) :: rest2, rfl, rfl, by decide,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, (decide_eq_false (by omega)).symm⟩,
                          by omega, by omega, fun h => by nomatch h⟩
                      · by_cases heq : tot = 3
                        · change ∃ rd wr p, HalfUpdate specR ((.R0, d) :: (.R1, od) :: rest2)
                              (if tot < 3 then _ else if tot = 3 then pushDW 1 (decD1 od rest2) else _) rd wr p ∧ _
                          rw [if_neg hlt, if_pos heq]
                          have ⟨rd, wr, p, hhu0, hrd0, hwr0, _⟩ := huD_pushDW_1_decD1 [] od rest2
                          have hhu := hu_prepend specR [(.R0, d)] (by simpa using hhu0)
                          have hbl0 : guardedStackBitLen specR [(.R0, d)] = d + 1 := blD_D0 d
                          rw [hbl0] at hhu
                          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwr0
                          refine ⟨(d + 1) + rd, wr, p, hhu, by omega, by omega, fun _ => ⟨List.cons_ne_nil _ _, hbl_gt⟩⟩
                        · change ∃ rd wr p, HalfUpdate specR ((.R0, d) :: (.R1, od) :: rest2)
                              (if tot < 3 then _ else if tot = 3 then _ else (.R0, tot - 4) :: pushDW 1 (decD1 od rest2)) rd wr p ∧ _
                          rw [if_neg hlt, if_neg heq]
                          have ⟨rd, wr, p, hhu0, hrd0, hwr0, _⟩ := huD_pushDW_1_decD1 [(.R0, tot - 4)] od rest2
                          have hhu := hu_prepend specR [(.R0, d)] hhu0
                          have hbl0 : guardedStackBitLen specR [(.R0, d)] = d + 1 := blD_D0 d
                          have hblp : guardedStackBitLen specR [(.R0, tot - 4)] = tot - 3 := by
                            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
                          rw [hbl0] at hhu
                          rw [hblp] at hwr0
                          refine ⟨(d + 1) + rd, wr, p, hhu, by omega, by omega, fun _ => ⟨List.cons_ne_nil _ _, hbl_gt⟩⟩

-- `pushN10`, `pushN1`

private lemma validN_pushN10 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validN xs = true) :
    validN (pushN10 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => nomatch hv
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L10 =>
              change validN ((.L10, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L1 => exact hv

private lemma encN_pushN10 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushN10 n xs) = (([1, 0] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushN10]; rw [encN_cons_N10, encN_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L10 =>
              simp only [pushN10]; rw [encN_cons_N10, encN_cons_N10,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | L1 => simp only [pushN10]; rw [encN_cons_N10]

private lemma blN_pushN10 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushN10 n xs) = 2 * n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp [pushN10]
  | succ n' =>
      cases xs with
      | nil => simp [pushN10, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N10]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L10 => simp [pushN10, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N10]; omega
          | L1 => simp [pushN10, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N10]

private lemma validN_pushN1_of_tail (n : ℕ) (hn : 1 ≤ n) {xs : List (TokL × ℕ)} (hv : validNTail xs) :
    validN (pushN1 n xs) = true := by
  cases n with
  | zero => omega
  | succ n' =>
      cases xs with
      | nil => cases n' <;> rfl
      | cons f rest =>
          change validN (f :: rest) = true at hv
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              change validN ((.L1, d + n' + 1) :: rest) = true
              cases rest with
              | nil => nomatch hv
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L10 => exact hv

private lemma encN_pushN1 (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushN1 n xs) = (([1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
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
          | L1 =>
              simp only [pushN1]; rw [encN_cons_N1, encN_cons_N1,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | L10 => simp only [pushN1]; rw [encN_cons_N1]

private lemma blN_pushN1 (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushN1 n xs) = n + (if xs = [] ∧ 1 ≤ n then 1 else 0) + guardedStackBitLen specL xs := by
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
          | L1 => simp [pushN1, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N1]; omega
          | L10 => simp [pushN1, guardedStackBitLen_nil, guardedStackBitLen_cons, blN_N1]

private lemma blN_pushN1_ge (n : ℕ) (xs : List (TokL × ℕ)) :
    n + guardedStackBitLen specL xs ≤ guardedStackBitLen specL (pushN1 n xs) := by
  rw [blN_pushN1]; omega

private lemma huN_pushN1 (n : ℕ) (xs : List (TokL × ℕ)) :
    ∃ wr, HalfUpdate specL xs (pushN1 n xs) 0 wr false ∧ wr ≤ n + 1 := by
  cases n with
  | zero => exact ⟨0, hu_id specL xs, by omega⟩
  | succ n' =>
      cases xs with
      | nil =>
          cases n' with
          | zero => refine ⟨2, Or.inl ⟨[], [(.L10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by omega⟩
          | succ n'' =>
              refine ⟨n'' + 3, Or.inl ⟨[], [(.L1, n''), (.L10, 0)], [], rfl, rfl, rfl, ?_, rfl⟩, by omega⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              refine ⟨n' + 1, Or.inr ⟨[], [], .L1, d, d + n' + 1, rest, rfl, rfl, by decide, ?_, ?_, ?_⟩, by omega⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega
              · exact (decide_eq_false (by omega)).symm
          | L10 =>
              refine ⟨n' + 1, Or.inl ⟨[], [(.L1, n')], (.L10, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩, by omega⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma huN_prepend_pushN1 (n : ℕ) (hn : 1 ≤ n) (w : List (TokL × ℕ))
    (Ns : List (TokL × ℕ)) (hNs : Ns ≠ []) :
    HalfUpdate specL Ns (w ++ pushN1 n Ns) 0 (guardedStackBitLen specL w + n) false := by
  cases n with
  | zero => omega
  | succ n' =>
      cases Ns with
      | nil => exact False.elim (hNs rfl)
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L1 =>
              refine Or.inr ⟨[], w, .L1, d, d + n' + 1, rest, rfl, rfl, by decide,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
              · exact (decide_eq_false (by omega)).symm
          | L10 =>
              refine Or.inl ⟨[], w ++ [(.L1, n')], (.L10, d) :: rest, rfl,
                by change w ++ ((.L1, n') :: (.L10, d) :: rest) = _; rw [List.append_assoc]; rfl,
                rfl, ?_, rfl⟩
              rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma pushN10_pushN1_eq (q : ℕ) (n : ℕ) (hn : 1 ≤ n) (Ns : List (TokL × ℕ)) (hNs : Ns ≠ []) :
    pushN10 q (pushN1 n Ns) = (match q with | 0 => [] | q' + 1 => [(.L10, q')]) ++ pushN1 n Ns := by
  cases n with
  | zero => omega
  | succ n' =>
      cases Ns with
      | nil => exact False.elim (hNs rfl)
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases q with
          | zero => rfl
          | succ q' => cases t <;> rfl

-- `mkCL`, `consumeZeros`, `mkDAsweepOdd`, `mkDAsweepEven`

private lemma headD_mkCL {Ds : List (TokR × ℕ)} (hv : validD Ds = true) (Ns : List (TokL × ℕ)) :
    headD (mkCL Ds Ns).mode (mkCL Ds Ns).R = true := by
  cases Ds with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | RW => rfl
      | R1 =>
          match d with
          | 0 | 1 | d' + 4 => rfl
          | 2 =>
              change headD .mCR3 rest = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => nomatch hv | R0 | RW => rfl
          | 3 => rfl

private lemma validD_mkCL {Ds : List (TokR × ℕ)} (hv : validD Ds = true) (Ns : List (TokL × ℕ)) :
    validD (mkCL Ds Ns).R = true := by
  cases Ds with
  | nil => exact hv
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | RW => exact hv
      | R1 =>
          match d with
          | 0 | 1 | d' + 4 => exact hv
          | 2 => exact validD_tail hv
          | 3 =>
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma eval_mkCL (Ds : List (TokR × ℕ)) (Ns : List (TokL × ℕ)) :
    evalStackCfg (mkCL Ds Ns) = evalStackCfg ⟨.mCR, Ns, Ds⟩ := by
  cases Ds with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | RW => rfl
      | R1 =>
          match d with
          | 0 | 1 | d' + 4 => rfl
          | 2 =>
              simp only [mkCL, evalStackCfg, encD_cons_D1]
              rfl
          | 3 =>
              simp only [mkCL, evalStackCfg, encD_cons_D1]
              rfl

private lemma mkCL_fieldN (Ds : List (TokR × ℕ)) (Ns : List (TokL × ℕ)) :
    (mkCL Ds Ns).L = Ns := by
  cases Ds with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | RW => rfl
      | R1 =>
          match d with
          | 0 | 1 | 2 | 3 | _ + 4 => rfl

private lemma mkCL_fieldN_valid (ds : List (TokR × ℕ)) {Ns : List (TokL × ℕ)}
    (hv : validN Ns = true) : validN (mkCL ds Ns).L = true := by
  rw [mkCL_fieldN]; exact hv

private lemma eval_mkCL_eta (Ds : List (TokR × ℕ)) (Ns : List (TokL × ℕ)) :
    evalStackCfg ⟨(mkCL Ds Ns).mode, (mkCL Ds Ns).L, (mkCL Ds Ns).R⟩ =
      evalStackCfg ⟨.mCR, Ns, Ds⟩ :=
  eval_mkCL Ds Ns

private lemma consumeZeros_spec (need : ℕ) {xs ys : List (TokR × ℕ)} (hv : validD xs = true)
    (hc : consumeZeros need xs = some ys) :
    validD ys = true ∧
      encGuardedHalf specR xs = (([0] : List (Fin 2)) ^ need) +> encGuardedHalf specR ys := by
  cases xs with
  | nil =>
      simp only [consumeZeros] at hc
      cases Option.some.inj hc
      exact ⟨rfl, by rw [encD_nil, pow_0_add_default]⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 | RW => simp only [consumeZeros] at hc; nomatch hc
      | R0 =>
          simp only [consumeZeros] at hc
          by_cases hle : need ≤ d + 1
          · have hble : Nat.ble need (d + 1) = true := Nat.ble_eq.mpr hle
            rw [hble] at hc; simp only [↓reduceIte] at hc
            -- handle `if rem == 0`
            split at hc
            · rename_i hz
              cases Option.some.inj hc
              have hrem0 : d + 1 = need := by
                have hz' : d + 1 - need = 0 := beq_iff_eq.mp hz
                omega
              refine ⟨validD_tail hv, ?_⟩
              rw [encD_cons_D0, hrem0]
            · rename_i hz
              cases Option.some.inj hc
              have hpos : 1 ≤ d + 1 - need := by
                by_contra hlt
                have h0 : d + 1 - need = 0 := by omega
                exact hz (beq_iff_eq.mpr h0)
              have hv_dec : validD ((.R0, (d + 1 - need) - 1) :: rest) = true := by
                cases rest with
                | nil => nomatch hv
                | cons g r2 =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | R0 => nomatch hv
                    | RW => exact hv
                    | R1 =>
                        have hd2 : d < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                        have hvr := (Bool.and_eq_true _ _ |>.mp hv).2
                        change (decide ((d + 1 - need) - 1 < 2) && validD _) = true
                        rw [decide_eq_true (by omega), hvr]; rfl
              refine ⟨hv_dec, ?_⟩
              rw [encD_cons_D0, encD_cons_D0, ← append_assoc_lb, ← list_pow_add,
                show need + ((d + 1 - need) - 1 + 1) = d + 1 by omega]
          · have hble : Nat.ble need (d + 1) = false := by
              cases h : Nat.ble need (d + 1) with
              | false => rfl
              | true => exact False.elim (hle (Nat.ble_eq.mp h))
            rw [hble] at hc; nomatch hc

private lemma validD_mkDAsweepOdd (k : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (mkDAsweepOdd k xs) = true :=
  validD_pushD1 (4 * k) (validD_pushD0 (4 * k - 1) (validD_pushD1 1 hv))

private lemma validD_mkDAsweepEven (k : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    validD (mkDAsweepEven k xs) = true :=
  validD_pushD0 1 (validD_pushD1 (4 * k + 1) (validD_pushD0 (4 * k - 1) (validD_pushD1 1 hv)))

private lemma encD_mkDAsweepOdd (k : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    encGuardedHalf specR (mkDAsweepOdd k xs) =
      (([1] : List (Fin 2)) ^ (4 * k)) +>
        ((([0] : List (Fin 2)) ^ (4 * k - 1)) +>
          ((1 : Fin 2) >> encGuardedHalf specR xs)) := by
  rw [mkDAsweepOdd, encD_pushD1, encD_pushD0 (4 * k - 1) (validD_pushD1 1 hv), encD_pushD1]; rfl

private lemma encD_mkDAsweepEven (k : ℕ) {xs : List (TokR × ℕ)} (hv : validD xs = true) :
    encGuardedHalf specR (mkDAsweepEven k xs) =
      (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * k + 1)) +>
        ((([0] : List (Fin 2)) ^ (4 * k - 1)) +>
          ((1 : Fin 2) >> encGuardedHalf specR xs))) := by
  have hv1 : validD (pushD1 (4 * k + 1) (pushD0 (4 * k - 1) (pushD1 1 xs))) = true :=
    validD_pushD1 (4 * k + 1) (validD_pushD0 (4 * k - 1) (validD_pushD1 1 hv))
  rw [mkDAsweepEven, encD_pushD0 1 hv1, encD_pushD1, encD_pushD0 (4 * k - 1) (validD_pushD1 1 hv), encD_pushD1]; rfl

private lemma blD_pushD0_pushD1_1 (m : ℕ) (xs : List (TokR × ℕ)) (hv : validD xs = true) :
    guardedStackBitLen specR (pushD0 m (pushD1 1 xs)) = m + 1 + guardedStackBitLen specR xs := by
  obtain ⟨a, r, hr⟩ := headD1_pushD1 1 xs (by omega)
  have hv1 := validD_pushD1 1 hv
  rw [hr] at hv1 ⊢
  rw [blD_pushD0_cons m hv1, ← hr, blD_pushD1]; omega

private lemma blD_mkDAsweepOdd (k : ℕ) (xs : List (TokR × ℕ)) (hv : validD xs = true) :
    guardedStackBitLen specR (mkDAsweepOdd k xs) = 4 * k + (4 * k - 1) + 1 + guardedStackBitLen specR xs := by
  rw [mkDAsweepOdd, blD_pushD1, blD_pushD0_pushD1_1 _ _ hv]; omega

private lemma blD_mkDAsweepEven (k : ℕ) (xs : List (TokR × ℕ)) (hv : validD xs = true) :
    guardedStackBitLen specR (mkDAsweepEven k xs) =
      1 + (4 * k + 1) + (4 * k - 1) + 1 + guardedStackBitLen specR xs := by
  have hv1 : validD (pushD0 (4 * k - 1) (pushD1 1 xs)) = true := validD_pushD0 _ (validD_pushD1 1 hv)
  obtain ⟨a, r, hr⟩ := headD1_pushD1 (4 * k + 1) (pushD0 (4 * k - 1) (pushD1 1 xs)) (by omega)
  have hv2 := validD_pushD1 (4 * k + 1) hv1
  rw [mkDAsweepEven]; rw [hr] at hv2 ⊢
  rw [blD_pushD0_cons 1 hv2, ← hr, blD_pushD1, blD_pushD0_pushD1_1 _ _ hv]; omega

-- Unified `HalfUpdate` for `A_sweep_odd` / `A_sweep_even`:
-- Given `consumeZeros (4*k - 3) restD = some rem`, splits cleanly across `restD` (`[]` / `(.D0, d) :: r` with `rem = 0` or `rem > 0`)!

private lemma pushDW_1_decD1_0_DW (dw : ℕ) (r : List (TokR × ℕ)) :
    pushDW 1 (decD1 0 ((.RW, dw) :: r)) = (.RW, dw + 1) :: r := rfl

private lemma pushDW_1_decD1_D0 (a : ℕ) (r : List (TokR × ℕ)) :
    pushDW 1 (decD1 0 ((.R0, a) :: r)) = (.RW, 0) :: (.R0, a) :: r := rfl

private lemma pushDW_1_decD1_succ_D1 (d1 : ℕ) (r : List (TokR × ℕ)) :
    pushDW 1 (decD1 (d1 + 1) r) = (.RW, 0) :: (.R1, d1) :: r := rfl

private lemma huD_asweep_odd (k : ℕ) (hk : 1 ≤ k) {restD rem : List (TokR × ℕ)}
    (hv : validD ((.R1, 0) :: restD) = true)
    (hc : consumeZeros (4 * k - 3) restD = some rem) :
    ∃ rd wr p, HalfUpdate specR ((.R1, 0) :: restD) (mkDAsweepOdd k rem) rd wr p ∧
      rd ≤ 4 * k ∧ wr ≤ 8 * k ∧
      (p = true → guardedStackBitLen specR ((.R1, 0) :: restD) <
        guardedStackBitLen specR (mkDAsweepOdd k rem)) := by
  have hvR : validD restD = true := validD_tail hv
  have hk_cases : k = 1 ∨ 2 ≤ k := by omega
  cases restD with
  | nil =>
      simp only [consumeZeros] at hc; cases Option.some.inj hc
      refine ⟨1, guardedStackBitLen specR (mkDAsweepOdd k []), false,
        Or.inl ⟨[(.R1, 0)], mkDAsweepOdd k [], [], rfl, by simp, rfl, rfl, rfl⟩,
        by omega, ?_, fun h => by nomatch h⟩
      rw [blD_mkDAsweepOdd k [] rfl]; change 4 * k + (4 * k - 1) + 1 + 0 ≤ 8 * k; omega
  | cons f r =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | R1 | RW => simp only [consumeZeros] at hc; nomatch hc
      | R0 =>
          simp only [consumeZeros] at hc
          by_cases hle : 4 * k - 3 ≤ df + 1
          · have hble : Nat.ble (4 * k - 3) (df + 1) = true := Nat.ble_eq.mpr hle
            rw [hble] at hc; simp only [↓reduceIte] at hc
            by_cases hrem : df + 1 - (4 * k - 3) = 0
            · have hbeq : (df + 1 - (4 * k - 3) == 0) = true := beq_iff_eq.mpr hrem
              rw [hbeq, if_pos rfl] at hc; cases Option.some.inj hc
              have hdf : df = 4 * k - 4 := by omega
              cases rem with
              | nil => nomatch hvR
              | cons g r2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R0 => nomatch hvR
                  | R1 =>
                      have hshape : ∃ pfx, mkDAsweepOdd k ((.R1, dg) :: r2) = pfx ++ (.R1, dg) :: r2 ∧
                          guardedStackBitLen specR pfx = 8 * k := by
                        rcases hk_cases with rfl | hk2
                        · refine ⟨[(.R1, 3), (.RW, 0)], rfl, by decide⟩
                        · refine ⟨[(.R1, 4 * k - 1), (.R0, 4 * k - 5), (.RW, 0)], ?_,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩
                          conv_lhs => rw [mkDAsweepOdd, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                          change pushD1 (4 * k) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                            (.R0, (4 * k - 2) - 3) :: pushDW 1 (decD1 (dg + 1) r2)) = _
                          rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_succ_D1,
                            show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                          conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega]
                          rfl
                      obtain ⟨pfx, hpfx, hblp⟩ := hshape
                      rw [hpfx]
                      refine ⟨4 * k - 2, 8 * k, false,
                        Or.inl ⟨[(.R1, 0), (.R0, df)], pfx, (.R1, dg) :: r2, rfl, rfl,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, hblp.symm, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                  | RW =>
                      have hshape : ∃ pfx, mkDAsweepOdd k ((.RW, dg) :: r2) = pfx ++ (.RW, dg + 1) :: r2 ∧
                          guardedStackBitLen specR pfx = 8 * k - 4 := by
                        rcases hk_cases with rfl | hk2
                        · refine ⟨[(.R1, 3)], rfl, by decide⟩
                        · refine ⟨[(.R1, 4 * k - 1), (.R0, 4 * k - 5)], ?_,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩
                          conv_lhs => rw [mkDAsweepOdd, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                          change pushD1 (4 * k) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                            (.R0, (4 * k - 2) - 3) :: pushDW 1 (decD1 0 ((.RW, dg) :: r2))) = _
                          rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_0_DW,
                            show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                          conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega]
                          rfl
                      obtain ⟨pfx, hpfx, hblp⟩ := hshape
                      rw [hpfx]
                      refine ⟨4 * k - 2, 8 * k, false,
                        Or.inr ⟨[(.R1, 0), (.R0, df)], pfx, .RW, dg, dg + 1, r2, rfl, rfl, by decide,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
                          by rw [hblp, show dg + 1 - dg = 1 by omega]; dsimp [specR]; omega, (decide_eq_false (by omega)).symm⟩,
                        by omega, by omega, fun h => by nomatch h⟩
            · have hbeq : (df + 1 - (4 * k - 3) == 0) = false := by
                cases hb : (df + 1 - (4 * k - 3) == 0) with
                | false => rfl
                | true => exact False.elim (hrem (beq_iff_eq.mp hb))
              rw [hbeq, if_neg Bool.false_ne_true] at hc; cases Option.some.inj hc
              set a := df + 1 - (4 * k - 3) - 1
              have hdf_eq : df = a + (4 * k - 3) := by omega
              have hshape : ∃ pfx, mkDAsweepOdd k ((.R0, a) :: r) = pfx ++ (.R0, a) :: r ∧
                  guardedStackBitLen specR pfx = 8 * k := by
                rcases hk_cases with rfl | hk2
                · refine ⟨[(.R1, 3), (.RW, 0)], rfl, by decide⟩
                · refine ⟨[(.R1, 4 * k - 1), (.R0, 4 * k - 5), (.RW, 0)], ?_,
                    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩
                  conv_lhs => rw [mkDAsweepOdd, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                  change pushD1 (4 * k) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                    (.R0, (4 * k - 2) - 3) :: pushDW 1 (decD1 0 ((.R0, a) :: r))) = _
                  rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_D0,
                    show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                  conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega]
                  rfl
              obtain ⟨pfx, hpfx, hblp⟩ := hshape
              rw [hpfx]
              refine ⟨4 * k - 2, 8 * k, decide (a < df ∧ 2 ≤ df),
                Or.inr ⟨[(.R1, 0)], pfx, .R0, df, a, r, rfl, rfl, by decide,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
                  by rw [hblp, show a - df = 0 by omega]; simp only [Nat.zero_mul, Nat.add_zero], rfl⟩,
                by omega, by omega, fun _ => ?_⟩
              rw [← hpfx, blD_mkDAsweepOdd k ((.R0, a) :: r) (by
                cases r with
                | nil => nomatch hvR
                | cons g r2 =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | R0 => nomatch hvR
                    | RW => exact hvR
                    | R1 =>
                        have hd2 : df < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hvR).1
                        have hvr := (Bool.and_eq_true _ _ |>.mp hvR).2
                        change (decide (a < 2) && validD _) = true
                        rw [decide_eq_true (by omega), hvr]; rfl)]
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · have hble : Nat.ble (4 * k - 3) (df + 1) = false := by
              cases hb : Nat.ble (4 * k - 3) (df + 1) with
              | false => rfl
              | true => exact False.elim (hle (Nat.ble_eq.mp hb))
            rw [hble] at hc; nomatch hc

private lemma huD_asweep_even (k : ℕ) (hk : 1 ≤ k) {restD rem : List (TokR × ℕ)}
    (hv : validD ((.R1, 0) :: restD) = true)
    (hc : consumeZeros (4 * k - 3) restD = some rem) :
    ∃ rd wr p, HalfUpdate specR ((.R1, 0) :: restD) (mkDAsweepEven k rem) rd wr p ∧
      rd ≤ 4 * k ∧ wr ≤ 8 * k + 2 ∧
      (p = true → guardedStackBitLen specR ((.R1, 0) :: restD) <
        guardedStackBitLen specR (mkDAsweepEven k rem)) := by
  have hvR : validD restD = true := validD_tail hv
  have hk_cases : k = 1 ∨ 2 ≤ k := by omega
  cases restD with
  | nil =>
      simp only [consumeZeros] at hc; cases Option.some.inj hc
      refine ⟨1, guardedStackBitLen specR (mkDAsweepEven k []), false,
        Or.inl ⟨[(.R1, 0)], mkDAsweepEven k [], [], rfl, by simp, rfl, rfl, rfl⟩,
        by omega, ?_, fun h => by nomatch h⟩
      rw [blD_mkDAsweepEven k [] rfl]; change 1 + (4 * k + 1) + (4 * k - 1) + 1 + 0 ≤ 8 * k + 2; omega
  | cons f r =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | R1 | RW => simp only [consumeZeros] at hc; nomatch hc
      | R0 =>
          simp only [consumeZeros] at hc
          by_cases hle : 4 * k - 3 ≤ df + 1
          · have hble : Nat.ble (4 * k - 3) (df + 1) = true := Nat.ble_eq.mpr hle
            rw [hble] at hc; simp only [↓reduceIte] at hc
            by_cases hrem : df + 1 - (4 * k - 3) = 0
            · have hbeq : (df + 1 - (4 * k - 3) == 0) = true := beq_iff_eq.mpr hrem
              rw [hbeq, if_pos rfl] at hc; cases Option.some.inj hc
              have hdf : df = 4 * k - 4 := by omega
              cases rem with
              | nil => nomatch hvR
              | cons g r2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R0 => nomatch hvR
                  | R1 =>
                      have hshape : ∃ pfx, mkDAsweepEven k ((.R1, dg) :: r2) = pfx ++ (.R1, dg) :: r2 ∧
                          guardedStackBitLen specR pfx = 8 * k + 2 := by
                        rcases hk_cases with rfl | hk2
                        · refine ⟨[(.R0, 0), (.R1, 4), (.RW, 0)], rfl, by decide⟩
                        · refine ⟨[(.R0, 0), (.R1, 4 * k), (.R0, 4 * k - 5), (.RW, 0)], ?_,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩
                          conv_lhs => rw [mkDAsweepEven, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                          change pushD0 1 (pushD1 (4 * k + 1) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                            (.R0, (4 * k - 2) - 3) :: pushDW 1 (decD1 (dg + 1) r2))) = _
                          rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_succ_D1,
                            show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                          rfl
                      obtain ⟨pfx, hpfx, hblp⟩ := hshape
                      rw [hpfx]
                      refine ⟨4 * k - 2, 8 * k + 2, false,
                        Or.inl ⟨[(.R1, 0), (.R0, df)], pfx, (.R1, dg) :: r2, rfl, rfl,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, hblp.symm, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                  | RW =>
                      have hshape : ∃ pfx, mkDAsweepEven k ((.RW, dg) :: r2) = pfx ++ (.RW, dg + 1) :: r2 ∧
                          guardedStackBitLen specR pfx = 8 * k - 2 := by
                        rcases hk_cases with rfl | hk2
                        · refine ⟨[(.R0, 0), (.R1, 4)], rfl, by decide⟩
                        · refine ⟨[(.R0, 0), (.R1, 4 * k), (.R0, 4 * k - 5)], ?_,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩
                          conv_lhs => rw [mkDAsweepEven, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                          change pushD0 1 (pushD1 (4 * k + 1) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                            (.R0, (4 * k - 2) - 3) :: pushDW 1 (decD1 0 ((.RW, dg) :: r2)))) = _
                          rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_0_DW,
                            show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                          rfl
                      obtain ⟨pfx, hpfx, hblp⟩ := hshape
                      rw [hpfx]
                      refine ⟨4 * k - 2, 8 * k + 2, false,
                        Or.inr ⟨[(.R1, 0), (.R0, df)], pfx, .RW, dg, dg + 1, r2, rfl, rfl, by decide,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
                          by rw [hblp, show dg + 1 - dg = 1 by omega]; dsimp [specR]; omega, (decide_eq_false (by omega)).symm⟩,
                        by omega, by omega, fun h => by nomatch h⟩
            · have hbeq : (df + 1 - (4 * k - 3) == 0) = false := by
                cases hb : (df + 1 - (4 * k - 3) == 0) with
                | false => rfl
                | true => exact False.elim (hrem (beq_iff_eq.mp hb))
              rw [hbeq, if_neg Bool.false_ne_true] at hc; cases Option.some.inj hc
              set a := df + 1 - (4 * k - 3) - 1
              have hdf_eq : df = a + (4 * k - 3) := by omega
              have hshape : ∃ pfx, mkDAsweepEven k ((.R0, a) :: r) = pfx ++ (.R0, a) :: r ∧
                  guardedStackBitLen specR pfx = 8 * k + 2 := by
                rcases hk_cases with rfl | hk2
                · refine ⟨[(.R0, 0), (.R1, 4), (.RW, 0)], rfl, by decide⟩
                · refine ⟨[(.R0, 0), (.R1, 4 * k), (.R0, 4 * k - 5), (.RW, 0)], ?_,
                    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega⟩
                  conv_lhs => rw [mkDAsweepEven, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                  change pushD0 1 (pushD1 (4 * k + 1) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                    (.R0, (4 * k - 2) - 3) :: pushDW 1 (decD1 0 ((.R0, a) :: r)))) = _
                  rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_D0,
                    show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                  rfl
              obtain ⟨pfx, hpfx, hblp⟩ := hshape
              rw [hpfx]
              refine ⟨4 * k - 2, 8 * k + 2, decide (a < df ∧ 2 ≤ df),
                Or.inr ⟨[(.R1, 0)], pfx, .R0, df, a, r, rfl, rfl, by decide,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
                  by rw [hblp, show a - df = 0 by omega]; simp only [Nat.zero_mul, Nat.add_zero], rfl⟩,
                by omega, by omega, fun _ => ?_⟩
              rw [← hpfx, blD_mkDAsweepEven k ((.R0, a) :: r) (by
                cases r with
                | nil => nomatch hvR
                | cons g r2 =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | R0 => nomatch hvR
                    | RW => exact hvR
                    | R1 =>
                        have hd2 : df < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hvR).1
                        have hvr := (Bool.and_eq_true _ _ |>.mp hvR).2
                        change (decide (a < 2) && validD _) = true
                        rw [decide_eq_true (by omega), hvr]; rfl)]
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
          · have hble : Nat.ble (4 * k - 3) (df + 1) = false := by
              cases hb : Nat.ble (4 * k - 3) (df + 1) with
              | false => rfl
              | true => exact False.elim (hle (Nat.ble_eq.mp hb))
            rw [hble] at hc; nomatch hc

-- ============================================================================
-- Section 7: Raw-TM Micro-Steps, Live Inductive Sweeps, & Fixed-Step Blocks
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
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ = none := rfl
private lemma raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{2}}> R) := rfl
private lemma raw_B1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{5}}> R) := rfl
private lemma raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ = some (L <{{3}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{4}}> R) := rfl
private lemma raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ = some (L <{{1}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ = some (L <{{3}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_E0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{1}}> R) := rfl
private lemma raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{2}}> R) := rfl
private lemma raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{0}}> R) := rfl
private lemma raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ = some (L <{{5}} ((0 : Fin 2) >> R)) := rfl

-- Live elementary inductive sweeps

theorem sweep_AR_1 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ k) +> N)) <{{3}} (D)) [target_tm]⊢^{k}
      ((N) <{{3}} (((([1] : List (Fin 2)) ^ k) +> D))) := by
  induction k generalizing D with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm ((((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> N))) <{{3}} (D)) =
          some ((((([1] : List (Fin 2)) ^ k) +> N)) <{{3}} (((1 : Fin 2) >> D))) := step_headL (raw_D1 _ _)
      have hcomp := mstep_cons h1 (ih ((1 : Fin 2) >> D))
      have hpow : ((([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> D)) =
          ((([1] : List (Fin 2)) ^ (k + 1)) +> D) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

theorem sweep_ER_1 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ k) +> N)) <{{5}} (D)) [target_tm]⊢^{k}
      ((N) <{{5}} (((([0] : List (Fin 2)) ^ k) +> D))) := by
  induction k generalizing D with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm ((((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> N))) <{{5}} (D)) =
          some ((((([1] : List (Fin 2)) ^ k) +> N)) <{{5}} (((0 : Fin 2) >> D))) := step_headL (raw_F1 _ _)
      have hcomp := mstep_cons h1 (ih ((0 : Fin 2) >> D))
      have hpow : ((([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> D)) =
          ((([0] : List (Fin 2)) ^ (k + 1)) +> D) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

theorem sweep_CL_11 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((N) {{2}}> (((([1, 1] : List (Fin 2)) ^ k) +> D))) [target_tm]⊢^{2 * k}
      ((((([0, 1] : List (Fin 2)) ^ k) +> N)) {{2}}> (D)) := by
  induction k generalizing N with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm ((N) {{2}}> (((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D)))) =
          some ((((1 : Fin 2) >> N)) {{4}}> (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D)))) := step_headR (raw_C1 _ _)
      have h2 : step target_tm ((((1 : Fin 2) >> N)) {{4}}> (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D)))) =
          some ((((0 : Fin 2) >> ((1 : Fin 2) >> N))) {{2}}> (((([1, 1] : List (Fin 2)) ^ k) +> D))) := step_headR (raw_E1 _ _)
      have htail := ih ((0 : Fin 2) >> (1 : Fin 2) >> N)
      have hcomp := mstep_cons h1 (mstep_cons h2 htail)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hcomp
      have hpow : ((([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> N)) =
          ((([0, 1] : List (Fin 2)) ^ (k + 1)) +> N) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

theorem sweep_DL_11 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((N) {{4}}> (((([1, 1] : List (Fin 2)) ^ k) +> D))) [target_tm]⊢^{2 * k}
      ((((([1, 0] : List (Fin 2)) ^ k) +> N)) {{4}}> (D)) := by
  induction k generalizing N with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm ((N) {{4}}> (((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D)))) =
          some ((((0 : Fin 2) >> N)) {{2}}> (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D)))) := step_headR (raw_E1 _ _)
      have h2 : step target_tm ((((0 : Fin 2) >> N)) {{2}}> (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D)))) =
          some ((((1 : Fin 2) >> ((0 : Fin 2) >> N))) {{4}}> (((([1, 1] : List (Fin 2)) ^ k) +> D))) := step_headR (raw_C1 _ _)
      have htail := ih ((1 : Fin 2) >> (0 : Fin 2) >> N)
      have hcomp := mstep_cons h1 (mstep_cons h2 htail)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hcomp
      have hpow : ((([1, 0] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> (0 : Fin 2) >> N)) =
          ((([1, 0] : List (Fin 2)) ^ (k + 1)) +> N) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

-- Fixed-step bridge blocks (auto-traced from `target_tm`)

private lemma tm_mCL3_DW_c0 (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs0 : step target_tm (N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_mCL3_DW_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{6} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs10 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_0 _)))))))

private lemma tm_mCL3_DW (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{14} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hc0 := tm_mCL3_DW_c0 D N
  have hc1 := tm_mCL3_DW_c1 D N
  have hcat := (mstep_add hc0 hc1)
  rw [show 8 + 6 = 14 by omega] at hcat
  exact hcat

private lemma tm_asweep_init34_c0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_init34_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  have hs10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs14 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs15 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_init34_c2 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs16 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs17 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs18 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs19 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs20 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs21 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs22 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs23 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_cons hs19 (mstep_cons hs20 (mstep_cons hs21 (mstep_cons hs22 (mstep_cons hs23 (mstep_0 _)))))))))

private lemma tm_asweep_init34_c3 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs24 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs25 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs26 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs27 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs28 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs29 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs30 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs31 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  exact (mstep_cons hs24 (mstep_cons hs25 (mstep_cons hs26 (mstep_cons hs27 (mstep_cons hs28 (mstep_cons hs29 (mstep_cons hs30 (mstep_cons hs31 (mstep_0 _)))))))))

private lemma tm_asweep_init34_c4 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{2} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs32 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs33 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs32 (mstep_cons hs33 (mstep_0 _)))

private lemma tm_asweep_init34 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{34} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hc0 := tm_asweep_init34_c0 D N
  have hc1 := tm_asweep_init34_c1 D N
  have hc2 := tm_asweep_init34_c2 D N
  have hc3 := tm_asweep_init34_c3 D N
  have hc4 := tm_asweep_init34_c4 D N
  have hcat := (mstep_add (mstep_add (mstep_add (mstep_add hc0 hc1) hc2) hc3) hc4)
  rw [show 8 + 8 + 8 + 8 + 2 = 34 by omega] at hcat
  exact hcat

private lemma tm_asweep_b1_2 (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{2} (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs0 : step target_tm (N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))

private lemma tm_asweep_b2_up4_c0 (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D))) := by
  have hs0 : step target_tm (N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_b2_up4_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs10 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs14 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs15 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_b2_up4_c2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs16 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs17 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs18 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_0 _))))

private lemma tm_asweep_b2_up4 (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{19} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hc0 := tm_asweep_b2_up4_c0 D N
  have hc1 := tm_asweep_b2_up4_c1 D N
  have hc2 := tm_asweep_b2_up4_c2 D N
  have hcat := (mstep_add (mstep_add hc0 hc1) hc2)
  rw [show 8 + 8 + 3 = 19 by omega] at hcat
  exact hcat

private lemma tm_asweep_b2_up7_c0 (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D))) := by
  have hs0 : step target_tm (N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_b2_up7_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs10 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs14 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs15 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_b2_up7_c2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D))) := by
  have hs16 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs17 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs18 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_0 _))))

private lemma tm_asweep_b2_up7 (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{19} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D))) := by
  have hc0 := tm_asweep_b2_up7_c0 D N
  have hc1 := tm_asweep_b2_up7_c1 D N
  have hc2 := tm_asweep_b2_up7_c2 D N
  have hcat := (mstep_add (mstep_add hc0 hc1) hc2)
  rw [show 8 + 8 + 3 = 19 by omega] at hcat
  exact hcat

private lemma tm_asweep_b3_turn4 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{4} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _)))))

private lemma tm_asweep_b4_end7 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} D) [target_tm]⊢^{7} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> D)) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} D) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> D) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_0 _))))))))

private lemma tm_asweep_dp38_c0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs7 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_dp38_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs9 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs10 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs11 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  have hs14 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs15 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_dp38_c2 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs16 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs17 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs18 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs19 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs20 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs21 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs22 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs23 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_cons hs19 (mstep_cons hs20 (mstep_cons hs21 (mstep_cons hs22 (mstep_cons hs23 (mstep_0 _)))))))))

private lemma tm_asweep_dp38_c3 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs24 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs25 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs26 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs27 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs28 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs29 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs30 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs31 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  exact (mstep_cons hs24 (mstep_cons hs25 (mstep_cons hs26 (mstep_cons hs27 (mstep_cons hs28 (mstep_cons hs29 (mstep_cons hs30 (mstep_cons hs31 (mstep_0 _)))))))))

private lemma tm_asweep_dp38_c4 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{6} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs32 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs33 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs34 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs35 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs36 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs37 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs32 (mstep_cons hs33 (mstep_cons hs34 (mstep_cons hs35 (mstep_cons hs36 (mstep_cons hs37 (mstep_0 _)))))))

private lemma tm_asweep_dp38 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{38} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hc0 := tm_asweep_dp38_c0 D N
  have hc1 := tm_asweep_dp38_c1 D N
  have hc2 := tm_asweep_dp38_c2 D N
  have hc3 := tm_asweep_dp38_c3 D N
  have hc4 := tm_asweep_dp38_c4 D N
  have hcat := (mstep_add (mstep_add (mstep_add (mstep_add hc0 hc1) hc2) hc3) hc4)
  rw [show 8 + 8 + 8 + 8 + 6 = 38 by omega] at hcat
  exact hcat

private lemma tm_asweep_odd_1_c0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_odd_1_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_E1 _ _)
  have hs10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs14 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs15 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_odd_1_c2 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs16 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs17 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs18 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs19 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hs20 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs21 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs22 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs23 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_cons hs19 (mstep_cons hs20 (mstep_cons hs21 (mstep_cons hs22 (mstep_cons hs23 (mstep_0 _)))))))))

private lemma tm_asweep_odd_1_c3 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{2} (((1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs24 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs25 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  exact (mstep_cons hs24 (mstep_cons hs25 (mstep_0 _)))

private lemma tm_asweep_odd_1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{26} (((1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hc0 := tm_asweep_odd_1_c0 D N
  have hc1 := tm_asweep_odd_1_c1 D N
  have hc2 := tm_asweep_odd_1_c2 D N
  have hc3 := tm_asweep_odd_1_c3 D N
  have hcat := (mstep_add (mstep_add (mstep_add hc0 hc1) hc2) hc3)
  rw [show 8 + 8 + 8 + 2 = 26 by omega] at hcat
  exact hcat

private lemma tm_asweep_even_suf4 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} D) [target_tm]⊢^{4} (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} D) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _)))))

theorem sweep_CL3_W (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ k) +> D))) [target_tm]⊢^{14 * k}
      ((((([1] : List (Fin 2)) ^ (4 * k)) +> N)) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) := by
  induction k generalizing N with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have hstep : ((N) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ k) +> D))) [target_tm]⊢^{14} ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ k) +> D))) :=
        tm_mCL3_DW ((([0, 0, 0, 1] : List (Fin 2)) ^ k) +> D) N
      have htail := ih ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)
      have hcomp := mstep_add hstep htail
      rw [show 14 + 14 * k = 14 * (k + 1) by omega,
        show (([1] : List (Fin 2)) ^ (4 * k)) +> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) =
          (([1] : List (Fin 2)) ^ (4 * (k + 1))) +> N by
            rw [show 4 * (k + 1) = 4 * k + 4 by omega, list_pow_add, append_assoc_lb]; rfl] at hcomp
      exact hcomp

-- Exponential `A_sweep` tower for `mAR` across `[1, 0]^(dn' + 3)`

private lemma pow1_2m (m : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (2 * m)) +> t = (([1, 1] : List (Fin 2)) ^ m) +> t := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, list_pow_add, append_assoc_lb, ih, list_pow_succ_left, append_assoc_lb]; rfl

private lemma pow10_shift1 (m : ℕ) (t : ListBlank (Fin 2)) :
    (([1, 0] : List (Fin 2)) ^ m) +> ((1 : Fin 2) >> t) =
      (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ m) +> t) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lb_pow_10_succ, ih, lb_pow_01_succ]

private lemma pow2_down_collapse_lb (m : ℕ) (hm : 1 ≤ m) :
    22 * m + 46 ≤ 34 * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => omega
  | succ m hm ih => rw [Nat.pow_succ]; omega

private lemma pow2_step_down (k : ℕ) (hk : 2 ≤ k) : 22 ≤ 34 * 2 ^ (k - 1) := by
  have h : 2 ≤ 2 ^ (k - 1) := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ 2 (by omega)
    omega
  omega

private lemma pow2_gap_ge (m s : ℕ) (hm : 1 ≤ m) :
    2 ^ (m + 1) + 2 * s ≤ 2 ^ (m + s + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hpos : 4 ≤ 2 ^ (m + 1) := by
        have : m + 1 = (m - 1) + 2 := by omega
        rw [this, Nat.pow_add]
        have := Nat.one_le_pow (m - 1) 2 (by omega)
        omega
      rw [show m + (s + 1) + 1 = (m + s + 1) + 1 by omega, Nat.pow_succ]
      omega

private lemma pow2_down_inner_lb (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    4 * s ≤ 34 * 2 ^ (m + s) - 34 * 2 ^ (m + 1) + 22 * m := by
  have hg := pow2_gap_ge m (s - 1) hm
  rw [show m + (s - 1) + 1 = m + s by omega] at hg
  omega

private lemma pow2_climb_inner_lb (m s : ℕ) (hm : 1 ≤ m) :
    4 * s ≤ 34 * 2 ^ (m + s + 1) - 34 * 2 ^ (m + 1) + 22 * m := by
  have hg := pow2_gap_ge m s hm
  omega

private lemma pow2_asweep_lb (k : ℕ) (hk : 2 ≤ k) : 4 * k + 38 ≤ 34 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ k hk ih => rw [Nat.pow_succ]; omega

theorem sweep_AR_10_up4 (m : ℕ) (D N : ListBlank (Fin 2)) :
    ((((([1] : List (Fin 2)) ^ (4 * m)) +> N)) {{2}}> ((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1) ++ ([0] : List (Fin 2)) ^ 4) +> D)) [target_tm]⊢^{52 + 22 * m} ((((1 : Fin 2) >> N)) <{{3}} ((([1] : List (Fin 2)) ^ (4 * m + 4) ++ ([0] : List (Fin 2)) ^ (4 * m + 7) ++ [(1 : Fin 2)]) +> D)) := by
  rw [append_assoc_lb, append_assoc_lb]
  have h1 := tm_asweep_b1_2 ((([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1) ++ ([0] : List (Fin 2)) ^ 4) +> D) ((([1] : List (Fin 2)) ^ (4 * m)) +> N)
  rw [append_assoc_lb] at h1
  have h2 := sweep_CL3_W (m + 1) (([0] : List (Fin 2)) ^ 4 +> D) ((0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * m)) +> N))
  have h3 := tm_asweep_b2_up4 D (([1] : List (Fin 2)) ^ (4 * m + 4) +> ((0 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * m)) +> N)))
  rw [show (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 4) +> D) =
    (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D from rfl] at h2
  rw [show 4 * (m + 1) = 4 * m + 4 by omega] at h2
  have h123 := mstep_add (mstep_add h1 h2) h3
  have hflip : ∀ (a : Fin 2) (X Y : ListBlank (Fin 2)),
      (Y {{(5 : Fin 6)}}> (a >> X)) = ((a >> Y) <{{(5 : Fin 6)}} X) := by
    intro a X Y; rw [headRight_cons, headLeft_cons]
  have h6 : ∀ (A : List (Fin 2)) (X : ListBlank (Fin 2)),
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (A +> X) =
        ((([1] : List (Fin 2)) ^ 6) ++ A) +> X := fun A X => by
    change ((([1] : List (Fin 2)) ^ 6) +> (A +> X)) = ((([1] : List (Fin 2)) ^ 6) ++ A) +> X
    exact (append_assoc_lb (([1] : List (Fin 2)) ^ 6) A X).symm
  rw [hflip, h6 (([1] : List (Fin 2)) ^ (4 * m + 4)), ← list_pow_add,
    show 6 + (4 * m + 4) = 4 * m + 10 by omega] at h123
  have h4 := sweep_ER_1 (4 * m + 10) ((1 : Fin 2) >> D) ((0 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (4 * m) +> N))
  rw [show (([0] : List (Fin 2)) ^ (4 * m + 10)) +> ((1 : Fin 2) >> D) =
    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * m + 7) ++ [(1 : Fin 2)]) +> D) by
      rw [show 4 * m + 10 = 3 + (4 * m + 7) by omega, list_pow_add ([0] : List (Fin 2)) 3 (4 * m + 7), append_assoc_lb, append_assoc_lb]; rfl] at h4
  have h5 := tm_asweep_b3_turn4 ((([0] : List (Fin 2)) ^ (4 * m + 7) ++ [(1 : Fin 2)]) +> D) (([1] : List (Fin 2)) ^ (4 * m) +> N)
  have h5_eq : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * m)) +> N) =
      (([1] : List (Fin 2)) ^ (4 * m + 3)) +> ((1 : Fin 2) >> N) := by
    change (([1] : List (Fin 2)) ^ 4) +> ((([1] : List (Fin 2)) ^ (4 * m)) +> N) = _
    rw [← append_assoc_lb, ← list_pow_add, show 4 + 4 * m = (4 * m + 3) + 1 by omega, list_pow_add ([1] : List (Fin 2)) (4 * m + 3) 1, append_assoc_lb]; rfl
  rw [h5_eq] at h5
  have h6 := sweep_AR_1 (4 * m + 3) ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * m + 7) ++ [(1 : Fin 2)]) +> D)) ((1 : Fin 2) >> N)
  have h456 := mstep_add (mstep_add h4 h5) h6
  have htot := mstep_add h123 h456
  have hr_d : (([1] : List (Fin 2)) ^ (4 * m + 3)) +> ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * m + 7) ++ [(1 : Fin 2)]) +> D)) =
      (([1] : List (Fin 2)) ^ (4 * m + 4) ++ ([0] : List (Fin 2)) ^ (4 * m + 7) ++ [(1 : Fin 2)]) +> D := by
    change (([1] : List (Fin 2)) ^ (4 * m + 3)) +> ([(1 : Fin 2)] +> ((([0] : List (Fin 2)) ^ (4 * m + 7) ++ [(1 : Fin 2)]) +> D)) = _
    rw [← append_assoc_lb, ← append_assoc_lb,
      show (([1] : List (Fin 2)) ^ (4 * m + 3)) ++ [(1 : Fin 2)] = ([1] : List (Fin 2)) ^ (4 * m + 4) by
        rw [show 4 * m + 4 = (4 * m + 3) + 1 by omega, list_pow_add ([1] : List (Fin 2)) (4 * m + 3) 1]; rfl,
      ← List.append_assoc]
  rw [show 2 + 14 * (m + 1) + 19 + (4 * m + 10 + 4 + (4 * m + 3)) = 52 + 22 * m by omega, hr_d] at htot
  exact htot

theorem sweep_AR_10_up7 (m : ℕ) (D N : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ (4 * m) ++ [(0 : Fin 2), 1, 0, 1]) +> N) {{2}}> ((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ 7) +> D)) [target_tm]⊢^{42 + 22 * m} ((((([1] : List (Fin 2)) ^ 4) +> N)) {{2}}> ((([1] : List (Fin 2)) ^ (4 * m + 5) ++ ([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D)) := by
  rw [append_assoc_lb, append_assoc_lb, append_assoc_lb]
  have h1 := tm_asweep_b1_2 ((([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ 7) +> D) (([1] : List (Fin 2)) ^ (4 * m) +> ([(0 : Fin 2), 1, 0, 1] +> N))
  rw [append_assoc_lb] at h1
  have h2 := sweep_CL3_W m (([0] : List (Fin 2)) ^ 7 +> D) ((0 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (4 * m) +> ([(0 : Fin 2), 1, 0, 1] +> N)))
  have h3 := tm_asweep_b2_up7 D (([1] : List (Fin 2)) ^ (4 * m) +> ((0 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (4 * m) +> ([(0 : Fin 2), 1, 0, 1] +> N))))
  rw [show (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 7) +> D) =
    (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D from rfl] at h2
  have h123 := mstep_add (mstep_add h1 h2) h3
  have hflip : ∀ (a : Fin 2) (X Y : ListBlank (Fin 2)),
      (Y {{(5 : Fin 6)}}> (a >> X)) = ((a >> Y) <{{(5 : Fin 6)}} X) := by
    intro a X Y; rw [headRight_cons, headLeft_cons]
  have h6 : ∀ (A : List (Fin 2)) (X : ListBlank (Fin 2)),
      (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (A +> X) =
        ((([1] : List (Fin 2)) ^ 6) ++ A) +> X := fun A X => by
    change ((([1] : List (Fin 2)) ^ 6) +> (A +> X)) = ((([1] : List (Fin 2)) ^ 6) ++ A) +> X
    exact (append_assoc_lb (([1] : List (Fin 2)) ^ 6) A X).symm
  rw [hflip, h6 (([1] : List (Fin 2)) ^ (4 * m)), ← list_pow_add, show 6 + 4 * m = 4 * m + 6 by omega] at h123
  have h4 := sweep_ER_1 (4 * m + 6) ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) ((0 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (4 * m) +> ([(0 : Fin 2), 1, 0, 1] +> N)))
  rw [show (([0] : List (Fin 2)) ^ (4 * m + 6)) +> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) =
    (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D) by
      rw [show 4 * m + 6 = 3 + (4 * m + 3) by omega, list_pow_add ([0] : List (Fin 2)) 3 (4 * m + 3), append_assoc_lb, append_assoc_lb]; rfl] at h4
  have h5 := tm_asweep_b3_turn4 ((([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D) (([1] : List (Fin 2)) ^ (4 * m) +> ([(0 : Fin 2), 1, 0, 1] +> N))
  have h5_eq : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * m)) +> ([(0 : Fin 2), 1, 0, 1] +> N)) =
      (([1] : List (Fin 2)) ^ (4 * m + 4)) +> ([(0 : Fin 2), 1, 0, 1] +> N) := by
    change (([1] : List (Fin 2)) ^ 4) +> ((([1] : List (Fin 2)) ^ (4 * m)) +> ([(0 : Fin 2), 1, 0, 1] +> N)) = _
    rw [← append_assoc_lb, ← list_pow_add, Nat.add_comm 4 (4 * m)]
  rw [h5_eq] at h5
  have h6 := sweep_AR_1 (4 * m + 4) ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D)) ([(0 : Fin 2), 1, 0, 1] +> N)
  have h7 := tm_asweep_b4_end7 ((([1] : List (Fin 2)) ^ (4 * m + 4)) +> ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D))) N
  have h4567 := mstep_add (mstep_add (mstep_add h4 h5) h6) h7
  have htot := mstep_add h123 h4567
  have hr_d : (([1] : List (Fin 2)) ^ (4 * m + 4)) +> ((1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D)) =
      (([1] : List (Fin 2)) ^ (4 * m + 5) ++ ([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D := by
    change (([1] : List (Fin 2)) ^ (4 * m + 4)) +> ([(1 : Fin 2)] +> ((([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D)) = _
    rw [← append_assoc_lb, ← append_assoc_lb,
      show (([1] : List (Fin 2)) ^ (4 * m + 4)) ++ [(1 : Fin 2)] = ([1] : List (Fin 2)) ^ (4 * m + 5) by
        rw [show 4 * m + 5 = (4 * m + 4) + 1 by omega, list_pow_add ([1] : List (Fin 2)) (4 * m + 4) 1]; rfl,
      ← List.append_assoc]
  rw [show 2 + 14 * m + 19 + (4 * m + 6 + 4 + (4 * m + 4) + 7) = 42 + 22 * m by omega, hr_d] at htot
  exact htot

theorem sweep_AR_10_down_peel (k : ℕ) (hk : 2 ≤ k) (D N : ListBlank (Fin 2)) :
    ((N) {{2}}> ((([1] : List (Fin 2)) ^ (4 * k + 1) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D)) [target_tm]⊢^{4 * k + 38} (((([1] : List (Fin 2)) ^ 4 ++ ([0, 1] : List (Fin 2)) ^ (2 * k - 4)) +> N) {{2}}> ((([1] : List (Fin 2)) ^ 5 ++ [(0 : Fin 2), 0, 0, 1] ++ ([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2)]) +> D)) := by
  have h4k : (([1] : List (Fin 2)) ^ (4 * k + 1) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D =
      (([1, 1] : List (Fin 2)) ^ (2 * k)) +> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2)]) +> D)) := by
    rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, list_pow_add,
      show 4 * k - 1 = 4 + (4 * k - 5) by omega, list_pow_add]
    simp only [List.append_assoc, append_assoc_lb]
    rw [pow1_2m, ← append_assoc_lb (([0] : List (Fin 2)) ^ (4 * k - 5)) [(1 : Fin 2)] D]
    rfl
  rw [h4k]
  have h1 := sweep_CL_11 (2 * k) ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2)]) +> D)) N
  rw [show (([0, 1] : List (Fin 2)) ^ (2 * k)) +> N =
    (([0, 1] : List (Fin 2)) ^ 4) +> ((([0, 1] : List (Fin 2)) ^ (2 * k - 4)) +> N) by
      rw [← append_assoc_lb, ← list_pow_add, show 4 + (2 * k - 4) = 2 * k by omega]] at h1
  have h2 := tm_asweep_dp38 ((([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2)]) +> D) ((([0, 1] : List (Fin 2)) ^ (2 * k - 4)) +> N)
  have h12 := mstep_add h1 h2
  have hend_d : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
        ((([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2)]) +> D) =
      (([1] : List (Fin 2)) ^ 5 ++ [(0 : Fin 2), 0, 0, 1] ++ ([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2)]) +> D := by
    rw [append_assoc_lb, append_assoc_lb]; rfl
  have hend_n : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
      ((([0, 1] : List (Fin 2)) ^ (2 * k - 4)) +> N) =
      (([1] : List (Fin 2)) ^ 4 ++ ([0, 1] : List (Fin 2)) ^ (2 * k - 4)) +> N := by
    rw [append_assoc_lb]; rfl
  rw [show 2 * (2 * k) + 38 = 4 * k + 38 by omega, hend_d, hend_n] at h12
  exact h12

private lemma down_inner_of_ih (M : ℕ)
    (h_col : ∀ m, 1 ≤ m → m ≤ M → ∀ D N : ListBlank (Fin 2),
      ((N) {{2}}> ((([1] : List (Fin 2)) ^ (4 * m + 1) ++ ([0] : List (Fin 2)) ^ (4 * m - 1) ++ [(1 : Fin 2)]) +> D)) [target_tm]⊢^{34 * 2 ^ m - 22 * m - 46} ((((([1] : List (Fin 2)) ^ (4 * (m - 1))) +> N)) {{2}}> ((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m) +> D))) :
    ∀ s m, 1 ≤ s → 1 ≤ m → m + s ≤ M + 1 → ∀ D N : ListBlank (Fin 2),
      (((([1] : List (Fin 2)) ^ (4 * m) ++ ([0, 1] : List (Fin 2)) ^ (2 * s)) +> N) {{2}}> ((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ (4 * s + 3) ++ [(1 : Fin 2)]) +> D)) [target_tm]⊢^{34 * 2 ^ (m + s) - 34 * 2 ^ (m + 1) + 22 * m + 46 - 4 * s} ((((([1] : List (Fin 2)) ^ 4) +> N)) {{2}}> ((([1] : List (Fin 2)) ^ (4 * (m + s) + 1) ++ ([0] : List (Fin 2)) ^ (4 * (m + s) - 1) ++ [(1 : Fin 2), 0, 0, 0, 1]) +> D)) := by
  intro s
  induction s with
  | zero => intro _ hs; omega
  | succ s ih =>
      intro m hs hm hsum D N
      cases s with
      | zero =>
          have hup := sweep_AR_10_up7 m ((([0] : List (Fin 2)) ^ 0 ++ [(1 : Fin 2)]) +> D) N
          have hup_lhs : (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ 7) +>
              ((([0] : List (Fin 2)) ^ 0 ++ [(1 : Fin 2)]) +> D) =
              (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ (4 * 1 + 3) ++ [(1 : Fin 2)]) +> D := by
            simp only [list_pow_zero, List.nil_append, append_assoc_lb, List.append_assoc]
          have hup_rhs : (([1] : List (Fin 2)) ^ (4 * m + 5) ++ ([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +>
              ((([0] : List (Fin 2)) ^ 0 ++ [(1 : Fin 2)]) +> D) =
              (([1] : List (Fin 2)) ^ (4 * (m + 1) + 1) ++ ([0] : List (Fin 2)) ^ (4 * (m + 1) - 1) ++ [(1 : Fin 2), 0, 0, 0, 1]) +> D := by
            rw [show 4 * m + 5 = 4 * (m + 1) + 1 by omega, show 4 * m + 3 = 4 * (m + 1) - 1 by omega]
            simp only [list_pow_zero, List.nil_append]
            rw [← append_assoc_lb]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [hup_lhs, hup_rhs] at hup
          rw [show (([1] : List (Fin 2)) ^ (4 * m) ++ [(0 : Fin 2), 1, 0, 1]) +> N =
            (([1] : List (Fin 2)) ^ (4 * m) ++ ([0, 1] : List (Fin 2)) ^ (2 * 1)) +> N from rfl] at hup
          have ht : 42 + 22 * m = 34 * 2 ^ (m + 1) - 34 * 2 ^ (m + 1) + 22 * m + 46 - 4 * 1 := by omega
          rw [ht] at hup
          exact hup
      | succ s' =>
          have hup' := sweep_AR_10_up7 m ((([0] : List (Fin 2)) ^ (4 * (s' + 1)) ++ [(1 : Fin 2)]) +> D) ((([0, 1] : List (Fin 2)) ^ (2 * (s' + 1))) +> N)
          have hup_lhs : (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ 7) +>
              ((([0] : List (Fin 2)) ^ (4 * (s' + 1)) ++ [(1 : Fin 2)]) +> D) =
              (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ (4 * (s' + 1 + 1) + 3) ++ [(1 : Fin 2)]) +> D := by
            rw [← append_assoc_lb, show 4 * (s' + 1 + 1) + 3 = 7 + 4 * (s' + 1) by omega,
              list_pow_add ([0] : List (Fin 2)) 7 (4 * (s' + 1))]
            simp only [List.append_assoc]
          have hup_rhs : (([1] : List (Fin 2)) ^ (4 * m + 5) ++ ([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +>
              ((([0] : List (Fin 2)) ^ (4 * (s' + 1)) ++ [(1 : Fin 2)]) +> D) =
              (([1] : List (Fin 2)) ^ (4 * (m + 1) + 1) ++ ([0] : List (Fin 2)) ^ (4 * (m + 1) - 1) ++ [(1 : Fin 2)]) +>
                ((([0] : List (Fin 2)) ^ (4 * (s' + 1) + 3) ++ [(1 : Fin 2)]) +> D) := by
            rw [show 4 * m + 5 = 4 * (m + 1) + 1 by omega, show 4 * m + 3 = 4 * (m + 1) - 1 by omega,
              ← append_assoc_lb, ← append_assoc_lb,
              show 4 * (s' + 1) + 3 = 3 + 4 * (s' + 1) by omega,
              list_pow_add ([0] : List (Fin 2)) 3 (4 * (s' + 1)),
              show ([0] : List (Fin 2)) ^ 3 = [(0 : Fin 2), 0, 0] from rfl]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [hup_lhs, hup_rhs] at hup'
          rw [show (([1] : List (Fin 2)) ^ (4 * m) ++ [(0 : Fin 2), 1, 0, 1]) +> ((([0, 1] : List (Fin 2)) ^ (2 * (s' + 1))) +> N) =
            (([1] : List (Fin 2)) ^ (4 * m) ++ ([0, 1] : List (Fin 2)) ^ (2 * (s' + 1 + 1))) +> N by
              rw [← append_assoc_lb, List.append_assoc, show 2 * (s' + 1 + 1) = 2 + 2 * (s' + 1) by omega,
                list_pow_add ([0, 1] : List (Fin 2)) 2 (2 * (s' + 1))]; rfl] at hup'
          have hcol1 := h_col (m + 1) (by omega) (by omega)
            ((([0] : List (Fin 2)) ^ (4 * (s' + 1) + 3) ++ [(1 : Fin 2)]) +> D)
            ((([1] : List (Fin 2)) ^ 4) +> ((([0, 1] : List (Fin 2)) ^ (2 * (s' + 1))) +> N))
          have hinner := ih (m + 1) (by omega) (by omega) (by omega) D N
          have h21 : (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1)) +>
              ((([0] : List (Fin 2)) ^ (4 * (s' + 1) + 3) ++ [(1 : Fin 2)]) +> D) =
              (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1) ++
                ([0] : List (Fin 2)) ^ (4 * (s' + 1) + 3) ++ [(1 : Fin 2)]) +> D := by
            simp only [append_assoc_lb, List.append_assoc]
          have h22 : (([1] : List (Fin 2)) ^ (4 * ((m + 1) - 1))) +> ((([1] : List (Fin 2)) ^ 4) +> ((([0, 1] : List (Fin 2)) ^ (2 * (s' + 1))) +> N)) =
              (([1] : List (Fin 2)) ^ (4 * (m + 1)) ++ ([0, 1] : List (Fin 2)) ^ (2 * (s' + 1))) +> N := by
            rw [← append_assoc_lb, ← list_pow_add, show 4 * ((m + 1) - 1) + 4 = 4 * (m + 1) by omega, append_assoc_lb]
          rw [h21, h22] at hcol1
          have hstep := mstep_add (mstep_add hup' hcol1) hinner
          have hlb_col := pow2_down_collapse_lb (m + 1) (by omega)
          have hlb_in := pow2_down_inner_lb (m + 1) (s' + 1) (by omega) (by omega)
          have hp2_step : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := by rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ]
          have hp2_sum : m + 1 + (s' + 1) = m + (s' + 1 + 1) := by omega
          have hp2_ge2 : 2 ^ (m + 2) ≤ 2 ^ (m + (s' + 1 + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [show m + 1 + 1 = m + 2 by omega] at hlb_in hstep
          rw [hp2_step] at hlb_in hp2_ge2 hstep
          rw [hp2_sum] at hlb_in hstep
          rw [show (42 + 22 * m) + (34 * 2 ^ (m + 1) - 22 * (m + 1) - 46) +
              (34 * 2 ^ (m + (s' + 1 + 1)) - 34 * (2 ^ (m + 1) * 2) + 22 * (m + 1) + 46 - 4 * (s' + 1)) =
            34 * 2 ^ (m + (s' + 1 + 1)) - 34 * 2 ^ (m + 1) + 22 * m + 46 - 4 * (s' + 1 + 1) by omega] at hstep
          exact hstep

theorem sweep_AR_10_down_step (k : ℕ) (hk : 2 ≤ k) (D N : ListBlank (Fin 2)) :
    ((N) {{2}}> ((([1] : List (Fin 2)) ^ (4 * k + 1) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D)) [target_tm]⊢^{34 * 2 ^ (k - 1) - 22} ((((([1] : List (Fin 2)) ^ 4) +> N)) {{2}}> ((([1] : List (Fin 2)) ^ (4 * k - 3) ++ ([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2), 0, 0, 0, 1]) +> D)) := by
  induction k using Nat.strong_induction_on generalizing D N with
  | h k ih =>
      match k with
      | 0 | 1 => omega
      | 2 =>
          have hp := sweep_AR_10_down_peel 2 (by omega) D N
          rw [show 4 * 2 + 38 = 34 * 2 ^ (2 - 1) - 22 by decide] at hp
          exact hp
      | k' + 3 =>
          have h_col : ∀ m, 1 ≤ m → m ≤ k' + 1 → ∀ D₁ N₁ : ListBlank (Fin 2),
              ((N₁) {{2}}> ((([1] : List (Fin 2)) ^ (4 * m + 1) ++ ([0] : List (Fin 2)) ^ (4 * m - 1) ++ [(1 : Fin 2)]) +> D₁))
                [target_tm]⊢^{34 * 2 ^ m - 22 * m - 46}
              ((((([1] : List (Fin 2)) ^ (4 * (m - 1))) +> N₁)) {{2}}> ((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m) +> D₁)) := by
            intro m hm hle
            induction m, hm using Nat.le_induction with
            | base =>
                intro D₁ N₁
                rw [show 34 * 2 ^ 1 - 22 * 1 - 46 = 0 by decide]
                exact mstep_0 _
            | succ m hm ih_m =>
                intro D₁ N₁
                have hds := ih (m + 1) (by omega) (by omega) D₁ N₁
                have hds_d : (([1] : List (Fin 2)) ^ (4 * (m + 1) - 3) ++ ([0] : List (Fin 2)) ^ (4 * (m + 1) - 5) ++ [(1 : Fin 2), 0, 0, 0, 1]) +> D₁ =
                    (([1] : List (Fin 2)) ^ (4 * m + 1) ++ ([0] : List (Fin 2)) ^ (4 * m - 1) ++ [(1 : Fin 2)]) +> ([(0 : Fin 2), 0, 0, 1] +> D₁) := by
                  rw [show 4 * (m + 1) - 3 = 4 * m + 1 by omega, show 4 * (m + 1) - 5 = 4 * m - 1 by omega,
                    ← append_assoc_lb]
                  congr 1
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                rw [hds_d] at hds
                have hc1 := ih_m (by omega) ([(0 : Fin 2), 0, 0, 1] +> D₁) ((([1] : List (Fin 2)) ^ 4) +> N₁)
                have hcb := mstep_add hds hc1
                have hlb_ds := pow2_step_down (m + 1) (by omega)
                have hlb_col := pow2_down_collapse_lb m hm
                rw [show m + 1 - 1 = m by omega] at hlb_ds hcb
                rw [Nat.pow_succ]
                have hend_d : (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m) +> ([(0 : Fin 2), 0, 0, 1] +> D₁) =
                    (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1)) +> D₁ := by
                  rw [← append_assoc_lb, List.append_assoc,
                    show (([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1)) = ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ [(0 : Fin 2), 0, 0, 1] by
                      rw [list_pow_add]; rfl]
                have hend_n : (([1] : List (Fin 2)) ^ (4 * (m - 1))) +> ((([1] : List (Fin 2)) ^ 4) +> N₁) =
                    (([1] : List (Fin 2)) ^ (4 * ((m + 1) - 1))) +> N₁ := by
                  rw [← append_assoc_lb, ← list_pow_add, show 4 * (m - 1) + 4 = 4 * ((m + 1) - 1) by omega]
                rw [show (34 * 2 ^ m - 22) + (34 * 2 ^ m - 22 * m - 46) =
                    34 * (2 ^ m * 2) - 22 * (m + 1) - 46 by omega, hend_d, hend_n] at hcb
                exact hcb
          have hpeel := sweep_AR_10_down_peel (k' + 3) (by omega) D N
          have hinner := down_inner_of_ih (k' + 1) h_col (k' + 1) 1 (by omega) (by omega) (by omega) D N
          have hpeel_lhs : (([1] : List (Fin 2)) ^ 5 ++ [(0 : Fin 2), 0, 0, 1] ++ ([0] : List (Fin 2)) ^ (4 * (k' + 3) - 5) ++ [(1 : Fin 2)]) +> D =
              (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ 1 ++ ([0] : List (Fin 2)) ^ (4 * (k' + 1) + 3) ++ [(1 : Fin 2)]) +> D := by
            rw [show 4 * (k' + 3) - 5 = 4 * (k' + 1) + 3 by omega]; rfl
          have hpeel_rhs : (([1] : List (Fin 2)) ^ 4 ++ ([0, 1] : List (Fin 2)) ^ (2 * (k' + 3) - 4)) +> N =
              (([1] : List (Fin 2)) ^ (4 * 1) ++ ([0, 1] : List (Fin 2)) ^ (2 * (k' + 1))) +> N := by
            rw [show 2 * (k' + 3) - 4 = 2 * (k' + 1) by omega]
          rw [hpeel_lhs, hpeel_rhs] at hpeel
          have hcomp := mstep_add hpeel hinner
          have hlb1 := pow2_down_inner_lb 1 (k' + 1) (by omega) (by omega)
          have hge4 : 4 ≤ 2 ^ (k' + 2) := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ k' + 2)
          rw [show 1 + (k' + 1) = k' + 2 by omega, show 2 ^ (1 + 1) = 4 by decide] at hlb1 hcomp
          rw [show (4 * (k' + 3) + 38) + (34 * 2 ^ (k' + 2) - 34 * 4 + 22 * 1 + 46 - 4 * (k' + 1)) =
              34 * 2 ^ (k' + 3 - 1) - 22 by
                rw [show k' + 3 - 1 = k' + 2 by omega]; omega,
            show 4 * (k' + 2) + 1 = 4 * (k' + 3) - 3 by omega,
            show 4 * (k' + 2) - 1 = 4 * (k' + 3) - 5 by omega] at hcomp
          exact hcomp

theorem sweep_AR_10_down_collapse (m : ℕ) (hm : 1 ≤ m) (D N : ListBlank (Fin 2)) :
    ((N) {{2}}> ((([1] : List (Fin 2)) ^ (4 * m + 1) ++ ([0] : List (Fin 2)) ^ (4 * m - 1) ++ [(1 : Fin 2)]) +> D)) [target_tm]⊢^{34 * 2 ^ m - 22 * m - 46} ((((([1] : List (Fin 2)) ^ (4 * (m - 1))) +> N)) {{2}}> ((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m) +> D)) := by
  induction m, hm using Nat.le_induction generalizing D N with
  | base =>
      rw [show 34 * 2 ^ 1 - 22 * 1 - 46 = 0 by decide]
      exact mstep_0 _
  | succ m hm ih =>
      have hds := sweep_AR_10_down_step (m + 1) (by omega) D N
      have hds_d : (([1] : List (Fin 2)) ^ (4 * (m + 1) - 3) ++ ([0] : List (Fin 2)) ^ (4 * (m + 1) - 5) ++ [(1 : Fin 2), 0, 0, 0, 1]) +> D =
          (([1] : List (Fin 2)) ^ (4 * m + 1) ++ ([0] : List (Fin 2)) ^ (4 * m - 1) ++ [(1 : Fin 2)]) +> ([(0 : Fin 2), 0, 0, 1] +> D) := by
        rw [show 4 * (m + 1) - 3 = 4 * m + 1 by omega, show 4 * (m + 1) - 5 = 4 * m - 1 by omega,
          ← append_assoc_lb]
        congr 1
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hds_d] at hds
      have hc1 := ih ([(0 : Fin 2), 0, 0, 1] +> D) ((([1] : List (Fin 2)) ^ 4) +> N)
      have hcb := mstep_add hds hc1
      have hlb_ds := pow2_step_down (m + 1) (by omega)
      have hlb_col := pow2_down_collapse_lb m hm
      rw [show m + 1 - 1 = m by omega] at hlb_ds hcb
      rw [Nat.pow_succ]
      have hend_d : (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m) +> ([(0 : Fin 2), 0, 0, 1] +> D) =
          (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1)) +> D := by
        rw [← append_assoc_lb, List.append_assoc,
          show (([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1)) = ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ [(0 : Fin 2), 0, 0, 1] by
            rw [list_pow_add]; rfl]
      have hend_n : (([1] : List (Fin 2)) ^ (4 * (m - 1))) +> ((([1] : List (Fin 2)) ^ 4) +> N) =
          (([1] : List (Fin 2)) ^ (4 * ((m + 1) - 1))) +> N := by
        rw [← append_assoc_lb, ← list_pow_add, show 4 * (m - 1) + 4 = 4 * ((m + 1) - 1) by omega]
      rw [show (34 * 2 ^ m - 22) + (34 * 2 ^ m - 22 * m - 46) =
          34 * (2 ^ m * 2) - 22 * (m + 1) - 46 by omega, hend_d, hend_n] at hcb
      exact hcb

private lemma climb_inner (s m : ℕ) (hm : 1 ≤ m) (D N : ListBlank (Fin 2)) :
    (((([1] : List (Fin 2)) ^ (4 * m) ++ ([0, 1] : List (Fin 2)) ^ (2 * s)) +> N) {{2}}> ((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ (4 * (s + 1))) +> D)) [target_tm]⊢^{34 * 2 ^ (m + s + 1) - 34 * 2 ^ (m + 1) + 22 * m + 34 - 4 * s} ((((1 : Fin 2) >> N)) <{{3}} ((([1] : List (Fin 2)) ^ (4 * (m + s + 1)) ++ ([0] : List (Fin 2)) ^ (4 * (m + s + 1) - 1) ++ [(1 : Fin 2)]) +> D)) := by
  induction s generalizing m D N with
  | zero =>
      have hm1 : m = (m - 1) + 1 := by omega
      have hup := sweep_AR_10_up4 (m - 1) D ((([1] : List (Fin 2)) ^ 4) +> N)
      have hup_lhs : (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m - 1 + 1) ++ ([0] : List (Fin 2)) ^ 4) +> D =
          (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ (4 * (0 + 1))) +> D := by
        rw [← hm1]
      have hup_n : (([1] : List (Fin 2)) ^ (4 * (m - 1))) +> ((([1] : List (Fin 2)) ^ 4) +> N) =
          (([1] : List (Fin 2)) ^ (4 * m) ++ ([0, 1] : List (Fin 2)) ^ (2 * 0)) +> N := by
        rw [← append_assoc_lb, ← list_pow_add, show 4 * (m - 1) + 4 = 4 * m by omega,
          list_pow_zero, List.append_nil]
      rw [hup_lhs, hup_n] at hup
      have har := sweep_AR_1 4 ((([1] : List (Fin 2)) ^ (4 * (m - 1) + 4) ++ ([0] : List (Fin 2)) ^ (4 * (m - 1) + 7) ++ [(1 : Fin 2)]) +> D) ((1 : Fin 2) >> N)
      rw [show (([1] : List (Fin 2)) ^ 4) +> ((1 : Fin 2) >> N) = (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ 4) +> N) by rfl] at har
      have hcomp := mstep_add hup har
      rw [show 52 + 22 * (m - 1) + 4 = 34 * 2 ^ (m + 0 + 1) - 34 * 2 ^ (m + 1) + 22 * m + 34 - 4 * 0 by
            rw [show m + 0 + 1 = m + 1 by omega]; omega,
        show (([1] : List (Fin 2)) ^ 4) +> ((([1] : List (Fin 2)) ^ (4 * (m - 1) + 4) ++ ([0] : List (Fin 2)) ^ (4 * (m - 1) + 7) ++ [(1 : Fin 2)]) +> D) =
          (([1] : List (Fin 2)) ^ (4 * (m + 0 + 1)) ++ ([0] : List (Fin 2)) ^ (4 * (m + 0 + 1) - 1) ++ [(1 : Fin 2)]) +> D by
            rw [← append_assoc_lb]; congr 1
            rw [show 4 * (m - 1) + 4 = 4 * m by omega, show 4 * (m - 1) + 7 = 4 * (m + 0 + 1) - 1 by omega,
              show 4 * (m + 0 + 1) = 4 + 4 * m by omega, list_pow_add ([1] : List (Fin 2)) 4 (4 * m)]
            simp only [List.append_assoc]] at hcomp
      exact hcomp
  | succ s ih =>
      have hup := sweep_AR_10_up7 m ((([0] : List (Fin 2)) ^ (4 * s + 1)) +> D) ((([0, 1] : List (Fin 2)) ^ (2 * s)) +> N)
      have hup_lhs : (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ 7) +>
          ((([0] : List (Fin 2)) ^ (4 * s + 1)) +> D) =
          (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ (4 * (s + 1 + 1))) +> D := by
        rw [← append_assoc_lb, show 4 * (s + 1 + 1) = 7 + (4 * s + 1) by omega,
          list_pow_add ([0] : List (Fin 2)) 7 (4 * s + 1)]
        simp only [List.append_assoc]
      have hup_rhs : (([1] : List (Fin 2)) ^ (4 * m + 5) ++ ([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +>
          ((([0] : List (Fin 2)) ^ (4 * s + 1)) +> D) =
          (([1] : List (Fin 2)) ^ (4 * (m + 1) + 1) ++ ([0] : List (Fin 2)) ^ (4 * (m + 1) - 1) ++ [(1 : Fin 2)]) +>
            ((([0] : List (Fin 2)) ^ (4 * (s + 1))) +> D) := by
        rw [show 4 * m + 5 = 4 * (m + 1) + 1 by omega, show 4 * m + 3 = 4 * (m + 1) - 1 by omega,
          ← append_assoc_lb, ← append_assoc_lb,
          show 4 * (s + 1) = 3 + (4 * s + 1) by omega,
          list_pow_add ([0] : List (Fin 2)) 3 (4 * s + 1),
          show ([0] : List (Fin 2)) ^ 3 = [(0 : Fin 2), 0, 0] from rfl]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hup_lhs, hup_rhs] at hup
      rw [show (([1] : List (Fin 2)) ^ (4 * m) ++ [(0 : Fin 2), 1, 0, 1]) +> ((([0, 1] : List (Fin 2)) ^ (2 * s)) +> N) =
        (([1] : List (Fin 2)) ^ (4 * m) ++ ([0, 1] : List (Fin 2)) ^ (2 * (s + 1))) +> N by
          rw [← append_assoc_lb, List.append_assoc, show 2 * (s + 1) = 2 + 2 * s by omega,
            list_pow_add ([0, 1] : List (Fin 2)) 2 (2 * s)]; rfl] at hup
      have hcol1 := sweep_AR_10_down_collapse (m + 1) (by omega) ((([0] : List (Fin 2)) ^ (4 * (s + 1))) +> D) ((([1] : List (Fin 2)) ^ 4) +> ((([0, 1] : List (Fin 2)) ^ (2 * s)) +> N))
      have hinner := ih (m + 1) (by omega) D N
      have h21 : (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1)) +>
          ((([0] : List (Fin 2)) ^ (4 * (s + 1))) +> D) =
          (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1) ++
            ([0] : List (Fin 2)) ^ (4 * (s + 1))) +> D := by
        simp only [append_assoc_lb, List.append_assoc]
      have h22 : (([1] : List (Fin 2)) ^ (4 * ((m + 1) - 1))) +> ((([1] : List (Fin 2)) ^ 4) +> ((([0, 1] : List (Fin 2)) ^ (2 * s)) +> N)) =
          (([1] : List (Fin 2)) ^ (4 * (m + 1)) ++ ([0, 1] : List (Fin 2)) ^ (2 * s)) +> N := by
        rw [← append_assoc_lb, ← list_pow_add, show 4 * ((m + 1) - 1) + 4 = 4 * (m + 1) by omega, append_assoc_lb]
      rw [h21, h22] at hcol1
      have hstep := mstep_add (mstep_add hup hcol1) hinner
      have hlb_col := pow2_down_collapse_lb (m + 1) (by omega)
      have hlb_in := pow2_climb_inner_lb (m + 1) s (by omega)
      have hp2_step : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := by rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ]
      have hp2_sum : m + 1 + s + 1 = m + (s + 1) + 1 := by omega
      have hp2_ge2 : 2 ^ (m + 2) ≤ 2 ^ (m + (s + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [show m + 1 + 1 = m + 2 by omega] at hlb_in hstep
      rw [hp2_step] at hlb_in hp2_ge2 hstep
      rw [hp2_sum] at hlb_in hstep
      rw [show (42 + 22 * m) + (34 * 2 ^ (m + 1) - 22 * (m + 1) - 46) +
          (34 * 2 ^ (m + (s + 1) + 1) - 34 * (2 ^ (m + 1) * 2) + 22 * (m + 1) + 34 - 4 * s) =
        34 * 2 ^ (m + (s + 1) + 1) - 34 * 2 ^ (m + 1) + 22 * m + 34 - 4 * (s + 1) by omega] at hstep
      exact hstep

theorem sweep_AR_10_odd (k : ℕ) (hk : 1 ≤ k) (D N : ListBlank (Fin 2)) :
    (((([1, 0] : List (Fin 2)) ^ (2 * k + 1) +> ((1 : Fin 2) >> N))) <{{3}} (((1 : Fin 2) >> (([0] : List (Fin 2)) ^ (4 * k - 3) +> D)))) [target_tm]⊢^{34 * 2 ^ k - 4 * k - 38} ((((1 : Fin 2) >> N)) <{{3}} ((([1] : List (Fin 2)) ^ (4 * k) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D)) := by
  match k with
  | 0 => omega
  | 1 =>
      have h1 := tm_asweep_odd_1 D N
      rw [show 34 * 2 ^ 1 - 4 * 1 - 38 = 26 by decide]
      exact h1
  | k' + 2 =>
      rw [show 2 * (k' + 2) + 1 = 5 + 2 * k' by omega, list_pow_add ([1, 0] : List (Fin 2)) 5 (2 * k'), append_assoc_lb, pow10_shift1,
        show 4 * (k' + 2) - 3 = 1 + 4 * (k' + 1) by omega, list_pow_add ([0] : List (Fin 2)) 1 (4 * (k' + 1)), append_assoc_lb]
      have h0 := tm_asweep_init34 ((([0] : List (Fin 2)) ^ (4 * (k' + 1))) +> D) ((([0, 1] : List (Fin 2)) ^ (2 * k')) +> N)
      have h0_l : (1 : Fin 2) >> (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * (k' + 1))) +> D) =
          (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 1) +> ((([0] : List (Fin 2)) ^ (4 * (k' + 1))) +> D)) := rfl
      have h0_r : (([1, 0] : List (Fin 2)) ^ 5) +> ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (2 * k')) +> N)) =
          (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> ((1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (2 * k')) +> N)) := rfl
      rw [h0_l, ← h0_r] at h0
      have hinner := climb_inner k' 1 (by omega) D N
      have h0_end_l : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ (4 * (k' + 1))) +> D) =
          (([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ 1 ++ ([0] : List (Fin 2)) ^ (4 * (k' + 1))) +> D := by
        rw [append_assoc_lb, append_assoc_lb]; rfl
      have h0_end_r : (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 1] : List (Fin 2)) ^ (2 * k')) +> N) =
          (([1] : List (Fin 2)) ^ (4 * 1) ++ ([0, 1] : List (Fin 2)) ^ (2 * k')) +> N := by
        rw [append_assoc_lb]; rfl
      rw [h0_end_l, h0_end_r] at h0
      have htot := mstep_add h0 hinner
      have hlb := pow2_climb_inner_lb 1 k' (by omega)
      have hge4 : 4 ≤ 2 ^ (k' + 2) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ k' + 2)
      rw [show 1 + k' + 1 = k' + 2 by omega, show 2 ^ (1 + 1) = 4 by decide] at hlb htot
      rw [show 34 + (34 * 2 ^ (k' + 2) - 34 * 4 + 22 * 1 + 34 - 4 * k') =
          34 * 2 ^ (k' + 2) - 4 * (k' + 2) - 38 by omega] at htot
      exact htot

theorem sweep_AR_10_even (k : ℕ) (hk : 1 ≤ k) (D N : ListBlank (Fin 2)) :
    (((([1, 0] : List (Fin 2)) ^ (2 * k + 2) +> ((1 : Fin 2) >> N))) <{{3}} (((1 : Fin 2) >> (([0] : List (Fin 2)) ^ (4 * k - 3) +> D)))) [target_tm]⊢^{34 * 2 ^ k - 4 * k - 34} ((((1 : Fin 2) >> N)) <{{5}} (((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * k + 1) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D)))) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, list_pow_add ([1, 0] : List (Fin 2)) (2 * k + 1) 1, append_assoc_lb]
  have h1 := sweep_AR_10_odd k hk D ((0 : Fin 2) >> ((1 : Fin 2) >> N))
  have h1_in : (([1, 0] : List (Fin 2)) ^ 1) +> ((1 : Fin 2) >> N) =
      (1 : Fin 2) >> ((0 : Fin 2) >> ((1 : Fin 2) >> N)) := rfl
  have h2 := tm_asweep_even_suf4 ((([1] : List (Fin 2)) ^ (4 * k) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D) N
  have htot := mstep_add h1 h2
  have hlb : 4 * k + 38 ≤ 34 * 2 ^ k := by
    cases k with
    | zero => omega
    | succ k' =>
        cases k' with
        | zero => decide
        | succ _ => exact pow2_asweep_lb _ (by omega)
  have hr_d : (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * k) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D) =
      (([1] : List (Fin 2)) ^ (4 * k + 1) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D := by
    change ([(1 : Fin 2)] +> ((([1] : List (Fin 2)) ^ (4 * k) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D)) = _
    rw [← append_assoc_lb]
    congr 1
  rw [show (34 * 2 ^ k - 4 * k - 38) + 4 = 34 * 2 ^ k - 4 * k - 34 by omega, hr_d] at htot
  rw [h1_in]
  exact htot

-- Fixed-step transitions for `one_sided_word_stack_step_sound` (auto-traced from `target_tm`)

private lemma tm_mAR_10_empty (D : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} D) [target_tm]⊢^{3} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} D) 3 Dir.right := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} D) = some (((0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} ((1 : Fin 2) >> D)) = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{2}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := raw_B0 _ _
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} D) 2 = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mAR_10_cons (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} D) [target_tm]⊢^{4} (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} D) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _)))))

private lemma tm_mAR_10_10 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} D) [target_tm]⊢^{6} (((1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} D) 6 Dir.right := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} D) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headL (raw_D1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} D) 5 = some (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_0 _))))))), ⟨(((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mER_N1_tail (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} D) [target_tm]⊢^{2} (((1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} D) 2 Dir.right := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} D) = some (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} D) 1 = some (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_0 _))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_0 _))), ⟨(((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mER_N10_emptyD (N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} (default : ListBlank (Fin 2))) [target_tm]⊢^{4} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2)))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} (default : ListBlank (Fin 2))) 4 Dir.right := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} (default : ListBlank (Fin 2))) = some (((0 : Fin 2) >> N) <{{5}} (default : ListBlank (Fin 2))) := by
    have h : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} (default : ListBlank (Fin 2))) = _ := step_headL (raw_F1 _ _)
    rw [zero_cons_default] at h; exact h
  have hs1 : step target_tm (((0 : Fin 2) >> N) <{{5}} (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> N) {{0}}> (default : ListBlank (Fin 2))) := step_headL (raw_F0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> N) {{0}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> (default : ListBlank (Fin 2))) := raw_A0 _ _
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) := raw_B0 _ _
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} (default : ListBlank (Fin 2))) 3 = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> (default : ListBlank (Fin 2))) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> (default : ListBlank (Fin 2))), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mER_N10_consD (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} D) [target_tm]⊢^{2} (((1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} D) 2 Dir.right := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} D) = some (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) := step_headL (raw_F1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> D)) := step_headL (raw_F0 _ _)
  have hm_pre : multiStep target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} D) 1 = some (((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_0 _))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_0 _))), ⟨(((0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mFL_empty (N : ListBlank (Fin 2)) :
    ((N {{0}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (N {{0}}> (default : ListBlank (Fin 2))) 3 Dir.left := by
  have hs0 : step target_tm (N {{0}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> N) {{1}}> (default : ListBlank (Fin 2))) := raw_A0 _ _
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) := raw_B0 _ _
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_C0 _ _
  have hm_pre : multiStep target_tm (N {{0}}> (default : ListBlank (Fin 2))) 2 = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mFL_DW (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 3 Dir.left := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 2 = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mFL_D0_ge2 (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) 3 Dir.left := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) 2 = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mFL_D0_1 (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{2} (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> D)) := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> D) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))

private lemma tm_mFL_D0_0_DW (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 3 Dir.left := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 2 = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mFL_D0_0_D1_ge1 (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) 3 Dir.left := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hm_pre : multiStep target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) 2 = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mFL_D0_0_D1_0_empty (N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> (default : ListBlank (Fin 2)))) := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> (default : ListBlank (Fin 2))) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> (default : ListBlank (Fin 2))) := raw_F0 _ _
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))

private lemma tm_mFL_D0_0_D1_0_D0_0 (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> D)) := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> D) := step_headR (raw_F0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))

private lemma tm_mFL_D0_0_D1_0_D0_2 (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{5} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> D)) := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> D) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))

private lemma tm_mFL_D0_0_D1_0_D0_ge3 (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{6} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) 6 Dir.left := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) 5 = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_0 _))))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mFL_D0_0_D1_0_DW_0 (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{5} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> D))) := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))

private lemma tm_mFL_D0_0_D1_0_DW_ge1 (D N : ListBlank (Fin 2)) :
    ((N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{9} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 9 Dir.left := by
  have hs0 : step target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 8 = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_cons hs8 (mstep_0 _)))))))))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mCL_empty (N : ListBlank (Fin 2)) :
    ((N {{2}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{1} (N <{{3}} ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (N {{2}}> (default : ListBlank (Fin 2))) 1 Dir.left := by
  have hs0 : step target_tm (N {{2}}> (default : ListBlank (Fin 2))) = some (N <{{3}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_C0 _ _
  have hm_pre : multiStep target_tm (N {{2}}> (default : ListBlank (Fin 2))) 0 = some (N {{2}}> (default : ListBlank (Fin 2))) :=
    rfl
  refine ⟨(mstep_cons hs0 (mstep_0 _)), ⟨(N {{2}}> (default : ListBlank (Fin 2))), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mCL_D0 (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((0 : Fin 2) >> D)) [target_tm]⊢^{1} (N <{{3}} ((1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{2}}> ((0 : Fin 2) >> D)) 1 Dir.left := by
  have hs0 : step target_tm (N {{2}}> ((0 : Fin 2) >> D)) = some (N <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{2}}> ((0 : Fin 2) >> D)) 0 = some (N {{2}}> ((0 : Fin 2) >> D)) :=
    rfl
  refine ⟨(mstep_cons hs0 (mstep_0 _)), ⟨(N {{2}}> ((0 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mCL_DW (D N : ListBlank (Fin 2)) :
    ((N {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{1} (N <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 1 Dir.left := by
  have hs0 : step target_tm (N {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (N <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 0 = some (N {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    rfl
  refine ⟨(mstep_cons hs0 (mstep_0 _)), ⟨(N {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_DL_odd_empty (N : ListBlank (Fin 2)) :
    ((N {{4}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{2} (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2)))) := by
  have hs0 : step target_tm (N {{4}}> (default : ListBlank (Fin 2))) = some (((0 : Fin 2) >> N) {{1}}> (default : ListBlank (Fin 2))) := raw_E0 _ _
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) := raw_B0 _ _
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))

private lemma tm_DL_odd_DW (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 3 Dir.left := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 2 = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_DL_odd_D0_ge2 (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) 3 Dir.left := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) 2 = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_DL_odd_D0_1 (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{2} (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> D)) := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> D) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))

private lemma tm_DL_odd_D0_0_DW (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 3 Dir.left := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 2 = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_DL_odd_D0_0_D1_ge1 (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) 3 Dir.left := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hm_pre : multiStep target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D)) 2 = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_DL_odd_D0_0_D1_0_empty (N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> (default : ListBlank (Fin 2)))) := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> (default : ListBlank (Fin 2))) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> (default : ListBlank (Fin 2))) := raw_F0 _ _
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))

private lemma tm_DL_odd_D0_0_D1_0_D0_0 (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> D)) := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> D) := step_headR (raw_F0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))

private lemma tm_DL_odd_D0_0_D1_0_D0_2 (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{5} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> D)) := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> D) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))

private lemma tm_DL_odd_D0_0_D1_0_D0_ge3 (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{6} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) 6 Dir.left := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D)) 5 = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_0 _))))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_DL_odd_D0_0_D1_0_DW_0 (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{5} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> D))) := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))

private lemma tm_DL_odd_D0_0_D1_0_DW_ge1 (D N : ListBlank (Fin 2)) :
    ((N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{9} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 9 Dir.left := by
  have hs0 : step target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> N) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> N) {{5}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F0 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{0}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_A0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C1 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{4}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_E0 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{1}}> ((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_B0 _ _)
  have hs8 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hm_pre : multiStep target_tm (N {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 8 = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_cons hs8 (mstep_0 _)))))))))), ⟨(((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_CL_even_empty (N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{4} (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) 4 Dir.left := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_C0 _ _
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_F1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> (default : ListBlank (Fin 2))) 3 = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2)))), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_CL_even_D0_0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) [target_tm]⊢^{4} (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) 4 Dir.left := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> D)) 3 = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_CL_even_D0_ge1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) [target_tm]⊢^{4} (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) 4 Dir.left := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> D)) 3 = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_CL_even_DW (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) [target_tm]⊢^{4} (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 4 Dir.left := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_C0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> N) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headL (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) = some (((1 : Fin 2) >> N) <{{5}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) := step_headR (raw_F1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> N) {{2}}> ((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) 3 = some (((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> N) {{5}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_init_blank  :
    (((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{2} (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{2}}> (default : ListBlank (Fin 2)))) := by
  have hs0 : step target_tm ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) := raw_A0 _ _
  have hs1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{2}}> (default : ListBlank (Fin 2))) := raw_B0 _ _
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))


-- ============================================================================
-- Section 8: `one_sided_word_stack_step_sound` & `one_sided_word_stack_halt_sound`
-- ============================================================================

private def towardN : StackMode → Bool
  | .mAL | .mEL => true
  | .mCR | .mCR3 | .mFR => false

private def cushionD : StackMode → ℕ
  | .mCR3 => 3
  | _ => 0

private lemma modeIsRight_eq_not_towardN (m : StackMode) : modeIsRight m = !(towardN m) := by
  cases m <;> rfl

private lemma gsEffCushionD_eq (m : StackMode) (D : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) D = cushionD m := by
  cases m with
  | mCR3 => cases D <;> rfl
  | mAL | mCR | mEL | mFR => rfl

private lemma gsEffCushionN_eq (m : StackMode) (N : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) N = 0 := rfl

private lemma jblu_DN (m₁ m₂ : StackMode)
    (D₁ D₂ : List (TokR × ℕ)) (N₁ N₂ : List (TokL × ℕ)) (n : ℕ)
    (hn : 1 ≤ n)
    (rdD wrD rdN wrN : ℕ) (pD pN : Bool)
    (huD : HalfUpdate specR D₁ D₂ rdD wrD pD)
    (huN : HalfUpdate specL N₁ N₂ rdN wrN pN)
    (hrd : rdD + rdN ≤ n + 16)
    (hwr : wrD + wrN ≤ n + 16)
    (hboth : ¬ ((pD = true ∧ ¬ (cushionD m₁ + guardedStackBitLen specR D₁ <
        cushionD m₂ + guardedStackBitLen specR D₂)) ∧
        (pN = true ∧ ¬ guardedStackBitLen specL N₁ < guardedStackBitLen specL N₂)))
    (hsame : towardN m₁ = towardN m₂ →
      if towardN m₁ then
        (D₂ = [] ∨ cushionD m₁ + guardedStackBitLen specR D₁ ≤
          cushionD m₂ + guardedStackBitLen specR D₂) ∧ pN = false
      else
        (N₂ = [] ∨ guardedStackBitLen specL N₁ ≤ guardedStackBitLen specL N₂) ∧ pD = false)
    (hpD : pD = true → cushionD m₁ + guardedStackBitLen specR D₁ <
        cushionD m₂ + guardedStackBitLen specR D₂ ∨
      (towardN m₁ = false ∧ towardN m₂ = true ∧
        cushionD m₁ + guardedStackBitLen specR D₁ + guardedStackBitLen specL N₁ ≤
          cushionD m₂ + guardedStackBitLen specR D₂ + guardedStackBitLen specL N₂))
    (hpN : pN = true → guardedStackBitLen specL N₁ < guardedStackBitLen specL N₂ ∨
      (towardN m₁ = true ∧ towardN m₂ = false ∧
        cushionD m₁ + guardedStackBitLen specR D₁ + guardedStackBitLen specL N₁ ≤
          cushionD m₂ + guardedStackBitLen specR D₂ + guardedStackBitLen specL N₂)) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) N₁)
      (gsEffCushionLen specR (modePfxR m₁) D₁)
      (gsEffCushionLen specL (modePfxL m₂) N₂)
      (gsEffCushionLen specR (modePfxR m₂) D₂)
      N₁ N₂ D₁ D₂ n := by
  simp only [gsEffCushionN_eq, gsEffCushionD_eq]
  refine ⟨hn, rdN, wrN, rdD, wrD, pN, pD, huN, huD, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.zero_add]; exact fun ⟨h1, h2⟩ => hboth ⟨h2, h1⟩
  · intro hm
    have hmeq : towardN m₁ = towardN m₂ := by
      rw [modeIsRight_eq_not_towardN, modeIsRight_eq_not_towardN] at hm
      cases ht1 : towardN m₁ <;> cases ht2 : towardN m₂ <;> simp_all
    have hs := hsame hmeq
    rw [modeIsRight_eq_not_towardN]
    cases ht : towardN m₁
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.zero_add] at hs ⊢; exact hs
    · simp only [ht, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hs ⊢; exact hs
  · intro hp
    rcases hpN hp with hlt | ⟨ht, hf, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by simp [modeIsRight_eq_not_towardN, ht], by simp [modeIsRight_eq_not_towardN, hf], by omega⟩
  · intro hp
    rcases hpD hp with hlt | ⟨hf, ht, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by simp [modeIsRight_eq_not_towardN, hf], by simp [modeIsRight_eq_not_towardN, ht], by omega⟩

private lemma finish_step_DN (m₁ m₂ : StackMode)
    (D₁ D₂ : List (TokR × ℕ)) (N₁ N₂ : List (TokL × ℕ)) (n : ℕ)
    (hv2 : evalOneSidedValid guardSpec ⟨m₂, N₂, D₂⟩ = true)
    (hjblu : UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) N₁)
      (gsEffCushionLen specR (modePfxR m₁) D₁)
      (gsEffCushionLen specL (modePfxL m₂) N₂)
      (gsEffCushionLen specR (modePfxR m₂) D₂)
      N₁ N₂ D₁ D₂ n)
    (hdir_DN : towardN m₁ = true → towardN m₂ = false →
      GSFinalStepDir target_tm (evalStackCfg ⟨m₁, N₁, D₁⟩) n Dir.right)
    (hdir_ND : towardN m₁ = false → towardN m₂ = true →
      GSFinalStepDir target_tm (evalStackCfg ⟨m₁, N₁, D₁⟩) n Dir.left)
    (hreach : (evalStackCfg ⟨m₁, N₁, D₁⟩) [target_tm]⊢^{n} evalStackCfg ⟨m₂, N₂, D₂⟩) :
    evalOneSidedValid guardSpec ⟨m₂, N₂, D₂⟩ = true ∧
      ∃ k,
        UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
          (gsEffCushionLen specL (modePfxL m₁) N₁)
          (gsEffCushionLen specR (modePfxR m₁) D₁)
          (gsEffCushionLen specL (modePfxL m₂) N₂)
          (gsEffCushionLen specR (modePfxR m₂) D₂)
          N₁ N₂ D₁ D₂ k ∧
        (modeIsRight m₁ = true → modeIsRight m₂ = false →
          GSFinalStepDir target_tm (evalStackCfg ⟨m₁, N₁, D₁⟩) k Dir.left) ∧
        (modeIsRight m₁ = false → modeIsRight m₂ = true →
          GSFinalStepDir target_tm (evalStackCfg ⟨m₁, N₁, D₁⟩) k Dir.right) ∧
        ((evalStackCfg ⟨m₁, N₁, D₁⟩) [target_tm]⊢^{k} evalStackCfg ⟨m₂, N₂, D₂⟩) := by
  refine ⟨hv2, n, hjblu, ?_, ?_, hreach⟩
  · intro h1 h2
    rw [modeIsRight_eq_not_towardN] at h1 h2
    have hf : towardN m₁ = false := by cases h : towardN m₁ <;> simp_all
    have ht : towardN m₂ = true := by cases h : towardN m₂ <;> simp_all
    exact hdir_ND hf ht
  · intro h1 h2
    rw [modeIsRight_eq_not_towardN] at h1 h2
    have ht : towardN m₁ = true := by cases h : towardN m₁ <;> simp_all
    have hf : towardN m₂ = false := by cases h : towardN m₂ <;> simp_all
    exact hdir_DN ht hf

-- Structural helpers for `step_sound_*`

private lemma validN_cons_N1_head {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validN ((.L1, d) :: rest) = true) :
    ∃ e rest2, rest = (.L10, e) :: rest2 := by
  cases rest with
  | nil => nomatch hv
  | cons f rest2 =>
      rcases f with ⟨t, e⟩
      cases t with
      | L1 => nomatch hv
      | L10 => exact ⟨e, rest2, rfl⟩

private lemma validD_pushD0_le2_pushD1 {n m : ℕ} (_hn : n = 1 ∨ n = 2) (_hm : 1 ≤ m)
    {D : List (TokR × ℕ)} (hv : validD D = true) :
    validD (pushD0 n (pushD1 m D)) = true :=
  validD_pushD0 n (validD_pushD1 m hv)

private lemma encD_pushD0_le2_pushD1 {n m : ℕ} (_hn : n = 1 ∨ n = 2) (_hm : 1 ≤ m)
    {D : List (TokR × ℕ)} (hv : validD D = true) :
    encGuardedHalf specR (pushD0 n (pushD1 m D)) =
      (([0] : List (Fin 2)) ^ n) +> ((([1] : List (Fin 2)) ^ m) +> encGuardedHalf specR D) := by
  rw [encD_pushD0 n (validD_pushD1 m hv), encD_pushD1]

private lemma huD_pushD0_le2_pushD1 (n m : ℕ) (hn : n = 1 ∨ n = 2) (hm : 1 ≤ m)
    (D : List (TokR × ℕ)) :
    HalfUpdate specR D (pushD0 n (pushD1 m D)) 0 (n + m) false ∧
      guardedStackBitLen specR (pushD0 n (pushD1 m D)) = n + m + guardedStackBitLen specR D := by
  obtain ⟨a, r, hr⟩ := headD1_pushD1 m D hm
  have heq : pushD0 n (pushD1 m D) = [(.R0, n - 1)] ++ pushD1 m D := by
    rw [hr]
    rcases hn with rfl | rfl <;> rfl
  rw [heq]
  have hu := hu_prepend_out specR [(.R0, n - 1)] (huD_pushD1 m D)
  have hbl0 : guardedStackBitLen specR [(.R0, n - 1)] = n := by
    rcases hn with rfl | rfl <;> decide
  rw [hbl0] at hu
  refine ⟨hu, ?_⟩
  rw [bitLen_append, hbl0, blD_pushD1] ; omega

private lemma huD_pfx_mkCL (pfx Ds : List (TokR × ℕ)) (Ns : List (TokL × ℕ)) :
    ∃ rd wr, HalfUpdate specR (pfx ++ Ds) (mkCL Ds Ns).R rd wr false ∧
      rd ≤ guardedStackBitLen specR pfx + 4 ∧ wr ≤ 1 := by
  cases Ds with
  | nil =>
      refine ⟨guardedStackBitLen specR pfx, 0,
        Or.inl ⟨pfx, [], [], by simp, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 =>
          refine ⟨guardedStackBitLen specR pfx, 0,
            Or.inl ⟨pfx, [], (.R0, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
      | RW =>
          refine ⟨guardedStackBitLen specR pfx, 0,
            Or.inl ⟨pfx, [], (.RW, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
      | R1 =>
          match d with
          | 0 | 1 | d' + 4 =>
              refine ⟨guardedStackBitLen specR pfx, 0,
                Or.inl ⟨pfx, [], (.R1, _) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
          | 2 =>
              refine ⟨guardedStackBitLen specR pfx + 3, 0,
                Or.inl ⟨pfx ++ [(.R1, 2)], [], rest, (by simp [List.append_assoc]), rfl,
                  by rw [bitLen_append]; rfl, rfl, rfl⟩,
                by omega, by omega⟩
          | 3 =>
              refine ⟨guardedStackBitLen specR pfx + 4, 1,
                Or.inl ⟨pfx ++ [(.R1, 3)], [(.R1, 0)], rest, (by simp [List.append_assoc]), rfl,
                  by rw [bitLen_append]; rfl, rfl, rfl⟩,
                by omega, by omega⟩

private lemma huD_pfx_mkCL_pushD1 (pfx Ds : List (TokR × ℕ)) (m : ℕ) (hm : 1 ≤ m) (Ns : List (TokL × ℕ)) :
    ∃ rd wr, HalfUpdate specR (pfx ++ Ds) (mkCL (pushD1 m Ds) Ns).R rd wr false ∧
      rd ≤ guardedStackBitLen specR pfx + 3 ∧ wr ≤ m := by
  cases m with
  | zero => omega
  | succ m' =>
      cases Ds with
      | nil =>
          cases m' with
          | zero =>
              have hu := hu_prepend specR pfx (huD_pushD1 1 [])
              rw [Nat.add_zero] at hu
              exact ⟨guardedStackBitLen specR pfx, 1, hu, by omega, by omega⟩
          | succ m1 =>
              cases m1 with
              | zero =>
                  have hu := hu_prepend specR pfx (huD_pushD1 2 [])
                  rw [Nat.add_zero] at hu
                  exact ⟨guardedStackBitLen specR pfx, 2, hu, by omega, by omega⟩
              | succ m2 =>
                  cases m2 with
                  | zero =>
                      exact ⟨guardedStackBitLen specR pfx, 0,
                        Or.inl ⟨pfx, [], [], by simp, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                  | succ m3 =>
                      cases m3 with
                      | zero =>
                          exact ⟨guardedStackBitLen specR pfx, 1,
                            Or.inl ⟨pfx, [(.R1, 0)], [], by simp, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                      | succ m'' =>
                          have hu := hu_prepend specR pfx (huD_pushD1 (m'' + 5) [])
                          rw [Nat.add_zero] at hu
                          exact ⟨guardedStackBitLen specR pfx, m'' + 5, hu, by omega, by omega⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R0 =>
              cases m' with
              | zero =>
                  have hu := hu_prepend specR pfx (huD_pushD1 1 ((.R0, d) :: rest))
                  rw [Nat.add_zero] at hu
                  exact ⟨guardedStackBitLen specR pfx, 1, hu, by omega, by omega⟩
              | succ m1 =>
                  cases m1 with
                  | zero =>
                      have hu := hu_prepend specR pfx (huD_pushD1 2 ((.R0, d) :: rest))
                      rw [Nat.add_zero] at hu
                      exact ⟨guardedStackBitLen specR pfx, 2, hu, by omega, by omega⟩
                  | succ m2 =>
                      cases m2 with
                      | zero =>
                          exact ⟨guardedStackBitLen specR pfx, 0,
                            Or.inl ⟨pfx, [], (.R0, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                      | succ m3 =>
                          cases m3 with
                          | zero =>
                              exact ⟨guardedStackBitLen specR pfx, 1,
                                Or.inl ⟨pfx, [(.R1, 0)], (.R0, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                          | succ m'' =>
                              have hu := hu_prepend specR pfx (huD_pushD1 (m'' + 5) ((.R0, d) :: rest))
                              rw [Nat.add_zero] at hu
                              exact ⟨guardedStackBitLen specR pfx, m'' + 5, hu, by omega, by omega⟩
          | RW =>
              cases m' with
              | zero =>
                  have hu := hu_prepend specR pfx (huD_pushD1 1 ((.RW, d) :: rest))
                  rw [Nat.add_zero] at hu
                  exact ⟨guardedStackBitLen specR pfx, 1, hu, by omega, by omega⟩
              | succ m1 =>
                  cases m1 with
                  | zero =>
                      have hu := hu_prepend specR pfx (huD_pushD1 2 ((.RW, d) :: rest))
                      rw [Nat.add_zero] at hu
                      exact ⟨guardedStackBitLen specR pfx, 2, hu, by omega, by omega⟩
                  | succ m2 =>
                      cases m2 with
                      | zero =>
                          exact ⟨guardedStackBitLen specR pfx, 0,
                            Or.inl ⟨pfx, [], (.RW, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                      | succ m3 =>
                          cases m3 with
                          | zero =>
                              exact ⟨guardedStackBitLen specR pfx, 1,
                                Or.inl ⟨pfx, [(.R1, 0)], (.RW, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                          | succ m'' =>
                              have hu := hu_prepend specR pfx (huD_pushD1 (m'' + 5) ((.RW, d) :: rest))
                              rw [Nat.add_zero] at hu
                              exact ⟨guardedStackBitLen specR pfx, m'' + 5, hu, by omega, by omega⟩
          | R1 =>
              by_cases h2 : d + m' + 1 = 2
              · have hpush : (mkCL (pushD1 (m' + 1) ((.R1, d) :: rest)) Ns).R = rest :=
                  congrArg (fun x => (mkCL ((.R1, x) :: rest) Ns).R) h2
                rw [hpush]
                refine ⟨guardedStackBitLen specR pfx + d + 1, 0,
                  Or.inl ⟨pfx ++ [(.R1, d)], [], rest, (by simp [List.append_assoc]), rfl,
                    by rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega, rfl, rfl⟩,
                  by omega, by omega⟩
              · by_cases h3 : d + m' + 1 = 3
                · have hpush : (mkCL (pushD1 (m' + 1) ((.R1, d) :: rest)) Ns).R = (.R1, 0) :: rest :=
                    congrArg (fun x => (mkCL ((.R1, x) :: rest) Ns).R) h3
                  rw [hpush]
                  refine ⟨guardedStackBitLen specR pfx + d + 1, 1,
                    Or.inl ⟨pfx ++ [(.R1, d)], [(.R1, 0)], rest, (by simp [List.append_assoc]), rfl,
                      by rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega, rfl, rfl⟩,
                    by omega, by omega⟩
                · have hpush : (mkCL (pushD1 (m' + 1) ((.R1, d) :: rest)) Ns).R = (.R1, d + m' + 1) :: rest := by
                    change (mkCL ((.R1, d + m' + 1) :: rest) Ns).R = (.R1, d + m' + 1) :: rest
                    match hc : d + m' + 1 with
                    | 2 => exact False.elim (h2 hc)
                    | 3 => exact False.elim (h3 hc)
                    | 0 | 1 | _ + 4 => rfl
                  rw [hpush]
                  have hu := hu_prepend specR pfx (huD_pushD1 (m' + 1) ((.R1, d) :: rest))
                  rw [Nat.add_zero] at hu
                  refine ⟨guardedStackBitLen specR pfx, m' + 1, hu, by omega, by omega⟩

private lemma huD_pushD1_2_decDW (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.RW, d) :: rest) (pushD1 2 (decDW d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 4 ∧ wr ≤ 2 ∧
      (p = true → rd = guardedStackBitLen specR pfx + 4 ∧ wr = 2) := by
  cases d with
  | zero =>
      have hu := hu_prepend specR (pfx ++ [(.RW, 0)]) (huD_pushD1 2 rest)
      have hbl : guardedStackBitLen specR (pfx ++ [(.RW, 0)]) + 0 = guardedStackBitLen specR pfx + 4 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specR pfx + 4, 2, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 4, 2, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.R1, 1)], .RW, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD1_2_decDW_sub1 (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.RW, d + 1) :: rest) (pushD1 2 (decDW d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 8 ∧ wr ≤ 2 ∧
      (p = true → rd = guardedStackBitLen specR pfx + 8 ∧ wr = 2) := by
  cases d with
  | zero =>
      have hu := hu_prepend specR (pfx ++ [(.RW, 1)]) (huD_pushD1 2 rest)
      have hbl : guardedStackBitLen specR (pfx ++ [(.RW, 1)]) + 0 = guardedStackBitLen specR pfx + 8 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specR pfx + 8, 2, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 8, 2, decide (2 ≤ d' + 2),
        Or.inr ⟨pfx, [(.R1, 1)], .RW, d' + 2, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD1_1_decD0 (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.R0, d) :: rest) (pushD1 1 (decD0 d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 1 ∧ wr ≤ 1 ∧
      (p = true → rd = guardedStackBitLen specR pfx + 1 ∧ wr = 1) := by
  cases d with
  | zero =>
      have hu := hu_prepend specR (pfx ++ [(.R0, 0)]) (huD_pushD1 1 rest)
      have hbl : guardedStackBitLen specR (pfx ++ [(.R0, 0)]) + 0 = guardedStackBitLen specR pfx + 1 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specR pfx + 1, 1, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 1, 1, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.R1, 0)], .R0, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD1_1_decD0_sub2 (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.R0, d + 2) :: rest) (pushD1 1 (decD0 d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 3 ∧ wr ≤ 1 ∧
      (p = true → rd = guardedStackBitLen specR pfx + 3 ∧ wr = 1) := by
  cases d with
  | zero =>
      have hu := hu_prepend specR (pfx ++ [(.R0, 2)]) (huD_pushD1 1 rest)
      have hbl : guardedStackBitLen specR (pfx ++ [(.R0, 2)]) + 0 = guardedStackBitLen specR pfx + 3 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specR pfx + 3, 1, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 3, 1, decide (2 ≤ d' + 3),
        Or.inr ⟨pfx, [(.R1, 0)], .R0, d' + 3, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD1_1_decD0_sub3 (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.R0, d + 3) :: rest) (pushD1 1 (decD0 d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 4 ∧ wr ≤ 1 ∧
      (p = true → rd = guardedStackBitLen specR pfx + 4 ∧ wr = 1) := by
  cases d with
  | zero =>
      have hu := hu_prepend specR (pfx ++ [(.R0, 3)]) (huD_pushD1 1 rest)
      have hbl : guardedStackBitLen specR (pfx ++ [(.R0, 3)]) + 0 = guardedStackBitLen specR pfx + 4 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specR pfx + 4, 1, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 4, 1, decide (2 ≤ d' + 4),
        Or.inr ⟨pfx, [(.R1, 0)], .R0, d' + 4, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_D1_0_D0_0_pushD1_1_decDW (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.RW, d) :: rest)
      ((.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 4 ∧ wr ≤ 3 ∧
      (p = true → rd = guardedStackBitLen specR pfx + 4 ∧ wr = 3) := by
  cases d with
  | zero =>
      have hu := hu_prepend_out specR [(.R1, 0), (.R0, 0)]
        (hu_prepend specR (pfx ++ [(.RW, 0)]) (huD_pushD1 1 rest))
      have hrd : guardedStackBitLen specR (pfx ++ [(.RW, 0)]) + 0 = guardedStackBitLen specR pfx + 4 := by
        rw [bitLen_append]; rfl
      have hwr : guardedStackBitLen specR [(.R1, 0), (.R0, 0)] + 1 = 3 := by decide
      rw [hrd, hwr] at hu
      refine ⟨guardedStackBitLen specR pfx + 4, 3, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 4, 3, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.R1, 0), (.R0, 0), (.R1, 0)], .RW, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_mCL_DW (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ wr p, HalfUpdate specR ((.RW, d) :: rest)
      ((.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d rest)) 4 wr p ∧
      wr ≤ 4 ∧
      (p = true → guardedStackBitLen specR ((.RW, d) :: rest) =
        guardedStackBitLen specR ((.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d rest))) := by
  cases d with
  | zero =>
      have hu := hu_prepend_out specR [(.R1, 0), (.R0, 1)]
        (hu_prepend specR [(.RW, 0)] (huD_pushD1 1 rest))
      have hrd : guardedStackBitLen specR [(.RW, 0)] + 0 = 4 := by decide
      have hwr : guardedStackBitLen specR [(.R1, 0), (.R0, 1)] + 1 = 4 := by decide
      rw [hrd, hwr] at hu
      exact ⟨4, false, hu, by omega, fun h => by nomatch h⟩
  | succ d' =>
      refine ⟨4, decide (2 ≤ d' + 1),
        Or.inr ⟨[], [(.R1, 0), (.R0, 1), (.R1, 0)], .RW, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, fun _ => ?_⟩
      have hdec : pushD1 1 (decDW (d' + 1) rest) = (.R1, 0) :: (.RW, d') :: rest := rfl
      rw [hdec]
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW, blD_D1, blD_D0] ; omega

private lemma huD_mCL_even_DW (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.RW, d) :: rest)
      ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 4 ∧ wr ≤ 5 ∧
      (p = true → rd = guardedStackBitLen specR pfx + 4 ∧ wr = 5) := by
  cases d with
  | zero =>
      have hu := hu_prepend_out specR [(.R0, 0), (.R1, 0), (.R0, 1)]
        (hu_prepend specR (pfx ++ [(.RW, 0)]) (huD_pushD1 1 rest))
      have hrd : guardedStackBitLen specR (pfx ++ [(.RW, 0)]) + 0 = guardedStackBitLen specR pfx + 4 := by
        rw [bitLen_append]; rfl
      have hwr : guardedStackBitLen specR [(.R0, 0), (.R1, 0), (.R0, 1)] + 1 = 5 := by decide
      rw [hrd, hwr] at hu
      refine ⟨guardedStackBitLen specR pfx + 4, 5, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 4, 5, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 0)], .RW, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD0_1_decD1 (pfx : List (TokR × ℕ)) (d : ℕ) (rest : List (TokR × ℕ))
    (hvR : validD ((.R1, d) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.R1, d + 1) :: rest) (pushD0 1 (decD1 d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 5 ∧ wr ≤ 4 ∧
      (p = true → guardedStackBitLen specR (pfx ++ (.R1, d + 1) :: rest) ≤
        guardedStackBitLen specR (pushD0 1 (decD1 d rest)) + (guardedStackBitLen specR pfx + 1)) := by
  cases d with
  | zero =>
      have hvR0 : validD rest = true := validD_tail hvR
      have ⟨rd0, wr0, p0, hhu0, hrd0, hwr0, hp0⟩ := huD_pushD0 1 hvR0
      have hu := hu_prepend specR (pfx ++ [(.R1, 1)]) hhu0
      have hbl : guardedStackBitLen specR (pfx ++ [(.R1, 1)]) = guardedStackBitLen specR pfx + 2 := by
        rw [bitLen_append]; rfl
      rw [hbl, Nat.add_assoc] at hu
      refine ⟨guardedStackBitLen specR pfx + (2 + rd0), wr0, p0, ?_, by omega, by omega, fun hp => ?_⟩
      · rw [List.append_assoc] at hu; exact hu
      · obtain ⟨hne, _⟩ := hp0 hp
        cases rest with
        | nil => exact False.elim (hne rfl)
        | cons f0 r0 =>
            have hdec : decD1 0 (f0 :: r0) = f0 :: r0 := rfl
            rw [hdec, bitLen_append, blD_pushD0_cons 1 hvR0]
            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
  | succ d' =>
      refine ⟨guardedStackBitLen specR pfx + 2, 1, decide (2 ≤ d' + 2),
        Or.inr ⟨pfx, [(.R0, 0)], .R1, d' + 2, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ?_⟩
      have hdec : pushD0 1 (decD1 (d' + 1) rest) = (.R0, 0) :: (.R1, d') :: rest := rfl
      rw [hdec, bitLen_append]
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0, blD_D1] ; omega

private lemma huN_N1_N10_tail (pfx : List (TokL × ℕ)) (e : ℕ) (ns2 : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.L10, e) :: ns2) (pushN1 1 (decN10 e ns2)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 2 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specL (pfx ++ (.L10, e) :: ns2) =
        guardedStackBitLen specL (pushN1 1 (decN10 e ns2)) + (guardedStackBitLen specL pfx + 1)) := by
  cases e with
  | zero =>
      cases ns2 with
      | nil =>
          refine ⟨guardedStackBitLen specL pfx + 2, 2, false,
            Or.inl ⟨pfx ++ [(.L10, 0)], [(.L10, 0)], [], by simp, rfl,
              by rw [bitLen_append]; rfl, rfl, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
      | cons f r2 =>
          rcases f with ⟨tf, df⟩
          cases tf with
          | L1 =>
              refine ⟨guardedStackBitLen specL pfx + 2, 1, false,
                Or.inr ⟨pfx ++ [(.L10, 0)], [], .L1, df, df + 1, r2,
                  (by simp [List.append_assoc]), rfl, by decide,
                  by rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL] ; omega,
                  (decide_eq_false (by omega)).symm⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | L10 =>
              refine ⟨guardedStackBitLen specL pfx + 2, 1, false,
                Or.inl ⟨pfx ++ [(.L10, 0)], [(.L1, 0)], (.L10, df) :: r2,
                  (by simp [List.append_assoc]), rfl,
                  by rw [bitLen_append]; rfl, rfl, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
  | succ e' =>
      refine ⟨guardedStackBitLen specL pfx + 2, 1, decide (2 ≤ e' + 1),
        Or.inr ⟨pfx, [(.L1, 0)], .L10, e' + 1, e', ns2, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ?_⟩
      rw [bitLen_append]
      change guardedStackBitLen specL pfx + (guardedFrameBitLen specL (.L10, e' + 1) + guardedStackBitLen specL ns2) =
        guardedFrameBitLen specL (.L1, 0) + (guardedFrameBitLen specL (.L10, e') + guardedStackBitLen specL ns2) +
          (guardedStackBitLen specL pfx + 1)
      simp only [blN_N1, blN_N10] ; omega

private lemma huN_N10_1_pushN1_1 (ns : List (TokL × ℕ)) :
    ∃ rd wr, HalfUpdate specL ((.L10, 1) :: ns) (pushN1 1 ns) rd wr false ∧
      rd ≤ 4 ∧ wr ≤ 2 := by
  cases ns with
  | nil =>
      refine ⟨2, 0, Or.inr ⟨[], [], .L10, 1, 0, [], rfl, rfl, by decide,
        by decide, by decide,
        (decide_eq_false (by omega)).symm⟩, by omega, by omega⟩
  | cons f r2 =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | L1 =>
          refine ⟨4, 1, Or.inr ⟨[(.L10, 1)], [], .L1, df, df + 1, r2, rfl, rfl, by decide,
            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL] ; omega, (decide_eq_false (by omega)).symm⟩,
            by omega, by omega⟩
      | L10 =>
          refine ⟨4, 1, Or.inl ⟨[(.L10, 1)], [(.L1, 0)], (.L10, df) :: r2, rfl, rfl, rfl, rfl, rfl⟩,
            by omega, by omega⟩

private lemma huN_N1_N10_succ_tail (pfx : List (TokL × ℕ)) (e : ℕ) (ns2 : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.L10, e + 1) :: ns2) (pushN1 1 (decN10 e ns2)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 4 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specL (pfx ++ (.L10, e + 1) :: ns2) =
        guardedStackBitLen specL (pushN1 1 (decN10 e ns2)) + (guardedStackBitLen specL pfx + 3)) := by
  cases e with
  | zero =>
      have ⟨rd0, wr0, hhu0, hrd0, hwr0⟩ := huN_N10_1_pushN1_1 ns2
      refine ⟨guardedStackBitLen specL pfx + rd0, wr0, false,
        hu_prepend specL pfx hhu0, by omega, by omega, fun h => by nomatch h⟩
  | succ e' =>
      refine ⟨guardedStackBitLen specL pfx + 4, 1, decide (2 ≤ e' + 2),
        Or.inr ⟨pfx, [(.L1, 0)], .L10, e' + 2, e', ns2, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ?_⟩
      rw [bitLen_append]
      change guardedStackBitLen specL pfx + (guardedFrameBitLen specL (.L10, e' + 2) + guardedStackBitLen specL ns2) =
        guardedFrameBitLen specL (.L1, 0) + (guardedFrameBitLen specL (.L10, e') + guardedStackBitLen specL ns2) +
          (guardedStackBitLen specL pfx + 3)
      simp only [blN_N1, blN_N10] ; omega

private lemma huN_N10_pushN1_3 (dn : ℕ) (ns : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L10, dn) :: ns) (pushN1 3 (decN10 dn ns)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 4 ∧
      (p = true → guardedStackBitLen specL ((.L10, dn) :: ns) <
        guardedStackBitLen specL (pushN1 3 (decN10 dn ns))) := by
  cases dn with
  | zero =>
      cases ns with
      | nil =>
          refine ⟨2, 4, false, Or.inl ⟨[(.L10, 0)], [(.L1, 1), (.L10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
      | cons f r2 =>
          rcases f with ⟨tf, df⟩
          cases tf with
          | L1 =>
              refine ⟨2, 3, false, Or.inr ⟨[(.L10, 0)], [], .L1, df, df + 3, r2, rfl, rfl, by decide,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL] ; omega, (decide_eq_false (by omega)).symm⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | L10 =>
              refine ⟨2, 3, false, Or.inl ⟨[(.L10, 0)], [(.L1, 2)], (.L10, df) :: r2, rfl, rfl, rfl, rfl, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
  | succ dn' =>
      refine ⟨2, 3, decide (2 ≤ dn' + 1),
        Or.inr ⟨[], [(.L1, 2)], .L10, dn' + 1, dn', ns, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ?_⟩
      change guardedStackBitLen specL ((.L10, dn' + 1) :: ns) <
        guardedStackBitLen specL ((.L1, 2) :: (.L10, dn') :: ns)
      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma huN_N10_ge2_fallback (dn' : ℕ) (ns : List (TokL × ℕ)) :
    HalfUpdate specL ((.L10, dn' + 2) :: ns) (pushN1 1 (decN10 (dn' + 1) ns)) 4 1 true ∧
      guardedStackBitLen specL ((.L10, dn' + 2) :: ns) =
        guardedStackBitLen specL (pushN1 1 (decN10 (dn' + 1) ns)) + 3 := by
  refine ⟨Or.inr ⟨[], [(.L1, 0)], .L10, dn' + 2, dn', ns, rfl, rfl, by decide,
    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega,
    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
    (decide_eq_true (by omega)).symm⟩, ?_⟩
  change guardedStackBitLen specL ((.L10, dn' + 2) :: ns) =
    guardedStackBitLen specL ((.L1, 0) :: (.L10, dn') :: ns) + 3
  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma pushN10_1_n1_eq (q : ℕ) (Ns : List (TokL × ℕ)) (hNs : Ns ≠ []) :
    pushN10 1 (pushN10 q (pushN1 1 Ns)) = [(.L10, q)] ++ pushN1 1 Ns := by
  cases q with
  | zero => exact pushN10_pushN1_eq 1 1 (by omega) Ns hNs
  | succ q' =>
      rw [pushN10_pushN1_eq (q' + 1) 1 (by omega) Ns hNs]
      rfl

private lemma encN_exists_cons_one (xs : List (TokL × ℕ)) (hne : xs ≠ []) :
    ∃ t, encGuardedHalf specL xs = (1 : Fin 2) >> t := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons f rs =>
      have hc := ListBlank.cons_head_tail (encGuardedHalf specL (f :: rs))
      rw [encN_head_one] at hc
      exact ⟨(encGuardedHalf specL (f :: rs)).tail, hc.symm⟩

private lemma validD_D1_any (a b : ℕ) {rest : List (TokR × ℕ)}
    (hv : validD ((.R1, a) :: rest) = true) : validD ((.R1, b) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma validD_decD0_sub2 {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validD ((.R0, d + 2) :: rest) = true) : validD (decD0 d rest) = true := by
  cases rest with
  | nil => nomatch hv
  | cons g _ =>
      rcases g with ⟨tg, _⟩
      cases tg with
      | R0 => nomatch hv
      | R1 =>
          have hlt : d + 2 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
          omega
      | RW => cases d <;> exact hv

private lemma validD_decD0_sub3 {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validD ((.R0, d + 3) :: rest) = true) : validD (decD0 d rest) = true := by
  cases rest with
  | nil => nomatch hv
  | cons g _ =>
      rcases g with ⟨tg, _⟩
      cases tg with
      | R0 => nomatch hv
      | R1 =>
          have hlt : d + 3 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
          omega
      | RW => cases d <;> exact hv

private lemma validD_decD0_dec {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validD ((.R0, d + 1) :: rest) = true) : validD ((.R0, d) :: rest) = true := by
  cases rest with
  | nil => nomatch hv
  | cons g _ =>
      rcases g with ⟨tg, _⟩
      cases tg with
      | R0 => nomatch hv
      | RW => exact hv
      | R1 =>
          have hlt : d + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
          have hvr := (Bool.and_eq_true _ _ |>.mp hv).2
          change (decide (d < 2) && validD _) = true
          rw [decide_eq_true (by omega), hvr]; rfl

private lemma validD_decDW_sub1 {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validD ((.RW, d + 1) :: rest) = true) : validD (decDW d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encD_cons_D0_sub2 (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d + 2) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decD0 d rest) := by
  rw [encD_cons_D0, show d + 2 + 1 = 2 + (d + 1) by omega, list_pow_add, append_assoc_lb,
    ← encD_cons_D0, encD_cons_D0_dec]
  rfl

private lemma encD_cons_D0_sub3 (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R0, d + 3) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decD0 d rest) := by
  rw [encD_cons_D0, show d + 3 + 1 = 3 + (d + 1) by omega, list_pow_add, append_assoc_lb,
    ← encD_cons_D0, encD_cons_D0_dec]
  rfl

private lemma encD_cons_D1_succ (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d + 1) :: rest) =
      (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decD1 d rest) := by
  rw [encD_cons_D1, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_add, append_assoc_lb,
    ← encD_cons_D1, encD_cons_D1_dec]
  rfl

private lemma encD_cons_DW_succ (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.RW, d + 1) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR (decDW d rest) := by
  rw [encD_cons_DW, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_add, append_assoc_lb,
    ← encD_cons_DW, encD_cons_DW_dec]
  rfl

private lemma towardN_mkCL (Ds : List (TokR × ℕ)) (Ns : List (TokL × ℕ)) :
    towardN (mkCL Ds Ns).mode = false := by
  cases Ds with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, d⟩
      cases t with
      | R0 | RW => rfl
      | R1 => match d with | 0 | 1 | 2 | 3 | _ + 4 => rfl

private lemma pow2_asweep_12_lb (k : ℕ) (hk : 2 ≤ k) : 12 * k + 24 ≤ 34 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ k hk ih => rw [Nat.pow_succ]; omega

private lemma asweep_bounds (k : ℕ) (hk : 1 ≤ k) :
    12 * k + 24 ≤ 34 * 2 ^ k := by
  cases k with
  | zero => omega
  | succ k' =>
      cases k' with
      | zero => decide
      | succ _ => exact pow2_asweep_12_lb _ (by omega)

private lemma asweep_odd_arith (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ 34 * 2 ^ k - 4 * k - 38 ∧
    8 * k + 2 ≤ (34 * 2 ^ k - 4 * k - 38) + 16 := by
  have h12 := asweep_bounds k hk
  cases k with
  | zero => omega
  | succ k' =>
      cases k' with
      | zero => decide
      | succ _ => omega

private lemma asweep_even_arith (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ 34 * 2 ^ k - 4 * k - 34 ∧
    8 * k + 6 ≤ (34 * 2 ^ k - 4 * k - 34) + 16 := by
  have h12 := asweep_bounds k hk
  cases k with
  | zero => omega
  | succ k' =>
      cases k' with
      | zero => decide
      | succ _ => omega

private lemma blD_consumeZeros_le (need : ℕ) {xs ys : List (TokR × ℕ)}
    (hc : consumeZeros need xs = some ys) :
    guardedStackBitLen specR xs ≤ need + guardedStackBitLen specR ys := by
  cases xs with
  | nil => simp only [consumeZeros] at hc; cases Option.some.inj hc ; omega
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 | RW => simp only [consumeZeros] at hc; nomatch hc
      | R0 =>
          simp only [consumeZeros] at hc
          by_cases hle : need ≤ d + 1
          · rw [Nat.ble_eq.mpr hle] at hc; simp only [↓reduceIte] at hc
            split at hc
            · rename_i hz
              cases Option.some.inj hc
              have hrem0 : d + 1 - need = 0 := beq_iff_eq.mp hz
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
            · cases Option.some.inj hc
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
          · have hble : Nat.ble need (d + 1) = false := by
              cases h : Nat.ble need (d + 1) with | false => rfl | true => exact False.elim (hle (Nat.ble_eq.mp h))
            rw [hble] at hc; nomatch hc

private lemma pow1_odd (q : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (2 * q + 1)) +> t =
      (1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> t) := by
  rw [show 2 * q + 1 = 1 + 2 * q by omega, list_pow_add, append_assoc_lb, pow1_2m]; rfl

private lemma pow1_even (q : ℕ) (t : ListBlank (Fin 2)) :
    (([1] : List (Fin 2)) ^ (2 * q + 2)) +> t =
      (1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> t)) := by
  rw [show 2 * q + 2 = 1 + (2 * q + 1) by omega, list_pow_add, append_assoc_lb,
    show 2 * q + 1 = 2 * q + 1 by rfl, list_pow_add, append_assoc_lb, pow1_2m]; rfl

-- Length identities unfolding a head frame followed by `dec*`

private lemma blD_cons_decDW (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.RW, d) :: rest) = 4 + guardedStackBitLen specR (decDW d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decDW, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma blD_cons_decDW_sub1 (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.RW, d + 1) :: rest) = 8 + guardedStackBitLen specR (decDW d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decDW, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma blD_cons_decD0 (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.R0, d) :: rest) = 1 + guardedStackBitLen specR (decD0 d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decD0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma blD_cons_decD0_sub2 (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.R0, d + 2) :: rest) = 3 + guardedStackBitLen specR (decD0 d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decD0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma blD_cons_decD0_sub3 (d : ℕ) (rest : List (TokR × ℕ)) :
    guardedStackBitLen specR ((.R0, d + 3) :: rest) = 4 + guardedStackBitLen specR (decD0 d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decD0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

-- Combined odd/even step helper for `mCL` (with D1 head) and `mCL3`

private def optN10Pfx : ℕ → List (TokL × ℕ)
  | 0 => []
  | q' + 1 => [(.L10, q')]

private lemma blN_optN10Pfx (q : ℕ) :
    guardedStackBitLen specL (optN10Pfx q) = 2 * q := by
  cases q with
  | zero => rfl
  | succ q' => dsimp [optN10Pfx, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma pushN10_pushN1_opt_eq (k m : ℕ) (hm : 1 ≤ m) (Ns : List (TokL × ℕ)) (hNs : Ns ≠ []) :
    pushN10 k (pushN1 m Ns) = optN10Pfx k ++ pushN1 m Ns := by
  have h := pushN10_pushN1_eq k m hm Ns hNs
  cases k <;> exact h

private lemma step_sound_CL_ones (c_mode : StackMode)
    (hc_mode : c_mode = .mCR ∨ c_mode = .mCR3)
    (n_ones : ℕ) (hn_pos : 1 ≤ n_ones)
    (D_in D_rest : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (_hvD : validD D_in = true) (hvR : validD D_rest = true) (hvN : validN N = true)
    (pfx_in : List (TokR × ℕ)) (hpfx_eq : D_in = pfx_in ++ D_rest)
    (hpfx_le : guardedStackBitLen specR pfx_in ≤ n_ones)
    (hc_sum : cushionD c_mode + guardedStackBitLen specR D_in =
      n_ones + guardedStackBitLen specR D_rest)
    (henc_in : (match c_mode with
      | .mCR => encGuardedHalf specR D_in
      | .mCR3 => (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specR D_in
      | _ => default) = (([1] : List (Fin 2)) ^ n_ones) +> encGuardedHalf specR D_rest)
    (hs : stepCLOnes n_ones D_rest N = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight c_mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL c_mode) (N)) (gsEffCushionLen specR (modePfxR c_mode) (D_in))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (N) s'.L (D_in) s'.R n ∧
      (modeIsRight c_mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨c_mode, N, D_in⟩) n Dir.left) ∧
      (modeIsRight c_mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨c_mode, N, D_in⟩) n Dir.right) ∧
      ((evalStackCfg ⟨c_mode, N, D_in⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hc_eval : evalStackCfg ⟨c_mode, N, D_in⟩ =
      ((encGuardedHalf specL N) {{2}}> (((([1] : List (Fin 2)) ^ n_ones) +> encGuardedHalf specR D_rest))) := by
    rcases hc_mode with rfl | rfl <;> (simp only [evalStackCfg] at *; rw [← henc_in])
  have hc_tn : towardN c_mode = false := by rcases hc_mode with rfl | rfl <;> rfl
  have hN_ne : N ≠ [] := validN_ne_nil hvN
  by_cases hpar : n_ones % 2 = 1
  · have hbeq : (n_ones % 2 == 1) = true := beq_iff_eq.mpr hpar
    set q := n_ones / 2
    have hn_eq : n_ones = 2 * q + 1 := by omega
    set n1 := pushN10 q (pushN1 1 N)
    have hv_n1 : validN n1 = true := validN_pushN10 q (validN_pushN1_of_tail 1 (by omega) (validNTail_of_validN hvN))
    set n1' := pushN10 1 n1
    have hv_n1' : validN n1' = true := validN_pushN10 1 hv_n1
    have hn1'_eq : n1' = [(.L10, q)] ++ pushN1 1 N := pushN10_1_n1_eq q N hN_ne
    have hu_n1' : HalfUpdate specL N n1' 0 (2 * q + 3) false := by
      have hu := huN_prepend_pushN1 1 (by omega) [(.L10, q)] N hN_ne
      have hbl : guardedStackBitLen specL [(.L10, q)] + 1 = 2 * q + 3 := by
        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
      rw [hn1'_eq, ← hbl]; exact hu
    have hbl_n1' : guardedStackBitLen specL n1' = 2 * q + 3 + guardedStackBitLen specL N := by
      rw [hn1'_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
    have hpre_steps : ((encGuardedHalf specL N) {{2}}> (((([1] : List (Fin 2)) ^ n_ones) +> encGuardedHalf specR D_rest)))
        [target_tm]⊢^{1 + 2 * q}
        ((encGuardedHalf specL n1) {{4}}> (encGuardedHalf specR D_rest)) := by
      rw [hn_eq, pow1_odd]
      have hs1 : step target_tm ((encGuardedHalf specL N) {{2}}> (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specR D_rest)))) =
          some ((((1 : Fin 2) >> encGuardedHalf specL N)) {{4}}> (((([1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specR D_rest))) :=
        step_headR (raw_C1 _ _)
      have hsw := sweep_DL_11 q (encGuardedHalf specR D_rest) ((1 : Fin 2) >> encGuardedHalf specL N)
      rw [show (([1, 0] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> encGuardedHalf specL N) =
        encGuardedHalf specL n1 from
        (Eq.trans (encN_pushN10 q (pushN1 1 N))
          (congrArg ((([1, 0] : List (Fin 2)) ^ q) +> ·) (encN_pushN1 1 N))).symm] at hsw
      rw [Nat.add_comm 1 (2 * q)]
      exact mstep_cons hs1 hsw
    simp only [stepCLOnes, hbeq, ↓reduceIte] at hs
    cases D_rest with
    | nil =>
        simp only at hs; cases Option.some.inj hs
        have hv2 : evalOneSidedValid guardSpec ⟨.mCR, n1', []⟩ = true :=
          (evalValid_iff _).mpr ⟨rfl, rfl, hv_n1'⟩
        refine finish_step_DN c_mode .mCR D_in [] N n1' (n_ones + 2) hv2 ?_
          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ hf => by nomatch hf) ?_
        · refine jblu_DN c_mode .mCR _ _ _ _ (n_ones + 2) (by omega)
            (guardedStackBitLen specR pfx_in) 0 0 (2 * q + 3) false false
            (by rw [hpfx_eq]; exact Or.inl ⟨pfx_in, [], [], rfl, rfl, rfl, rfl, rfl⟩)
            hu_n1' (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
            (fun hf => nomatch hf) (fun hf => nomatch hf)
        · rw [hc_eval]; simp only [evalStackCfg, encD_nil, n1', encN_pushN10]
          have htail := tm_DL_odd_empty (encGuardedHalf specL n1)
          have htot := mstep_add hpre_steps htail
          rw [show 1 + 2 * q + 2 = n_ones + 2 by omega] at htot
          exact htot
    | cons f ds2 =>
        rcases f with ⟨t, d⟩
        cases t with
        | R1 => simp only at hs; nomatch hs
        | RW =>
            simp only at hs; cases Option.some.inj hs
            have hv2 : evalOneSidedValid guardSpec ⟨.mAL, n1', pushD1 2 (decDW d ds2)⟩ = true :=
              (evalValid_iff _).mpr ⟨rfl, validD_pushD1 2 (validD_decDW d hvR), hv_n1'⟩
            have htm := tm_DL_odd_DW (encGuardedHalf specR (decDW d ds2)) (encGuardedHalf specL n1)
            refine finish_step_DN c_mode .mAL D_in (pushD1 2 (decDW d ds2)) N n1' (n_ones + 3) hv2 ?_
              (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
            · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_eq⟩ := huD_pushD1_2_decDW pfx_in d ds2
              rw [← hpfx_eq] at huD
              refine jblu_DN c_mode .mAL D_in (pushD1 2 (decDW d ds2)) N n1' (n_ones + 3) (by omega)
                rdD wrD 0 (2 * q + 3) pD false huD hu_n1'
                (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                (fun hm => by rw [hc_tn] at hm; nomatch hm)
                (fun _ => Or.inr ⟨hc_tn, rfl, by
                  have hbl_aft : guardedStackBitLen specR (pushD1 2 (decDW d ds2)) =
                      2 + guardedStackBitLen specR (decDW d ds2) := blD_pushD1 2 _
                  have hbl_dr : guardedStackBitLen specR ((.RW, d) :: ds2) =
                      4 + guardedStackBitLen specR (decDW d ds2) :=
                    blD_cons_decDW d ds2
                  change _ ≤ 0 + _ + _; omega⟩)
                (fun hf => nomatch hf)
            · rw [hc_eval]; rw [encD_cons_DW_dec] at hpre_steps ⊢
              have hd := gsDir_add (by omega) hpre_steps htm.2
              rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at hd
            · rw [hc_eval, encD_cons_DW_dec]; simp only [evalStackCfg, encD_pushD1, n1', encN_pushN10]
              rw [encD_cons_DW_dec] at hpre_steps
              have htot := mstep_add hpre_steps htm.1
              rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
        | R0 =>
            match d with
            | 1 =>
                simp only at hs; cases Option.some.inj hs
                have hv_ds2 : validD ds2 = true := validD_tail hvR
                have hv2 : evalOneSidedValid guardSpec (mkCL ds2 n1') = true :=
                  (evalValid_iff _).mpr ⟨headD_mkCL hv_ds2 _, validD_mkCL hv_ds2 _, mkCL_fieldN_valid _ hv_n1'⟩
                refine finish_step_DN c_mode (mkCL ds2 n1').mode D_in (mkCL ds2 n1').R N (mkCL ds2 n1').L (n_ones + 2) hv2 ?_
                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht)
                  (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
                · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL (pfx_in ++ [(.R0, 1)]) ds2 n1'
                  have hpfx_ds2 : D_in = (pfx_in ++ [(.R0, 1)]) ++ ds2 := by rw [hpfx_eq]; simp [List.append_assoc]
                  have hblp : guardedStackBitLen specR (pfx_in ++ [(.R0, 1)]) = guardedStackBitLen specR pfx_in + 2 := by
                    rw [bitLen_append]; rfl
                  rw [hblp] at hrdD
                  rw [← hpfx_ds2] at huD
                  rw [mkCL_fieldN]
                  refine jblu_DN c_mode (mkCL ds2 n1').mode D_in (mkCL ds2 n1').R N n1' (n_ones + 2) (by omega)
                    rdD wrD 0 (2 * q + 3) false false huD hu_n1'
                    (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                    (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                    (fun hf => nomatch hf) (fun hf => nomatch hf)
                · rw [hc_eval, eval_mkCL_eta]; simp only [evalStackCfg, n1', encN_pushN10]
                  rw [encD_cons_D0] at hpre_steps ⊢
                  have htail := tm_DL_odd_D0_1 (encGuardedHalf specR ds2) (encGuardedHalf specL n1)
                  have htot := mstep_add hpre_steps htail
                  rwa [show (1 + 2 * q) + 2 = n_ones + 2 by omega] at htot
            | d' + 2 =>
                simp only at hs; cases Option.some.inj hs
                have hv_res : validD (pushD1 1 (decD0 d' ds2)) = true := validD_pushD1 1 (validD_decD0_sub2 hvR)
                have hv2 : evalOneSidedValid guardSpec ⟨.mAL, n1', pushD1 1 (decD0 d' ds2)⟩ = true :=
                  (evalValid_iff _).mpr ⟨rfl, hv_res, hv_n1'⟩
                have htm := tm_DL_odd_D0_ge2 (encGuardedHalf specR (decD0 d' ds2)) (encGuardedHalf specL n1)
                refine finish_step_DN c_mode .mAL D_in (pushD1 1 (decD0 d' ds2)) N n1' (n_ones + 3) hv2 ?_
                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_eq⟩ := huD_pushD1_1_decD0_sub2 pfx_in d' ds2
                  rw [← hpfx_eq] at huD
                  refine jblu_DN c_mode .mAL D_in (pushD1 1 (decD0 d' ds2)) N n1' (n_ones + 3) (by omega)
                    rdD wrD 0 (2 * q + 3) pD false huD hu_n1'
                    (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                    (fun hm => by rw [hc_tn] at hm; nomatch hm)
                    (fun _ => Or.inr ⟨hc_tn, rfl, by
                      have hbl_aft : guardedStackBitLen specR (pushD1 1 (decD0 d' ds2)) =
                          1 + guardedStackBitLen specR (decD0 d' ds2) := blD_pushD1 1 _
                      have hbl_dr : guardedStackBitLen specR ((.R0, d' + 2) :: ds2) =
                          3 + guardedStackBitLen specR (decD0 d' ds2) :=
                        blD_cons_decD0_sub2 d' ds2
                      change _ ≤ 0 + _ + _; omega⟩)
                    (fun hf => nomatch hf)
                · rw [hc_eval]; rw [encD_cons_D0_sub2] at hpre_steps ⊢
                  have hd := gsDir_add (by omega) hpre_steps htm.2
                  rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at hd
                · rw [hc_eval, encD_cons_D0_sub2]; simp only [evalStackCfg, encD_pushD1, n1', encN_pushN10]
                  rw [encD_cons_D0_sub2] at hpre_steps
                  have htot := mstep_add hpre_steps htm.1
                  rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
            | 0 =>
                have hvR_tail : validD ds2 = true := validD_tail hvR
                cases ds2 with
                | nil => nomatch hvR
                | cons f2 ds3 =>
                    rcases f2 with ⟨t2, d2⟩
                    cases t2 with
                    | R0 => nomatch hvR
                    | RW =>
                        simp only at hs; cases Option.some.inj hs
                        have hv_dw : validD ((.RW, d2) :: ds3) = true := hvR_tail
                        have hv_p1 : validD (pushD1 1 (decDW d2 ds3)) = true := validD_pushD1 1 (validD_decDW d2 hv_dw)
                        obtain ⟨a1, r1, h1⟩ := headD1_pushD1 1 (decDW d2 ds3) (by omega)
                        have hv_res : validD ((.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 ds3)) = true := by
                          rw [h1] at hv_p1 ⊢; exact hv_p1
                        have hv2 : evalOneSidedValid guardSpec
                            ⟨.mAL, n1', (.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 ds3)⟩ = true :=
                          (evalValid_iff _).mpr ⟨rfl, hv_res, hv_n1'⟩
                        have htm := tm_DL_odd_D0_0_DW (encGuardedHalf specR (decDW d2 ds3)) (encGuardedHalf specL n1)
                        refine finish_step_DN c_mode .mAL D_in ((.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 ds3)) N n1' (n_ones + 3) hv2 ?_
                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                        · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_eq⟩ := huD_D1_0_D0_0_pushD1_1_decDW (pfx_in ++ [(.R0, 0)]) d2 ds3
                          have hpfx2 : D_in = (pfx_in ++ [(.R0, 0)]) ++ (.RW, d2) :: ds3 := by rw [hpfx_eq]; simp [List.append_assoc]
                          have hblp : guardedStackBitLen specR (pfx_in ++ [(.R0, 0)]) = guardedStackBitLen specR pfx_in + 1 := by
                            rw [bitLen_append]; rfl
                          rw [hblp] at hrdD
                          rw [← hpfx2] at huD
                          refine jblu_DN c_mode .mAL D_in _ N n1' (n_ones + 3) (by omega)
                            rdD wrD 0 (2 * q + 3) pD false huD hu_n1'
                            (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                            (fun hm => by rw [hc_tn] at hm; nomatch hm)
                            (fun _ => Or.inr ⟨hc_tn, rfl, by
                              have hbl_aft : guardedStackBitLen specR ((.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 ds3)) =
                                  3 + guardedStackBitLen specR (decDW d2 ds3) := by
                                change 1 + (1 + guardedStackBitLen specR (pushD1 1 (decDW d2 ds3))) = _
                                rw [blD_pushD1] ; omega
                              have hbl_dr : guardedStackBitLen specR ((.R0, 0) :: (.RW, d2) :: ds3) =
                                  5 + guardedStackBitLen specR (decDW d2 ds3) := by
                                change 1 + guardedStackBitLen specR ((.RW, d2) :: ds3) = _
                                rw [blD_cons_decDW] ; omega
                              change _ ≤ 0 + _ + _; omega⟩)
                            (fun hf => nomatch hf)
                        · rw [hc_eval]; rw [encD_cons_D0, encD_cons_DW_dec] at hpre_steps ⊢
                          have hd := gsDir_add (by omega) hpre_steps htm.2
                          rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at hd
                        · rw [hc_eval, encD_cons_D0, encD_cons_DW_dec]
                          simp only [evalStackCfg, encD_cons_D1, encD_cons_D0, encD_pushD1, n1', encN_pushN10]
                          rw [encD_cons_D0, encD_cons_DW_dec] at hpre_steps
                          have htot := mstep_add hpre_steps htm.1
                          rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
                    | R1 =>
                        match d2 with
                        | d2' + 1 =>
                            simp only at hs; cases Option.some.inj hs
                            have hv_d1 : validD ((.R1, d2') :: ds3) = true := validD_D1_any (d2' + 1) d2' hvR_tail
                            have hv2 : evalOneSidedValid guardSpec ⟨.mEL, n1', pushD0 1 (decD1 d2' ds3)⟩ = true :=
                              (evalValid_iff _).mpr ⟨rfl, validD_pushD0 1 (validD_decD1 d2' hv_d1), hv_n1'⟩
                            have htm := tm_DL_odd_D0_0_D1_ge1 (encGuardedHalf specR (decD1 d2' ds3)) (encGuardedHalf specL n1)
                            refine finish_step_DN c_mode .mEL D_in (pushD0 1 (decD1 d2' ds3)) N n1' (n_ones + 3) hv2 ?_
                              (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                            · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_le⟩ := huD_pushD0_1_decD1 (pfx_in ++ [(.R0, 0)]) d2' ds3 hv_d1
                              have hpfx2 : D_in = (pfx_in ++ [(.R0, 0)]) ++ (.R1, d2' + 1) :: ds3 := by rw [hpfx_eq]; simp [List.append_assoc]
                              have hblp : guardedStackBitLen specR (pfx_in ++ [(.R0, 0)]) = guardedStackBitLen specR pfx_in + 1 := by
                                rw [bitLen_append]; rfl
                              rw [hblp] at hrdD hpD_le
                              rw [← hpfx2] at huD hpD_le
                              refine jblu_DN c_mode .mEL D_in (pushD0 1 (decD1 d2' ds3)) N n1' (n_ones + 3) (by omega)
                                rdD wrD 0 (2 * q + 3) pD false huD hu_n1'
                                (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                (fun hm => by rw [hc_tn] at hm; nomatch hm)
                                (fun hp => Or.inr ⟨hc_tn, rfl, by
                                  have hbl_in : guardedStackBitLen specR D_in =
                                      guardedStackBitLen specR pfx_in +
                                        guardedStackBitLen specR ((.R0, 0) :: (.R1, d2' + 1) :: ds3) := by
                                    rw [hpfx_eq, bitLen_append]
                                  have h1 := hpD_le hp
                                  change _ ≤ 0 + _ + _
                                  cases c_mode with
                                  | mCR => have hc_sum' := hc_sum; simp only [cushionD] at hc_sum' ⊢; omega
                                  | mCR3 => have hc_sum' := hc_sum; simp only [cushionD] at hc_sum' ⊢; omega
                                  | mAL | mEL | mFR => rcases hc_mode with hc | hc <;> nomatch hc⟩)
                                (fun hf => nomatch hf)
                            · rw [hc_eval]; rw [encD_cons_D0, encD_cons_D1_succ] at hpre_steps ⊢
                              have hd := gsDir_add (by omega) hpre_steps htm.2
                              rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at hd
                            · rw [hc_eval, encD_cons_D0, encD_cons_D1_succ]
                              simp only [evalStackCfg, encD_pushD0 1 (validD_decD1 d2' hv_d1), n1', encN_pushN10]
                              rw [encD_cons_D0, encD_cons_D1_succ] at hpre_steps
                              have htot := mstep_add hpre_steps htm.1
                              rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
                        | 0 =>
                            set n2 := pushN1 1 n1'
                            have hv_n2 : validN n2 = true := validN_pushN1_of_tail 1 (by omega) (validNTail_of_validN hv_n1')
                            have hn2_eq : n2 = [(.L1, 0), (.L10, q)] ++ pushN1 1 N :=
                              congrArg (pushN1 1) hn1'_eq
                            have hu_n2 : HalfUpdate specL N n2 0 (2 * q + 4) false := by
                              have hu := huN_prepend_pushN1 1 (by omega) [(.L1, 0), (.L10, q)] N hN_ne
                              have hbl : guardedStackBitLen specL [(.L1, 0), (.L10, q)] + 1 = 2 * q + 4 := by
                                dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                              rw [hn2_eq, ← hbl]; exact hu
                            have hbl_n2 : guardedStackBitLen specL n2 = 2 * q + 4 + guardedStackBitLen specL N := by
                              rw [hn2_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                            have hvR3 : validD ds3 = true := validD_tail hvR_tail
                            have hpfx_ds3 : D_in = (pfx_in ++ [(.R0, 0), (.R1, 0)]) ++ ds3 := by rw [hpfx_eq]; simp [List.append_assoc]
                            have hbl_pfx2 : guardedStackBitLen specR (pfx_in ++ [(.R0, 0), (.R1, 0)]) =
                                guardedStackBitLen specR pfx_in + 2 := by
                              rw [bitLen_append]; rfl
                            cases ds3 with
                            | nil =>
                                simp only at hs; cases Option.some.inj hs
                                have hv2 : evalOneSidedValid guardSpec ⟨.mFR, n2, []⟩ = true :=
                                  (evalValid_iff _).mpr ⟨rfl, rfl, hv_n2⟩
                                refine finish_step_DN c_mode .mFR D_in [] N n2 (n_ones + 3) hv2 ?_
                                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ hf => by nomatch hf) ?_
                                · refine jblu_DN c_mode .mFR D_in [] N n2 (n_ones + 3) (by omega)
                                    (guardedStackBitLen specR (pfx_in ++ [(.R0, 0), (.R1, 0)])) 0 0 (2 * q + 4) false false
                                    (by rw [hpfx_ds3]; exact Or.inl ⟨pfx_in ++ [(.R0, 0), (.R1, 0)], [], [], rfl, rfl, rfl, rfl, rfl⟩)
                                    hu_n2 (by rw [hbl_pfx2]; omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                    (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                    (fun hf => nomatch hf) (fun hf => nomatch hf)
                                · rw [hc_eval, encD_cons_D0, encD_cons_D1]
                                  simp only [evalStackCfg, encD_nil, n2, encN_pushN1, n1', encN_pushN10]
                                  rw [encD_cons_D0, encD_cons_D1, encD_nil] at hpre_steps
                                  have htail := tm_DL_odd_D0_0_D1_0_empty (encGuardedHalf specL n1)
                                  have htot := mstep_add hpre_steps htail
                                  rw [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
                                  exact htot
                            | cons f3 ds4 =>
                                rcases f3 with ⟨t3, d3⟩
                                cases t3 with
                                | R1 => simp only at hs; nomatch hs
                                | R0 =>
                                    have hvR4 : validD ds4 = true := validD_tail hvR3
                                    match d3 with
                                    | 0 =>
                                        simp only at hs; cases Option.some.inj hs
                                        have hv2 : evalOneSidedValid guardSpec ⟨.mFR, n2, ds4⟩ = true :=
                                          (evalValid_iff _).mpr ⟨rfl, hvR4, hv_n2⟩
                                        refine finish_step_DN c_mode .mFR D_in ds4 N n2 (n_ones + 3) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ hf => by nomatch hf) ?_
                                        · have hbl_p3 : guardedStackBitLen specR (pfx_in ++ [(.R0, 0), (.R1, 0), (.R0, 0)]) =
                                              guardedStackBitLen specR pfx_in + 3 := by
                                            rw [bitLen_append]; rfl
                                          have hpfx_ds4 : D_in = (pfx_in ++ [(.R0, 0), (.R1, 0), (.R0, 0)]) ++ ds4 := by
                                            rw [hpfx_eq]; simp [List.append_assoc]
                                          refine jblu_DN c_mode .mFR D_in ds4 N n2 (n_ones + 3) (by omega)
                                            (guardedStackBitLen specR (pfx_in ++ [(.R0, 0), (.R1, 0), (.R0, 0)])) 0 0 (2 * q + 4) false false
                                            (by rw [hpfx_ds4]; exact Or.inl ⟨pfx_in ++ [(.R0, 0), (.R1, 0), (.R0, 0)], [], ds4, rfl, rfl, rfl, rfl, rfl⟩)
                                            hu_n2 (by rw [hbl_p3]; omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                                        · rw [hc_eval, encD_cons_D0, encD_cons_D1, encD_cons_D0]
                                          simp only [evalStackCfg, n2, encN_pushN1, n1', encN_pushN10]
                                          rw [encD_cons_D0, encD_cons_D1, encD_cons_D0] at hpre_steps
                                          have htail := tm_DL_odd_D0_0_D1_0_D0_0 (encGuardedHalf specR ds4) (encGuardedHalf specL n1)
                                          have htot := mstep_add hpre_steps htail
                                          rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
                                    | 1 =>
                                        simp only at hs; cases Option.some.inj hs
                                        have hv_out : validD ((.R0, 0) :: ds4) = true := validD_decD0_dec hvR3
                                        have hv2 : evalOneSidedValid guardSpec ⟨.mFR, n2, (.R0, 0) :: ds4⟩ = true :=
                                          (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n2⟩
                                        refine finish_step_DN c_mode .mFR D_in ((.R0, 0) :: ds4) N n2 (n_ones + 3) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ hf => by nomatch hf) ?_
                                        · have huD : HalfUpdate specR D_in ((.R0, 0) :: ds4) (guardedStackBitLen specR pfx_in + 3) 0 false := by
                                            rw [hpfx_ds3]
                                            refine Or.inr ⟨pfx_in ++ [(.R0, 0), (.R1, 0)], [], .R0, 1, 0, ds4, rfl, rfl, by decide, ?_, ?_, rfl⟩
                                            · rw [hbl_pfx2]; rfl
                                            · decide
                                          refine jblu_DN c_mode .mFR D_in ((.R0, 0) :: ds4) N n2 (n_ones + 3) (by omega)
                                            (guardedStackBitLen specR pfx_in + 3) 0 0 (2 * q + 4) false false huD hu_n2
                                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                                        · rw [hc_eval]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0] at hpre_steps ⊢
                                          simp only [evalStackCfg, encD_cons_D0, n2, encN_pushN1, n1', encN_pushN10]
                                          have htail := tm_DL_odd_D0_0_D1_0_D0_0 ((0 : Fin 2) >> encGuardedHalf specR ds4) (encGuardedHalf specL n1)
                                          have htot := mstep_add hpre_steps htail
                                          rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
                                    | 2 =>
                                        simp only at hs; cases Option.some.inj hs
                                        set n2_p2 := pushN1 2 n2
                                        have hv_n2_p2 : validN n2_p2 = true := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hv_n2)
                                        have hv2 : evalOneSidedValid guardSpec (mkCL ds4 n2_p2) = true :=
                                          (evalValid_iff _).mpr ⟨headD_mkCL hvR4 _, validD_mkCL hvR4 _, mkCL_fieldN_valid _ hv_n2_p2⟩
                                        have hn2p2_eq : n2_p2 = [(.L1, 2), (.L10, q)] ++ pushN1 1 N :=
                                          congrArg (fun x => pushN1 2 (pushN1 1 x)) hn1'_eq
                                        have hu_n2p2 : HalfUpdate specL N n2_p2 0 (2 * q + 6) false := by
                                          have hu := huN_prepend_pushN1 1 (by omega) [(.L1, 2), (.L10, q)] N hN_ne
                                          have hbl : guardedStackBitLen specL [(.L1, 2), (.L10, q)] + 1 = 2 * q + 6 := by
                                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                          rw [hn2p2_eq, ← hbl]; exact hu
                                        have hbl_n2p2 : guardedStackBitLen specL n2_p2 = 2 * q + 6 + guardedStackBitLen specL N := by
                                          rw [hn2p2_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                        refine finish_step_DN c_mode (mkCL ds4 n2_p2).mode D_in (mkCL ds4 n2_p2).R N (mkCL ds4 n2_p2).L (n_ones + 5) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht)
                                          (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
                                        · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL (pfx_in ++ [(.R0, 0), (.R1, 0), (.R0, 2)]) ds4 n2_p2
                                          have hpfx4 : D_in = (pfx_in ++ [(.R0, 0), (.R1, 0), (.R0, 2)]) ++ ds4 := by rw [hpfx_eq]; simp [List.append_assoc]
                                          have hblp4 : guardedStackBitLen specR (pfx_in ++ [(.R0, 0), (.R1, 0), (.R0, 2)]) =
                                              guardedStackBitLen specR pfx_in + 5 := by
                                            rw [bitLen_append]; rfl
                                          rw [hblp4] at hrdD
                                          rw [← hpfx4] at huD; rw [mkCL_fieldN]
                                          refine jblu_DN c_mode (mkCL ds4 n2_p2).mode D_in (mkCL ds4 n2_p2).R N n2_p2 (n_ones + 5) (by omega)
                                            rdD wrD 0 (2 * q + 6) false false huD hu_n2p2
                                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                                        · rw [hc_eval, eval_mkCL_eta]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0] at hpre_steps ⊢
                                          simp only [evalStackCfg, n2_p2, n2, encN_pushN1, n1', encN_pushN10]
                                          have htail := tm_DL_odd_D0_0_D1_0_D0_2 (encGuardedHalf specR ds4) (encGuardedHalf specL n1)
                                          have htot := mstep_add hpre_steps htail
                                          rwa [show (1 + 2 * q) + 5 = n_ones + 5 by omega] at htot
                                    | d3' + 3 =>
                                        simp only at hs; cases Option.some.inj hs
                                        set n2_p2 := pushN1 2 n2
                                        have hv_n2_p2 : validN n2_p2 = true := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hv_n2)
                                        have hv_out : validD (pushD1 1 (decD0 d3' ds4)) = true := validD_pushD1 1 (validD_decD0_sub3 hvR3)
                                        have hv2 : evalOneSidedValid guardSpec ⟨.mAL, n2_p2, pushD1 1 (decD0 d3' ds4)⟩ = true :=
                                          (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n2_p2⟩
                                        have hn2p2_eq : n2_p2 = [(.L1, 2), (.L10, q)] ++ pushN1 1 N :=
                                          congrArg (fun x => pushN1 2 (pushN1 1 x)) hn1'_eq
                                        have hu_n2p2 : HalfUpdate specL N n2_p2 0 (2 * q + 6) false := by
                                          have hu := huN_prepend_pushN1 1 (by omega) [(.L1, 2), (.L10, q)] N hN_ne
                                          have hbl : guardedStackBitLen specL [(.L1, 2), (.L10, q)] + 1 = 2 * q + 6 := by
                                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                                          rw [hn2p2_eq, ← hbl]; exact hu
                                        have hbl_n2p2 : guardedStackBitLen specL n2_p2 = 2 * q + 6 + guardedStackBitLen specL N := by
                                          rw [hn2p2_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                                        have htm := tm_DL_odd_D0_0_D1_0_D0_ge3 (encGuardedHalf specR (decD0 d3' ds4)) (encGuardedHalf specL n1)
                                        refine finish_step_DN c_mode .mAL D_in (pushD1 1 (decD0 d3' ds4)) N n2_p2 (n_ones + 6) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                                        · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_1_decD0_sub3 (pfx_in ++ [(.R0, 0), (.R1, 0)]) d3' ds4
                                          rw [hbl_pfx2] at hrdD
                                          rw [← hpfx_ds3] at huD
                                          refine jblu_DN c_mode .mAL D_in (pushD1 1 (decD0 d3' ds4)) N n2_p2 (n_ones + 6) (by omega)
                                            rdD wrD 0 (2 * q + 6) pD false huD hu_n2p2
                                            (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                            (fun hm => by rw [hc_tn] at hm; nomatch hm)
                                            (fun _ => Or.inr ⟨hc_tn, rfl, by
                                              have hbl_aft : guardedStackBitLen specR (pushD1 1 (decD0 d3' ds4)) =
                                                  1 + guardedStackBitLen specR (decD0 d3' ds4) := blD_pushD1 1 _
                                              have hbl_dr : guardedStackBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, d3' + 3) :: ds4) =
                                                  6 + guardedStackBitLen specR (decD0 d3' ds4) := by
                                                change 1 + (1 + guardedStackBitLen specR ((.R0, d3' + 3) :: ds4)) = _
                                                rw [blD_cons_decD0_sub3] ; omega
                                              change _ ≤ 0 + _ + _; omega⟩)
                                            (fun hf => nomatch hf)
                                        · rw [hc_eval]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0_sub3] at hpre_steps ⊢
                                          have hd := gsDir_add (by omega) hpre_steps htm.2
                                          rwa [show (1 + 2 * q) + 6 = n_ones + 6 by omega] at hd
                                        · rw [hc_eval]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0_sub3] at hpre_steps ⊢
                                          simp only [evalStackCfg, encD_pushD1, n2_p2, n2, encN_pushN1, n1', encN_pushN10]
                                          have htot := mstep_add hpre_steps htm.1
                                          rwa [show (1 + 2 * q) + 6 = n_ones + 6 by omega] at htot
                                | RW =>
                                    match d3 with
                                    | 0 =>
                                        simp only at hs; cases Option.some.inj hs
                                        set n2_p2 := pushN1 2 n2
                                        have hv_n2_p2 : validN n2_p2 = true := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hv_n2)
                                        have hvR4 : validD ds4 = true := validD_tail hvR3
                                        have hv_p1 : validD (pushD1 1 ds4) = true := validD_pushD1 1 hvR4
                                        have hv2 : evalOneSidedValid guardSpec (mkCL (pushD1 1 ds4) n2_p2) = true :=
                                          (evalValid_iff _).mpr ⟨headD_mkCL hv_p1 _, validD_mkCL hv_p1 _, mkCL_fieldN_valid _ hv_n2_p2⟩
                                        have hn2p2_eq : n2_p2 = [(.L1, 2), (.L10, q)] ++ pushN1 1 N :=
                                          congrArg (fun x => pushN1 2 (pushN1 1 x)) hn1'_eq
                                        have hu_n2p2 : HalfUpdate specL N n2_p2 0 (2 * q + 6) false := by
                                          have hu := huN_prepend_pushN1 1 (by omega) [(.L1, 2), (.L10, q)] N hN_ne
                                          have hbl : guardedStackBitLen specL [(.L1, 2), (.L10, q)] + 1 = 2 * q + 6 := by
                                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                          rw [hn2p2_eq, ← hbl]; exact hu
                                        have hbl_n2p2 : guardedStackBitLen specL n2_p2 = 2 * q + 6 + guardedStackBitLen specL N := by
                                          rw [hn2p2_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
                                        refine finish_step_DN c_mode (mkCL (pushD1 1 ds4) n2_p2).mode D_in (mkCL (pushD1 1 ds4) n2_p2).R N (mkCL (pushD1 1 ds4) n2_p2).L (n_ones + 5) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht)
                                          (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
                                        · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL_pushD1 (pfx_in ++ [(.R0, 0), (.R1, 0), (.RW, 0)]) ds4 1 (by omega) n2_p2
                                          have hpfx4 : D_in = (pfx_in ++ [(.R0, 0), (.R1, 0), (.RW, 0)]) ++ ds4 := by rw [hpfx_eq]; simp [List.append_assoc]
                                          have hblp4 : guardedStackBitLen specR (pfx_in ++ [(.R0, 0), (.R1, 0), (.RW, 0)]) =
                                              guardedStackBitLen specR pfx_in + 6 := by
                                            rw [bitLen_append]; rfl
                                          rw [hblp4] at hrdD
                                          rw [← hpfx4] at huD; rw [mkCL_fieldN]
                                          refine jblu_DN c_mode (mkCL (pushD1 1 ds4) n2_p2).mode D_in _ N n2_p2 (n_ones + 5) (by omega)
                                            rdD wrD 0 (2 * q + 6) false false huD hu_n2p2
                                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                                        · rw [hc_eval, eval_mkCL_eta]; rw [encD_cons_D0, encD_cons_D1, encD_cons_DW] at hpre_steps ⊢
                                          simp only [evalStackCfg, encD_pushD1, n2_p2, n2, encN_pushN1, n1', encN_pushN10]
                                          have htail := tm_DL_odd_D0_0_D1_0_DW_0 (encGuardedHalf specR ds4) (encGuardedHalf specL n1)
                                          have htot := mstep_add hpre_steps htail
                                          rwa [show (1 + 2 * q) + 5 = n_ones + 5 by omega] at htot
                                    | d3' + 1 =>
                                        simp only at hs; cases Option.some.inj hs
                                        set n2_fin := pushN10 1 (pushN1 3 n2)
                                        have hv_n2fin : validN n2_fin = true := validN_pushN10 1 (validN_pushN1_of_tail 3 (by omega) (validNTail_of_validN hv_n2))
                                        have hv_out : validD (pushD1 2 (decDW d3' ds4)) = true := validD_pushD1 2 (validD_decDW_sub1 hvR3)
                                        have hv2 : evalOneSidedValid guardSpec ⟨.mAL, n2_fin, pushD1 2 (decDW d3' ds4)⟩ = true :=
                                          (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n2fin⟩
                                        have hn2fin_eq : n2_fin = [(.L10, 0), (.L1, 3), (.L10, q)] ++ pushN1 1 N :=
                                          congrArg (fun x => pushN10 1 (pushN1 3 (pushN1 1 x))) hn1'_eq
                                        have hu_n2fin : HalfUpdate specL N n2_fin 0 (2 * q + 9) false := by
                                          have hu := huN_prepend_pushN1 1 (by omega) [(.L10, 0), (.L1, 3), (.L10, q)] N hN_ne
                                          have hbl : guardedStackBitLen specL [(.L10, 0), (.L1, 3), (.L10, q)] + 1 = 2 * q + 9 := by
                                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                                          rw [hn2fin_eq, ← hbl]; exact hu
                                        have hbl_n2fin : guardedStackBitLen specL n2_fin = 2 * q + 9 + guardedStackBitLen specL N := by
                                          rw [hn2fin_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                                        have htm := tm_DL_odd_D0_0_D1_0_DW_ge1 (encGuardedHalf specR (decDW d3' ds4)) (encGuardedHalf specL n1)
                                        refine finish_step_DN c_mode .mAL D_in (pushD1 2 (decDW d3' ds4)) N n2_fin (n_ones + 9) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                                        · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_2_decDW_sub1 (pfx_in ++ [(.R0, 0), (.R1, 0)]) d3' ds4
                                          rw [hbl_pfx2] at hrdD
                                          rw [← hpfx_ds3] at huD
                                          refine jblu_DN c_mode .mAL D_in (pushD1 2 (decDW d3' ds4)) N n2_fin (n_ones + 9) (by omega)
                                            rdD wrD 0 (2 * q + 9) pD false huD hu_n2fin
                                            (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                            (fun hm => by rw [hc_tn] at hm; nomatch hm)
                                            (fun _ => Or.inr ⟨hc_tn, rfl, by
                                              have hbl_aft : guardedStackBitLen specR (pushD1 2 (decDW d3' ds4)) =
                                                  2 + guardedStackBitLen specR (decDW d3' ds4) := blD_pushD1 2 _
                                              have hbl_dr : guardedStackBitLen specR ((.R0, 0) :: (.R1, 0) :: (.RW, d3' + 1) :: ds4) =
                                                  10 + guardedStackBitLen specR (decDW d3' ds4) := by
                                                change 1 + (1 + guardedStackBitLen specR ((.RW, d3' + 1) :: ds4)) = _
                                                rw [blD_cons_decDW_sub1] ; omega
                                              change _ ≤ 0 + _ + _; omega⟩)
                                            (fun hf => nomatch hf)
                                        · rw [hc_eval]; rw [encD_cons_D0, encD_cons_D1, encD_cons_DW_succ] at hpre_steps ⊢
                                          have hd := gsDir_add (by omega) hpre_steps htm.2
                                          rwa [show (1 + 2 * q) + 9 = n_ones + 9 by omega] at hd
                                        · rw [hc_eval]; rw [encD_cons_D0, encD_cons_D1, encD_cons_DW_succ] at hpre_steps ⊢
                                          simp only [evalStackCfg, encD_pushD1, n2_fin, n2, encN_pushN10, encN_pushN1, n1']
                                          have htot := mstep_add hpre_steps htm.1
                                          rwa [show (1 + 2 * q) + 9 = n_ones + 9 by omega] at htot
  · have hpar0 : n_ones % 2 = 0 := by omega
    have hbeq : (n_ones % 2 == 1) = false := beq_false_of_ne (by omega)
    set q := n_ones / 2 - 1
    have hn_eq : n_ones = 2 * q + 2 := by omega
    set n1 := pushN10 q (pushN1 1 N)
    have hv_n1 : validN n1 = true := validN_pushN10 q (validN_pushN1_of_tail 1 (by omega) (validNTail_of_validN hvN))
    have hn1_ne : n1 ≠ [] := validN_ne_nil hv_n1
    have hu_n1 : HalfUpdate specL N n1 0 (2 * q + 1) false := by
      have hp10 : n1 = optN10Pfx q ++ pushN1 1 N := pushN10_pushN1_opt_eq q 1 (by omega) N hN_ne
      rw [hp10]
      have hu := huN_prepend_pushN1 1 (by omega) (optN10Pfx q) N hN_ne
      rwa [blN_optN10Pfx q] at hu
    have hbl_n1 : guardedStackBitLen specL n1 = 2 * q + 1 + guardedStackBitLen specL N := by
      rw [blN_pushN10, blN_pushN1, if_neg (fun h => hN_ne h.1)]; omega
    have hpre_even : ((encGuardedHalf specL N) {{2}}> (((([1] : List (Fin 2)) ^ n_ones) +> encGuardedHalf specR D_rest)))
        [target_tm]⊢^{2 * q + 2}
        ((((0 : Fin 2) >> encGuardedHalf specL n1)) {{2}}> (encGuardedHalf specR D_rest)) := by
      rw [hn_eq, pow1_even]
      have hs1 : step target_tm ((encGuardedHalf specL N) {{2}}> (((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> encGuardedHalf specR D_rest))))) =
          some ((((1 : Fin 2) >> encGuardedHalf specL N)) {{4}}> (((([1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> encGuardedHalf specR D_rest)))) :=
        step_headR (raw_C1 _ _)
      have hsw := sweep_DL_11 q ((1 : Fin 2) >> encGuardedHalf specR D_rest) ((1 : Fin 2) >> encGuardedHalf specL N)
      rw [show (([1, 0] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> encGuardedHalf specL N) =
        encGuardedHalf specL n1 from
        (Eq.trans (encN_pushN10 q (pushN1 1 N))
          (congrArg ((([1, 0] : List (Fin 2)) ^ q) +> ·) (encN_pushN1 1 N))).symm] at hsw
      have hs2 : step target_tm ((encGuardedHalf specL n1) {{4}}> (((1 : Fin 2) >> encGuardedHalf specR D_rest))) =
          some ((((0 : Fin 2) >> encGuardedHalf specL n1)) {{2}}> (encGuardedHalf specR D_rest)) :=
        step_headR (raw_E1 _ _)
      have hcomb := mstep_cons hs1 (mstep_add hsw (mstep_cons hs2 (mstep_0 _)))
      rwa [show 2 * q + (0 + 1) + 1 = 2 * q + 2 by omega] at hcomb
    obtain ⟨t_n, ht_n⟩ := encN_exists_cons_one n1 hn1_ne
    rw [ht_n] at hpre_even
    simp only [stepCLOnes, hbeq, Bool.false_eq_true, ↓reduceIte] at hs
    cases D_rest with
    | nil =>
        simp only at hs; cases Option.some.inj hs
        have hv2 : evalOneSidedValid guardSpec ⟨.mEL, n1, [(.R0, 0), (.R1, 0)]⟩ = true :=
          (evalValid_iff _).mpr ⟨rfl, rfl, hv_n1⟩
        have htm := tm_CL_even_empty t_n
        refine finish_step_DN c_mode .mEL D_in [(.R0, 0), (.R1, 0)] N n1 (n_ones + 4) hv2 ?_
          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
        · have huD : HalfUpdate specR D_in [(.R0, 0), (.R1, 0)] (guardedStackBitLen specR pfx_in) 2 false := by
            rw [hpfx_eq]
            exact Or.inl ⟨pfx_in, [(.R0, 0), (.R1, 0)], [], rfl, rfl, rfl, by decide, rfl⟩
          refine jblu_DN c_mode .mEL D_in [(.R0, 0), (.R1, 0)] N n1 (n_ones + 4) (by omega)
            (guardedStackBitLen specR pfx_in) 2 0 (2 * q + 1) false false huD
            hu_n1 (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
            (fun hm => by rw [hc_tn] at hm; nomatch hm)
            (fun hf => nomatch hf) (fun hf => nomatch hf)
        · rw [hc_eval]; rw [encD_nil] at hpre_even ⊢
          have hd := gsDir_add (by omega) hpre_even htm.2
          rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at hd
        · rw [hc_eval]; rw [encD_nil] at hpre_even ⊢
          simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_nil, ht_n]
          have htot := mstep_add hpre_even htm.1
          rw [show (2 * q + 2) + 4 = n_ones + 4 by omega] at htot
          exact htot
    | cons f ds2 =>
        rcases f with ⟨t, d⟩
        cases t with
        | R1 => simp only at hs; nomatch hs
        | RW =>
            simp only at hs; cases Option.some.inj hs
            have hv_p1 : validD (pushD1 1 (decDW d ds2)) = true := validD_pushD1 1 (validD_decDW d hvR)
            obtain ⟨a1, r1, h1⟩ := headD1_pushD1 1 (decDW d ds2) (by omega)
            have hv_out : validD ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d ds2)) = true := by
              rw [h1] at hv_p1 ⊢; exact hv_p1
            have hv2 : evalOneSidedValid guardSpec
                ⟨.mEL, n1, (.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d ds2)⟩ = true :=
              (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n1⟩
            have htm := tm_CL_even_DW (encGuardedHalf specR (decDW d ds2)) t_n
            refine finish_step_DN c_mode .mEL D_in ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d ds2)) N n1 (n_ones + 4) hv2 ?_
              (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
            · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_mCL_even_DW pfx_in d ds2
              rw [← hpfx_eq] at huD
              refine jblu_DN c_mode .mEL D_in _ N n1 (n_ones + 4) (by omega)
                rdD wrD 0 (2 * q + 1) pD false huD hu_n1
                (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                (fun hm => by rw [hc_tn] at hm; nomatch hm)
                (fun _ => Or.inr ⟨hc_tn, rfl, by
                  have hbl_aft : guardedStackBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d ds2)) =
                      5 + guardedStackBitLen specR (decDW d ds2) := by
                    change 1 + (1 + (2 + guardedStackBitLen specR (pushD1 1 (decDW d ds2)))) = _
                    rw [blD_pushD1] ; omega
                  have hbl_dr : guardedStackBitLen specR ((.RW, d) :: ds2) =
                      4 + guardedStackBitLen specR (decDW d ds2) :=
                    blD_cons_decDW d ds2
                  change _ ≤ 0 + _ + _; omega⟩)
                (fun hf => nomatch hf)
            · rw [hc_eval]; rw [encD_cons_DW_dec] at hpre_even ⊢
              have hd := gsDir_add (by omega) hpre_even htm.2
              rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at hd
            · rw [hc_eval, encD_cons_DW_dec]
              simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_pushD1, ht_n]
              rw [encD_cons_DW_dec] at hpre_even
              have htot := mstep_add hpre_even htm.1
              rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at htot
        | R0 =>
            match d with
            | 0 =>
                simp only at hs; cases Option.some.inj hs
                have hv_ds2 : validD ds2 = true := validD_tail hvR
                have hv_out : validD (pushD0 1 (pushD1 1 ds2)) = true := validD_pushD0 1 (validD_pushD1 1 hv_ds2)
                have hv2 : evalOneSidedValid guardSpec ⟨.mEL, n1, pushD0 1 (pushD1 1 ds2)⟩ = true :=
                  (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n1⟩
                have htm := tm_CL_even_D0_0 (encGuardedHalf specR ds2) t_n
                refine finish_step_DN c_mode .mEL D_in (pushD0 1 (pushD1 1 ds2)) N n1 (n_ones + 4) hv2 ?_
                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                · have ⟨hu_d, _⟩ := huD_pushD0_le2_pushD1 1 1 (Or.inl rfl) (by omega) ds2
                  have huD := hu_prepend specR (pfx_in ++ [(.R0, 0)]) hu_d
                  have hpfx2 : D_in = (pfx_in ++ [(.R0, 0)]) ++ ds2 := by rw [hpfx_eq]; simp [List.append_assoc]
                  have hblp : guardedStackBitLen specR (pfx_in ++ [(.R0, 0)]) = guardedStackBitLen specR pfx_in + 1 := by
                    rw [bitLen_append]; rfl
                  rw [← hpfx2, hblp] at huD
                  refine jblu_DN c_mode .mEL D_in (pushD0 1 (pushD1 1 ds2)) N n1 (n_ones + 4) (by omega)
                    (guardedStackBitLen specR pfx_in + 1) 2 0 (2 * q + 1) false false huD hu_n1
                    (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                    (fun hm => by rw [hc_tn] at hm; nomatch hm)
                    (fun hf => nomatch hf) (fun hf => nomatch hf)
                · rw [hc_eval]; rw [encD_cons_D0] at hpre_even ⊢
                  have hd := gsDir_add (by omega) hpre_even htm.2
                  rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at hd
                · rw [hc_eval, encD_cons_D0]
                  simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inl rfl) (by omega : 1 ≤ 1) hv_ds2, ht_n]
                  rw [encD_cons_D0] at hpre_even
                  have htot := mstep_add hpre_even htm.1
                  rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at htot
            | d' + 1 =>
                simp only at hs; cases Option.some.inj hs
                have hv_dec : validD ((.R0, d') :: ds2) = true := validD_decD0_dec hvR
                have hv2 : evalOneSidedValid guardSpec
                    ⟨.mEL, n1, (.R0, 0) :: (.R1, 0) :: (.R0, d') :: ds2⟩ = true :=
                  (evalValid_iff _).mpr ⟨rfl, hv_dec, hv_n1⟩
                have htm := tm_CL_even_D0_ge1 ((([0] : List (Fin 2)) ^ d') +> encGuardedHalf specR ds2) t_n
                refine finish_step_DN c_mode .mEL D_in ((.R0, 0) :: (.R1, 0) :: (.R0, d') :: ds2) N n1 (n_ones + 4) hv2 ?_
                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                · have huD : HalfUpdate specR D_in ((.R0, 0) :: (.R1, 0) :: (.R0, d') :: ds2)
                      (guardedStackBitLen specR pfx_in + 1) 2 (decide (2 ≤ d' + 1)) := by
                    rw [hpfx_eq]
                    refine Or.inr ⟨pfx_in, [(.R0, 0), (.R1, 0)], .R0, d' + 1, d', ds2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                    · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                  refine jblu_DN c_mode .mEL D_in _ N n1 (n_ones + 4) (by omega)
                    (guardedStackBitLen specR pfx_in + 1) 2 0 (2 * q + 1) (decide (2 ≤ d' + 1)) false huD hu_n1
                    (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                    (fun hm => by rw [hc_tn] at hm; nomatch hm)
                    (fun _ => Or.inr ⟨hc_tn, rfl, by
                      have hbl_aft : guardedStackBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, d') :: ds2) =
                          2 + guardedStackBitLen specR ((.R0, d') :: ds2) := by
                        change 1 + (1 + guardedStackBitLen specR ((.R0, d') :: ds2)) = _ ; omega
                      have hbl_dr : guardedStackBitLen specR ((.R0, d' + 1) :: ds2) =
                          1 + guardedStackBitLen specR ((.R0, d') :: ds2) := by
                        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0] ; omega
                      change _ ≤ 0 + _ + _; omega⟩)
                    (fun hf => nomatch hf)
                · have hdec0 : decD0 (d' + 1) ds2 = (.R0, d') :: ds2 := rfl
                  rw [hc_eval]; rw [encD_cons_D0_dec, hdec0, encD_cons_D0] at hpre_even ⊢
                  have hd := gsDir_add (by omega) hpre_even htm.2
                  rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at hd
                · have hdec0 : decD0 (d' + 1) ds2 = (.R0, d') :: ds2 := rfl
                  rw [hc_eval, encD_cons_D0_dec, hdec0, encD_cons_D0]
                  simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, ht_n]
                  rw [encD_cons_D0_dec, hdec0, encD_cons_D0] at hpre_even
                  have htot := mstep_add hpre_even htm.1
                  rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at htot

private lemma step_sound_mAR_N10_ge2_fallback (dn' : ℕ) (D : List (TokR × ℕ)) (ns : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN ((.L10, dn' + 2) :: ns) = true)
    (hs : some ⟨.mFR, pushN1 1 (decN10 (dn' + 1) ns), pushD0 2 (pushD1 1 D)⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mAL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mAL) ((.L10, dn' + 2) :: ns)) (gsEffCushionLen specR (modePfxR .mAL) (D))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        ((.L10, dn' + 2) :: ns) s'.L (D) s'.R n ∧
      (modeIsRight .mAL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAL, (.L10, dn' + 2) :: ns, D⟩) n Dir.left) ∧
      (modeIsRight .mAL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAL, (.L10, dn' + 2) :: ns, D⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mAL, (.L10, dn' + 2) :: ns, D⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases Option.some.inj hs
  have hv_d' := validD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ 1) hvD
  have hv_n' := validN_pushN1_of_tail 1 (by omega) (validN_decN10_succ (dn' + 1) hvN)
  have hv2 : evalOneSidedValid guardSpec ⟨.mFR, pushN1 1 (decN10 (dn' + 1) ns), pushD0 2 (pushD1 1 D)⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
  have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 2 1 (Or.inr rfl) (by omega) D
  have ⟨huN, hblN⟩ := huN_N10_ge2_fallback dn' ns
  have htm := tm_mAR_10_10 (encGuardedHalf specR D) ((([1, 0] : List (Fin 2)) ^ (dn' + 1)) +> encGuardedHalf specL ns)
  refine finish_step_DN .mAL .mFR D (pushD0 2 (pushD1 1 D)) ((.L10, dn' + 2) :: ns) (pushN1 1 (decN10 (dn' + 1) ns)) 6 hv2 ?_
    (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
  · refine jblu_DN .mAL .mFR _ _ _ _ 6 (by omega) 0 3 4 1 false true huD huN
      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
      (fun hf => nomatch hf) (fun _ => Or.inr ⟨rfl, rfl, by dsimp [cushionD]; omega⟩)
  · simp only [evalStackCfg, encN_cons_N10, show dn' + 2 + 1 = 2 + (dn' + 1) by omega,
      list_pow_add ([1, 0] : List (Fin 2)) 2 (dn' + 1), append_assoc_lb]
    exact htm.2
  · simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ 1) hvD, encN_cons_N10, encN_pushN1]
    have heq_n : (([1, 0] : List (Fin 2)) ^ (dn' + 2 + 1)) +> encGuardedHalf specL ns =
        (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
          ((([1, 0] : List (Fin 2)) ^ (dn' + 1)) +> encGuardedHalf specL ns) := by
      rw [show dn' + 2 + 1 = 2 + (dn' + 1) by omega, list_pow_add ([1, 0] : List (Fin 2)) 2 (dn' + 1), append_assoc_lb]; rfl
    have heq_n2 : (([1] : List (Fin 2)) ^ 1) +> encGuardedHalf specL (decN10 (dn' + 1) ns) =
        (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (dn' + 1)) +> encGuardedHalf specL ns) := by
      change (1 : Fin 2) >> encGuardedHalf specL (decN10 (dn' + 1) ns) = _
      cases dn' with
      | zero => simp [decN10, encN_cons_N10]
      | succ d'' => simp [decN10, encN_cons_N10]
    rw [heq_n, heq_n2]; exact htm.1

private lemma step_sound_mAR (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mAL, N, D⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mAL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mAL) (N)) (gsEffCushionLen specR (modePfxR .mAL) (D))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (N) s'.L (D) s'.R n ∧
      (modeIsRight .mAL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAL, N, D⟩) n Dir.left) ∧
      (modeIsRight .mAL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAL, N, D⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mAL, N, D⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases N with
  | nil => nomatch hvN
  | cons fN ns =>
      rcases fN with ⟨tN, dn⟩
      cases tN with
      | L1 =>
          obtain ⟨e, ns2, rfl⟩ := validN_cons_N1_head hvN
          have hv_n10 : validN ((.L10, e) :: ns2) = true := validN_tail_cons hvN
          cases e with
          | zero =>
              cases ns2 with
              | nil =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  set ds_out := pushD1 (dn + 3) D
                  have hv_out : validD ds_out = true := validD_pushD1 (dn + 3) hvD
                  have hv2 : evalOneSidedValid guardSpec (mkCL ds_out [(.L10, 0)]) = true :=
                    (evalValid_iff _).mpr ⟨headD_mkCL hv_out _, validD_mkCL hv_out _, mkCL_fieldN_valid _ rfl⟩
                  have hsw := sweep_AR_1 (dn + 1) (encGuardedHalf specR D) (encGuardedHalf specL [(.L10, 0)])
                  have htm := tm_mAR_10_empty ((([1] : List (Fin 2)) ^ (dn + 1)) +> encGuardedHalf specR D)
                  refine finish_step_DN .mAL (mkCL ds_out [(.L10, 0)]).mode D (mkCL ds_out [(.L10, 0)]).R
                    [(.L1, dn), (.L10, 0)] (mkCL ds_out [(.L10, 0)]).L (dn + 4) hv2 ?_
                    (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                  · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL_pushD1 [] D (dn + 3) (by omega) [(.L10, 0)]
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
                    have huN : HalfUpdate specL [(.L1, dn), (.L10, 0)] [(.L10, 0)] (dn + 1) 0 false := by
                      refine Or.inl ⟨[(.L1, dn)], [], [(.L10, 0)], rfl, rfl, ?_, rfl, rfl⟩
                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                    rw [mkCL_fieldN]
                    refine jblu_DN .mAL (mkCL ds_out [(.L10, 0)]).mode D _ _ [(.L10, 0)] (dn + 4) (by omega)
                      rdD wrD (dn + 1) 0 false false huD huN (by omega) (by omega)
                      (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun hm => by rw [towardN_mkCL] at hm; nomatch hm)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encN_cons_N1]
                    have hd := gsDir_add (by omega) hsw htm.2
                    rwa [encN_cons_N10, encN_nil] at hd
                  · rw [eval_mkCL_eta]; simp only [evalStackCfg, ds_out, encD_pushD1, encN_cons_N1, encN_single_N10_0]
                    have htot := mstep_add hsw htm.1
                    rw [show dn + 3 = 2 + (dn + 1) by omega, list_pow_add ([1] : List (Fin 2)) 2 (dn + 1), append_assoc_lb]
                    rwa [encN_single_N10_0] at htot
              | cons f3 ns3 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv_tail3 : validN (f3 :: ns3) = true := validN_tail_cons hv_n10
                  have hv_d' := validD_pushD0_le2_pushD1 (Or.inl rfl) (by omega : 1 ≤ dn + 2) hvD
                  have hv2 : evalOneSidedValid guardSpec ⟨.mEL, f3 :: ns3, pushD0 1 (pushD1 (dn + 2) D)⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hv_d', hv_tail3⟩
                  have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 1 (dn + 2) (Or.inl rfl) (by omega) D
                  have huN : HalfUpdate specL ((.L1, dn) :: (.L10, 0) :: f3 :: ns3) (f3 :: ns3) (dn + 3) 0 false := by
                    refine Or.inl ⟨[(.L1, dn), (.L10, 0)], [], f3 :: ns3, rfl, rfl, ?_, rfl, rfl⟩
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                  obtain ⟨t_f, ht_f⟩ := encN_exists_cons_one (f3 :: ns3) (List.cons_ne_nil _ _)
                  have hsw := sweep_AR_1 (dn + 1) (encGuardedHalf specR D) (encGuardedHalf specL ((.L10, 0) :: f3 :: ns3))
                  have htm := tm_mAR_10_cons ((([1] : List (Fin 2)) ^ (dn + 1)) +> encGuardedHalf specR D) t_f
                  refine finish_step_DN .mAL .mEL D (pushD0 1 (pushD1 (dn + 2) D))
                    ((.L1, dn) :: (.L10, 0) :: f3 :: ns3) (f3 :: ns3) (dn + 5) hv2 ?_
                    (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                  · rw [show 1 + (dn + 2) = dn + 3 by omega] at huD
                    refine jblu_DN .mAL .mEL _ _ _ _ (dn + 5) (by omega) 0 (dn + 3) (dn + 3) 0 false false huD huN
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by dsimp [cushionD]; omega), rfl⟩) (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inl rfl) (by omega : 1 ≤ dn + 2) hvD, encN_cons_N1]
                    rw [encN_cons_N10, ht_f] at hsw ⊢
                    have htot := mstep_add hsw htm
                    rw [show dn + 2 = 1 + (dn + 1) by omega, list_pow_add ([1] : List (Fin 2)) 1 (dn + 1), append_assoc_lb]
                    rwa [show dn + 1 + 4 = dn + 5 by omega] at htot
          | succ e' =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' := validD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ dn + 2) hvD
              have hv_n' := validN_pushN1_of_tail 1 (by omega) (validN_decN10_succ e' hv_n10)
              have hv2 : evalOneSidedValid guardSpec ⟨.mFR, pushN1 1 (decN10 e' ns2), pushD0 2 (pushD1 (dn + 2) D)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 2 (dn + 2) (Or.inr rfl) (by omega) D
              have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN_eq⟩ := huN_N1_N10_succ_tail [(.L1, dn)] e' ns2
              have hbl_pfx : guardedStackBitLen specL [(.L1, dn)] = dn + 1 := blN_N1 dn
              rw [hbl_pfx] at hrdN hpN_eq
              rw [List.singleton_append] at huN hpN_eq
              have hsw := sweep_AR_1 (dn + 1) (encGuardedHalf specR D) (encGuardedHalf specL ((.L10, e' + 1) :: ns2))
              have htm := tm_mAR_10_10 ((([1] : List (Fin 2)) ^ (dn + 1)) +> encGuardedHalf specR D)
                ((([1, 0] : List (Fin 2)) ^ e') +> encGuardedHalf specL ns2)
              refine finish_step_DN .mAL .mFR D (pushD0 2 (pushD1 (dn + 2) D))
                ((.L1, dn) :: (.L10, e' + 1) :: ns2) (pushN1 1 (decN10 e' ns2)) (dn + 7) hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · rw [show 2 + (dn + 2) = dn + 4 by omega] at huD
                refine jblu_DN .mAL .mFR _ _ _ _ (dn + 7) (by omega) 0 (dn + 4) rdN wrN false pN huD huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun hf => nomatch hf) (fun hp => Or.inr ⟨rfl, rfl, by have := hpN_eq hp; dsimp [cushionD]; omega⟩)
              · simp only [evalStackCfg, encN_cons_N1]
                rw [encN_cons_N10, show e' + 1 + 1 = 2 + e' by omega, list_pow_add ([1, 0] : List (Fin 2)) 2 e', append_assoc_lb] at hsw ⊢
                have hd := gsDir_add (by omega) hsw htm.2
                rwa [show dn + 1 + 6 = dn + 7 by omega] at hd
              · simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ dn + 2) hvD, encN_cons_N1, encN_pushN1]
                rw [encN_cons_N10, show e' + 1 + 1 = 2 + e' by omega, list_pow_add ([1, 0] : List (Fin 2)) 2 e', append_assoc_lb] at hsw ⊢
                have heq_n2 : (([1] : List (Fin 2)) ^ 1) +> encGuardedHalf specL (decN10 e' ns2) =
                    (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ e') +> encGuardedHalf specL ns2) := by
                  change (1 : Fin 2) >> encGuardedHalf specL (decN10 e' ns2) = _
                  cases e' with
                  | zero => simp [decN10, list_pow_zero]
                  | succ e'' => simp [decN10, encN_cons_N10]
                have htot := mstep_add hsw htm.1
                rw [heq_n2, show dn + 2 = 1 + (dn + 1) by omega, list_pow_add ([1] : List (Fin 2)) 1 (dn + 1), append_assoc_lb]
                rwa [show dn + 1 + 6 = dn + 7 by omega] at htot
      | L10 =>
          match dn with
          | 0 =>
              cases ns with
              | nil =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  set ds_out := pushD1 2 D
                  have hv_out : validD ds_out = true := validD_pushD1 2 hvD
                  have hv2 : evalOneSidedValid guardSpec (mkCL ds_out [(.L10, 0)]) = true :=
                    (evalValid_iff _).mpr ⟨headD_mkCL hv_out _, validD_mkCL hv_out _, mkCL_fieldN_valid _ rfl⟩
                  have htm := tm_mAR_10_empty (encGuardedHalf specR D)
                  refine finish_step_DN .mAL (mkCL ds_out [(.L10, 0)]).mode D (mkCL ds_out [(.L10, 0)]).R
                    [(.L10, 0)] (mkCL ds_out [(.L10, 0)]).L 3 hv2 ?_
                    (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                  · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL_pushD1 [] D 2 (by omega) [(.L10, 0)]
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
                    rw [mkCL_fieldN]
                    refine jblu_DN .mAL (mkCL ds_out [(.L10, 0)]).mode D _ [(.L10, 0)] [(.L10, 0)] 3 (by omega)
                      rdD wrD 0 0 false false huD (hu_id specL _) (by omega) (by omega)
                      (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => by rw [towardN_mkCL] at hm; nomatch hm)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encN_cons_N10, encN_nil]; exact htm.2
                  · rw [eval_mkCL_eta]; simp only [evalStackCfg, ds_out, encD_pushD1, encN_single_N10_0]
                    have h1 := htm.1; rwa [zero_cons_default] at h1
              | cons f2 ns2 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv_tail2 : validN (f2 :: ns2) = true := validN_tail_cons hvN
                  have hv_d' := validD_pushD0_le2_pushD1 (Or.inl rfl) (by omega : 1 ≤ 1) hvD
                  have hv2 : evalOneSidedValid guardSpec ⟨.mEL, f2 :: ns2, pushD0 1 (pushD1 1 D)⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hv_d', hv_tail2⟩
                  have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 1 1 (Or.inl rfl) (by omega) D
                  have huN : HalfUpdate specL ((.L10, 0) :: f2 :: ns2) (f2 :: ns2) 2 0 false := by
                    refine Or.inl ⟨[(.L10, 0)], [], f2 :: ns2, rfl, rfl, ?_, rfl, rfl⟩
                    decide
                  obtain ⟨t_f, ht_f⟩ := encN_exists_cons_one (f2 :: ns2) (List.cons_ne_nil _ _)
                  have htm := tm_mAR_10_cons (encGuardedHalf specR D) t_f
                  refine finish_step_DN .mAL .mEL D (pushD0 1 (pushD1 1 D))
                    ((.L10, 0) :: f2 :: ns2) (f2 :: ns2) 4 hv2 ?_
                    (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                  · refine jblu_DN .mAL .mEL _ _ _ _ 4 (by omega) 0 2 2 0 false false huD huN
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by dsimp [cushionD]; omega), rfl⟩) (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inl rfl) (by omega : 1 ≤ 1) hvD, encN_cons_N10, ht_f]
                    exact htm
          | 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' := validD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ 1) hvD
              have hv_n' := validN_pushN1_of_tail 1 (by omega) (validNTail_of_tail hvN)
              have hv2 : evalOneSidedValid guardSpec ⟨.mFR, pushN1 1 ns, pushD0 2 (pushD1 1 D)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 2 1 (Or.inr rfl) (by omega) D
              have ⟨rdN, wrN, huN, hrdN, hwrN⟩ := huN_N10_1_pushN1_1 ns
              have htm := tm_mAR_10_10 (encGuardedHalf specR D) (encGuardedHalf specL ns)
              refine finish_step_DN .mAL .mFR D (pushD0 2 (pushD1 1 D))
                ((.L10, 1) :: ns) (pushN1 1 ns) 6 hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mAL .mFR _ _ _ _ 6 (by omega) 0 3 rdN wrN false false huD huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encN_cons_N10]; exact htm.2
              · simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ 1) hvD, encN_cons_N10, encN_pushN1]
                exact htm.1
          | dn' + 2 =>
              cases ns with
              | nil => exact step_sound_mAR_N10_ge2_fallback dn' D [] s' hvD hvN hs
              | cons f_n r_n =>
                  have hv_tail_n : validN (f_n :: r_n) = true := validN_tail_cons hvN
                  cases D with
                  | nil => exact step_sound_mAR_N10_ge2_fallback dn' [] (f_n :: r_n) s' hvD hvN hs
                  | cons f_d restD =>
                      rcases f_d with ⟨t_d, dd⟩
                      cases t_d with
                      | R0 => exact step_sound_mAR_N10_ge2_fallback dn' ((.R0, dd) :: restD) (f_n :: r_n) s' hvD hvN hs
                      | RW => exact step_sound_mAR_N10_ge2_fallback dn' ((.RW, dd) :: restD) (f_n :: r_n) s' hvD hvN hs
                      | R1 =>
                          cases dd with
                          | succ dd' => exact step_sound_mAR_N10_ge2_fallback dn' ((.R1, dd' + 1) :: restD) (f_n :: r_n) s' hvD hvN hs
                          | zero =>
                              set k := dn' / 2 + 1
                              have hk : 1 ≤ k := by omega
                              change (match consumeZeros (4 * k - 3) restD with
                                | some rem_tail =>
                                    if ((dn' + 3) % 2 == 1) = true then
                                      some ⟨.mAL, f_n :: r_n, mkDAsweepOdd k rem_tail⟩
                                    else
                                      some ⟨.mEL, f_n :: r_n, mkDAsweepEven k rem_tail⟩
                                | none =>
                                    some ⟨.mFR, pushN1 1 (decN10 (dn' + 1) (f_n :: r_n)), pushD0 2 (pushD1 1 ((.R1, 0) :: restD))⟩) = some s' at hs
                              cases hcons : consumeZeros (4 * k - 3) restD with
                              | none =>
                                  rw [hcons] at hs
                                  exact step_sound_mAR_N10_ge2_fallback dn' ((.R1, 0) :: restD) (f_n :: r_n) s' hvD hvN hs
                              | some rem_tail =>
                                  rw [hcons] at hs
                                  dsimp only at hs
                                  have hv_rem_and_enc := consumeZeros_spec (4 * k - 3) (validD_tail hvD) hcons
                                  have hv_rem : validD rem_tail = true := hv_rem_and_enc.1
                                  have henc_cz : encGuardedHalf specR restD =
                                      (([0] : List (Fin 2)) ^ (4 * k - 3)) +> encGuardedHalf specR rem_tail := hv_rem_and_enc.2
                                  have hbl_cz := blD_consumeZeros_le (4 * k - 3) hcons
                                  have hlb := asweep_bounds k hk
                                  obtain ⟨t_n, ht_n⟩ := encN_exists_cons_one (f_n :: r_n) (List.cons_ne_nil _ _)
                                  have huN : HalfUpdate specL ((.L10, dn' + 2) :: f_n :: r_n) (f_n :: r_n) (2 * (dn' + 3)) 0 false := by
                                    refine Or.inl ⟨[(.L10, dn' + 2)], [], f_n :: r_n, rfl, rfl, ?_, rfl, rfl⟩
                                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                                  by_cases hpar : (dn' + 3) % 2 = 1
                                  · have hbeq : ((dn' + 3) % 2 == 1) = true := beq_iff_eq.mpr hpar
                                    rw [if_pos hbeq] at hs; cases Option.some.inj hs
                                    have hdn_eq : dn' + 3 = 2 * k + 1 := by omega
                                    have ⟨hn_pos, hbd_odd⟩ := asweep_odd_arith k hk
                                    have hv2 : evalOneSidedValid guardSpec ⟨.mAL, f_n :: r_n, mkDAsweepOdd k rem_tail⟩ = true :=
                                      (evalValid_iff _).mpr ⟨rfl, validD_mkDAsweepOdd k hv_rem, hv_tail_n⟩
                                    have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_gt⟩ := huD_asweep_odd k hk hvD hcons
                                    have hbl_ge : guardedStackBitLen specR ((.R1, 0) :: restD) ≤ guardedStackBitLen specR (mkDAsweepOdd k rem_tail) := by
                                      rw [blD_mkDAsweepOdd k rem_tail hv_rem]
                                      change guardedFrameBitLen specR (.R1, 0) + guardedStackBitLen specR restD ≤ _
                                      rw [blD_D1] ; omega
                                    refine finish_step_DN .mAL .mAL ((.R1, 0) :: restD) (mkDAsweepOdd k rem_tail)
                                      ((.L10, dn' + 2) :: f_n :: r_n) (f_n :: r_n) (34 * 2 ^ k - 4 * k - 38) hv2 ?_
                                      (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                                    · refine jblu_DN .mAL .mAL _ _ _ _ (34 * 2 ^ k - 4 * k - 38) hn_pos
                                        rdD wrD (2 * (dn' + 3)) 0 pD false huD huN (by omega) (by omega)
                                        (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                        (fun _ => ⟨Or.inr (by change 0 + _ ≤ 0 + _; omega), rfl⟩)
                                        (fun hp => Or.inl (by have := hpD_gt hp; change 0 + _ < 0 + _; omega))
                                        (fun hf => nomatch hf)
                                    · simp only [evalStackCfg, encD_cons_D1, encN_cons_N10, hdn_eq, ht_n, henc_cz, encD_mkDAsweepOdd k hv_rem]
                                      have hsw := sweep_AR_10_odd k hk (encGuardedHalf specR rem_tail) t_n
                                      rw [append_assoc_lb, append_assoc_lb] at hsw
                                      exact hsw
                                  · have hbeq : ((dn' + 3) % 2 == 1) = false := beq_false_of_ne hpar
                                    rw [if_neg (by rw [hbeq]; decide)] at hs; cases Option.some.inj hs
                                    have hdn_eq : dn' + 3 = 2 * k + 2 := by omega
                                    have ⟨hn_pos, hbd_even⟩ := asweep_even_arith k hk
                                    have hv2 : evalOneSidedValid guardSpec ⟨.mEL, f_n :: r_n, mkDAsweepEven k rem_tail⟩ = true :=
                                      (evalValid_iff _).mpr ⟨rfl, validD_mkDAsweepEven k hv_rem, hv_tail_n⟩
                                    have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_gt⟩ := huD_asweep_even k hk hvD hcons
                                    have hbl_ge : guardedStackBitLen specR ((.R1, 0) :: restD) ≤ guardedStackBitLen specR (mkDAsweepEven k rem_tail) := by
                                      rw [blD_mkDAsweepEven k rem_tail hv_rem]
                                      change guardedFrameBitLen specR (.R1, 0) + guardedStackBitLen specR restD ≤ _
                                      rw [blD_D1] ; omega
                                    refine finish_step_DN .mAL .mEL ((.R1, 0) :: restD) (mkDAsweepEven k rem_tail)
                                      ((.L10, dn' + 2) :: f_n :: r_n) (f_n :: r_n) (34 * 2 ^ k - 4 * k - 34) hv2 ?_
                                      (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                                    · refine jblu_DN .mAL .mEL _ _ _ _ (34 * 2 ^ k - 4 * k - 34) hn_pos
                                        rdD wrD (2 * (dn' + 3)) 0 pD false huD huN (by omega) (by omega)
                                        (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                        (fun _ => ⟨Or.inr (by change 0 + _ ≤ 0 + _; omega), rfl⟩)
                                        (fun hp => Or.inl (by have := hpD_gt hp; change 0 + _ < 0 + _; omega))
                                        (fun hf => nomatch hf)
                                    · simp only [evalStackCfg, encD_cons_D1, encN_cons_N10, hdn_eq, ht_n, henc_cz, encD_mkDAsweepEven k hv_rem]
                                      have hsw := sweep_AR_10_even k hk (encGuardedHalf specR rem_tail) t_n
                                      rw [append_assoc_lb, append_assoc_lb] at hsw
                                      exact hsw

private lemma step_sound_mER (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mEL, N, D⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mEL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mEL) (N)) (gsEffCushionLen specR (modePfxR .mEL) (D))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (N) s'.L (D) s'.R n ∧
      (modeIsRight .mEL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, N, D⟩) n Dir.left) ∧
      (modeIsRight .mEL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mEL, N, D⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mEL, N, D⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases N with
  | nil => nomatch hvN
  | cons fN ns =>
      rcases fN with ⟨tN, dn⟩
      cases tN with
      | L1 =>
          obtain ⟨e, ns2, rfl⟩ := validN_cons_N1_head hvN
          have hv_tail : validN ((.L10, e) :: ns2) = true := validN_tail_cons hvN
          cases D with
          | nil =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv2 : evalOneSidedValid guardSpec ⟨.mEL, (.L10, e) :: ns2, []⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, rfl, hv_tail⟩
              have huN : HalfUpdate specL ((.L1, dn) :: (.L10, e) :: ns2) ((.L10, e) :: ns2) (dn + 1) 0 false := by
                refine Or.inl ⟨[(.L1, dn)], [], (.L10, e) :: ns2, rfl, rfl, ?_, rfl, rfl⟩
                dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
              refine finish_step_DN .mEL .mEL [] [] ((.L1, dn) :: (.L10, e) :: ns2) ((.L10, e) :: ns2) (dn + 1) hv2 ?_
                (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mEL .mEL [] [] _ _ (dn + 1) (by omega) 0 0 (dn + 1) 0 false false (hu_id specR []) huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inl rfl, rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_nil, encN_cons_N1]
                have hsw := sweep_ER_1 (dn + 1) default (encGuardedHalf specL ((.L10, e) :: ns2))
                rwa [pow_0_add_default] at hsw
          | cons fD restD =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' : validD (pushD0 (dn + 2) (fD :: restD)) = true := validD_pushD0 (dn + 2) hvD
              have hv_n' : validN (pushN1 1 (decN10 e ns2)) = true := validN_pushN1_of_tail 1 (by omega) (validN_decN10 e hv_tail)
              have hv2 : evalOneSidedValid guardSpec ⟨.mFR, pushN1 1 (decN10 e ns2), pushD0 (dn + 2) (fD :: restD)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_gt⟩ := huD_pushD0 (dn + 2) hvD
              have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN_eq⟩ := huN_N1_N10_tail [(.L1, dn)] e ns2
              have hbl_pfx : guardedStackBitLen specL [(.L1, dn)] = dn + 1 := blN_N1 dn
              rw [hbl_pfx] at hrdN hpN_eq
              rw [List.singleton_append] at huN hpN_eq
              have hsw := sweep_ER_1 (dn + 1) (encGuardedHalf specR (fD :: restD)) (encGuardedHalf specL ((.L10, e) :: ns2))
              have htm := tm_mER_N1_tail ((([0] : List (Fin 2)) ^ (dn + 1)) +> encGuardedHalf specR (fD :: restD))
                ((([1, 0] : List (Fin 2)) ^ e) +> encGuardedHalf specL ns2)
              refine finish_step_DN .mEL .mFR (fD :: restD) (pushD0 (dn + 2) (fD :: restD))
                ((.L1, dn) :: (.L10, e) :: ns2) (pushN1 1 (decN10 e ns2)) (dn + 3) hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mEL .mFR _ _ _ _ (dn + 3) (by omega) rdD wrD rdN wrN pD pN huD huN
                  (by omega) (by omega)
                  (fun ⟨⟨hp, hnot⟩, _⟩ => by have := (hpD_gt hp).2; dsimp [cushionD] at hnot; omega)
                  (fun hm => nomatch hm)
                  (fun hp => Or.inl (by have := (hpD_gt hp).2; change 0 + _ < 0 + _; omega))
                  (fun hp => Or.inr ⟨rfl, rfl, by
                    have hblD' := blD_pushD0_cons (dn + 2) hvD
                    have hblN' := hpN_eq hp
                    change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              · simp only [evalStackCfg, encN_cons_N1]; rw [encN_cons_N10] at hsw ⊢
                have hd := gsDir_add (by omega) hsw htm.2
                rwa [show dn + 1 + 2 = dn + 3 by omega] at hd
              · simp only [evalStackCfg, encD_pushD0 (dn + 2) hvD, encN_cons_N1, encN_pushN1]
                rw [encN_cons_N10] at hsw ⊢
                have heq_n2 : (([1] : List (Fin 2)) ^ 1) +> encGuardedHalf specL (decN10 e ns2) =
                    (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ e) +> encGuardedHalf specL ns2) := by
                  change (1 : Fin 2) >> encGuardedHalf specL (decN10 e ns2) = _
                  cases e with | zero => simp [decN10, list_pow_zero] | succ _ => simp [decN10, encN_cons_N10]
                have htot := mstep_add hsw htm.1
                rw [heq_n2, show dn + 2 = 1 + (dn + 1) by omega, list_pow_add ([0] : List (Fin 2)) 1 (dn + 1), append_assoc_lb]
                rwa [show dn + 1 + 2 = dn + 3 by omega] at htot
      | L10 =>
          have hv_dec := validN_decN10 dn hvN
          cases D with
          | nil =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_n' : validN (pushN1 3 (decN10 dn ns)) = true := validN_pushN1_of_tail 3 (by omega) hv_dec
              have hv2 : evalOneSidedValid guardSpec ⟨.mCR, pushN1 3 (decN10 dn ns), []⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, rfl, hv_n'⟩
              have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN_gt⟩ := huN_N10_pushN1_3 dn ns
              have htm := tm_mER_N10_emptyD (encGuardedHalf specL (decN10 dn ns))
              refine finish_step_DN .mEL .mCR [] [] ((.L10, dn) :: ns) (pushN1 3 (decN10 dn ns)) 4 hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mEL .mCR [] [] _ _ 4 (by omega) 0 0 rdN wrN false pN (hu_id specR []) huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun hf => nomatch hf) (fun hp => Or.inl (hpN_gt hp))
              · simp only [evalStackCfg, encD_nil, encN_cons_N10_dec]; exact htm.2
              · simp only [evalStackCfg, encD_nil, encN_cons_N10_dec, encN_pushN1]; exact htm.1
          | cons fD restD =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' : validD (pushD0 1 (fD :: restD)) = true := validD_pushD0 1 hvD
              have hv_n' : validN (pushN1 1 (decN10 dn ns)) = true := validN_pushN1_of_tail 1 (by omega) hv_dec
              have hv2 : evalOneSidedValid guardSpec ⟨.mFR, pushN1 1 (decN10 dn ns), pushD0 1 (fD :: restD)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_gt⟩ := huD_pushD0 1 hvD
              have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN_eq⟩ := huN_N1_N10_tail [] dn ns
              have hbl_nil : guardedStackBitLen specL ([] : List (TokL × ℕ)) = 0 := rfl
              rw [List.nil_append] at huN; rw [hbl_nil] at hrdN hpN_eq; rw [List.nil_append] at hpN_eq
              have htm := tm_mER_N10_consD (encGuardedHalf specR (fD :: restD)) (encGuardedHalf specL (decN10 dn ns))
              refine finish_step_DN .mEL .mFR (fD :: restD) (pushD0 1 (fD :: restD))
                ((.L10, dn) :: ns) (pushN1 1 (decN10 dn ns)) 2 hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mEL .mFR _ _ _ _ 2 (by omega) rdD wrD rdN wrN pD pN huD huN
                  (by omega) (by omega)
                  (fun ⟨⟨hp, hnot⟩, _⟩ => by have := (hpD_gt hp).2; dsimp [cushionD] at hnot; omega)
                  (fun hm => nomatch hm)
                  (fun hp => Or.inl (by have := (hpD_gt hp).2; change 0 + _ < 0 + _; omega))
                  (fun hp => Or.inr ⟨rfl, rfl, by
                    have hblD' := blD_pushD0_cons 1 hvD
                    have hblN' := hpN_eq hp
                    change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              · simp only [evalStackCfg, encN_cons_N10_dec]; exact htm.2
              · simp only [evalStackCfg, encD_pushD0 1 hvD, encN_cons_N10_dec, encN_pushN1]; exact htm.1

private lemma step_sound_mFL_D0_0_D1_0 (rest2 : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD ((.R0, 0) :: (.R1, 0) :: rest2) = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mFR, N, (.R0, 0) :: (.R1, 0) :: rest2⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mFR) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mFR) (N)) (gsEffCushionLen specR (modePfxR .mFR) ((.R0, 0) :: (.R1, 0) :: rest2))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (N) s'.L ((.R0, 0) :: (.R1, 0) :: rest2) s'.R n ∧
      (modeIsRight .mFR = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFR, N, (.R0, 0) :: (.R1, 0) :: rest2⟩) n Dir.left) ∧
      (modeIsRight .mFR = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFR, N, (.R0, 0) :: (.R1, 0) :: rest2⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mFR, N, (.R0, 0) :: (.R1, 0) :: rest2⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hN_ne : N ≠ [] := validN_ne_nil hvN
  have hvR : validD ((.R1, 0) :: rest2) = true := validD_tail hvD
  have hvR2 : validD rest2 = true := validD_tail hvR
  cases rest2 with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have hv2 : evalOneSidedValid guardSpec ⟨.mFR, pushN1 3 N, []⟩ = true :=
        (evalValid_iff _).mpr ⟨rfl, rfl, validN_pushN1_of_tail 3 (by omega) (validNTail_of_validN hvN)⟩
      have ⟨wrN, huN, hwrN⟩ := huN_pushN1 3 N
      have hblN := blN_pushN1_ge 3 N
      have htm := tm_mFL_D0_0_D1_0_empty (encGuardedHalf specL N)
      refine finish_step_DN .mFR .mFR [(.R0, 0), (.R1, 0)] [] N (pushN1 3 N) 3 hv2 ?_
        (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
      · refine jblu_DN .mFR .mFR _ [] N (pushN1 3 N) 3 (by omega) 2 0 0 wrN false false
          (Or.inl ⟨[(.R0, 0), (.R1, 0)], [], [], rfl, rfl, rfl, rfl, rfl⟩) huN
          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
          (fun hf => nomatch hf) (fun hf => nomatch hf)
      · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_nil, encN_pushN1]
        exact htm
  | cons f3 rest3 =>
      rcases f3 with ⟨t3, d3⟩
      cases t3 with
      | R1 => nomatch hvR
      | R0 =>
          have hvR3 := validD_tail hvR2
          match d3 with
          | 0 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv2 : evalOneSidedValid guardSpec ⟨.mFR, pushN1 3 N, rest3⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hvR3, validN_pushN1_of_tail 3 (by omega) (validNTail_of_validN hvN)⟩
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 3 N
              have hblN := blN_pushN1_ge 3 N
              have htm := tm_mFL_D0_0_D1_0_D0_0 (encGuardedHalf specR rest3) (encGuardedHalf specL N)
              refine finish_step_DN .mFR .mFR _ rest3 N (pushN1 3 N) 3 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
              · refine jblu_DN .mFR .mFR _ rest3 N (pushN1 3 N) 3 (by omega) 3 0 0 wrN false false
                  (Or.inl ⟨[(.R0, 0), (.R1, 0), (.R0, 0)], [], rest3, rfl, rfl, rfl, rfl, rfl⟩) huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encN_pushN1]; exact htm
          | 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_out := validD_decD0_dec hvR2
              have hv2 : evalOneSidedValid guardSpec ⟨.mFR, pushN1 3 N, (.R0, 0) :: rest3⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_out, validN_pushN1_of_tail 3 (by omega) (validNTail_of_validN hvN)⟩
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 3 N
              have hblN := blN_pushN1_ge 3 N
              have huD : HalfUpdate specR ((.R0, 0) :: (.R1, 0) :: (.R0, 1) :: rest3) ((.R0, 0) :: rest3) 3 0 false := by
                refine Or.inr ⟨[(.R0, 0), (.R1, 0)], [], .R0, 1, 0, rest3, rfl, rfl, by decide,
                  by decide, by decide, rfl⟩
              have htm := tm_mFL_D0_0_D1_0_D0_0 ((0 : Fin 2) >> encGuardedHalf specR rest3) (encGuardedHalf specL N)
              refine finish_step_DN .mFR .mFR _ ((.R0, 0) :: rest3) N (pushN1 3 N) 3 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
              · refine jblu_DN .mFR .mFR _ _ N (pushN1 3 N) 3 (by omega) 3 0 0 wrN false false huD huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encN_pushN1]; exact htm
          | 2 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_n' := validN_pushN1_of_tail 5 (by omega) (validNTail_of_validN hvN)
              have hv2 : evalOneSidedValid guardSpec (mkCL rest3 (pushN1 5 N)) = true :=
                (evalValid_iff _).mpr ⟨headD_mkCL hvR3 _, validD_mkCL hvR3 _, mkCL_fieldN_valid _ hv_n'⟩
              have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL [(.R0, 0), (.R1, 0), (.R0, 2)] rest3 (pushN1 5 N)
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 5 N
              have hblN := blN_pushN1_ge 5 N
              have htm := tm_mFL_D0_0_D1_0_D0_2 (encGuardedHalf specR rest3) (encGuardedHalf specL N)
              refine finish_step_DN .mFR (mkCL rest3 (pushN1 5 N)).mode _
                (mkCL rest3 (pushN1 5 N)).R N (mkCL rest3 (pushN1 5 N)).L 5 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
              · rw [mkCL_fieldN]
                refine jblu_DN .mFR (mkCL rest3 (pushN1 5 N)).mode _ _ _ (pushN1 5 N) 5 (by omega)
                  rdD wrD 0 wrN false false huD huN (by omega) (by omega)
                  (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · rw [eval_mkCL_eta]; simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encN_pushN1]; exact htm
          | d3' + 3 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_out := validD_pushD1 1 (validD_decD0_sub3 hvR2)
              have hv2 : evalOneSidedValid guardSpec ⟨.mAL, pushN1 5 N, pushD1 1 (decD0 d3' rest3)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_out, validN_pushN1_of_tail 5 (by omega) (validNTail_of_validN hvN)⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_1_decD0_sub3 [(.R0, 0), (.R1, 0)] d3' rest3
              have hblp : guardedStackBitLen specR [(.R0, 0), (.R1, 0)] = 2 := by decide
              rw [hblp] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 5 N
              have hblN := blN_pushN1_ge 5 N
              have htm := tm_mFL_D0_0_D1_0_D0_ge3 (encGuardedHalf specR (decD0 d3' rest3)) (encGuardedHalf specL N)
              refine finish_step_DN .mFR .mAL _ (pushD1 1 (decD0 d3' rest3)) N (pushN1 5 N) 6 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · refine jblu_DN .mFR .mAL _ _ _ _ 6 (by omega) rdD wrD 0 wrN pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun _ => Or.inr ⟨rfl, rfl, by
                    have hbl_aft : guardedStackBitLen specR (pushD1 1 (decD0 d3' rest3)) =
                        1 + guardedStackBitLen specR (decD0 d3' rest3) := blD_pushD1 1 _
                    have hbl_dr : guardedStackBitLen specR ((.R0, 0) :: (.R1, 0) :: (.R0, d3' + 3) :: rest3) =
                        6 + guardedStackBitLen specR (decD0 d3' rest3) := by
                      change 1 + (1 + guardedStackBitLen specR ((.R0, d3' + 3) :: rest3)) = _
                      rw [blD_cons_decD0_sub3] ; omega
                    change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0_sub3]; exact htm.2
              · simp only [evalStackCfg, encD_pushD1, encN_pushN1]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0_sub3]; exact htm.1
      | RW =>
          match d3 with
          | 0 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hvR3 := validD_tail hvR2
              have hv_p1 := validD_pushD1 1 hvR3
              have hv_n' := validN_pushN1_of_tail 5 (by omega) (validNTail_of_validN hvN)
              have hv2 : evalOneSidedValid guardSpec (mkCL (pushD1 1 rest3) (pushN1 5 N)) = true :=
                (evalValid_iff _).mpr ⟨headD_mkCL hv_p1 _, validD_mkCL hv_p1 _, mkCL_fieldN_valid _ hv_n'⟩
              have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL_pushD1 [(.R0, 0), (.R1, 0), (.RW, 0)] rest3 1 (by omega) (pushN1 5 N)
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 5 N
              have hblN := blN_pushN1_ge 5 N
              have htm := tm_mFL_D0_0_D1_0_DW_0 (encGuardedHalf specR rest3) (encGuardedHalf specL N)
              refine finish_step_DN .mFR (mkCL (pushD1 1 rest3) (pushN1 5 N)).mode _
                (mkCL (pushD1 1 rest3) (pushN1 5 N)).R N (mkCL (pushD1 1 rest3) (pushN1 5 N)).L 5 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
              · rw [mkCL_fieldN]
                refine jblu_DN .mFR (mkCL (pushD1 1 rest3) (pushN1 5 N)).mode _ _ _ (pushN1 5 N) 5 (by omega)
                  rdD wrD 0 wrN false false huD huN (by omega) (by omega)
                  (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · rw [eval_mkCL_eta]; simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_cons_DW, encD_pushD1, encN_pushN1]
                exact htm
          | d3' + 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_out := validD_pushD1 2 (validD_decDW_sub1 hvR2)
              have hv_n' := validN_pushN10 1 (validN_pushN1_of_tail 6 (by omega) (validNTail_of_validN hvN))
              have hv2 : evalOneSidedValid guardSpec
                  ⟨.mAL, pushN10 1 (pushN1 6 N), pushD1 2 (decDW d3' rest3)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n'⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_2_decDW_sub1 [(.R0, 0), (.R1, 0)] d3' rest3
              have hblp : guardedStackBitLen specR [(.R0, 0), (.R1, 0)] = 2 := by decide
              rw [hblp] at hrdD
              have huN : HalfUpdate specL N (pushN10 1 (pushN1 6 N)) 0 8 false := by
                have hu := huN_prepend_pushN1 6 (by omega) [(.L10, 0)] N hN_ne
                have hbl : guardedStackBitLen specL [(.L10, 0)] + 6 = 8 := by decide
                rw [pushN10_pushN1_eq 1 6 (by omega) N hN_ne, ← hbl]; exact hu
              have hblN : 8 + guardedStackBitLen specL N ≤ guardedStackBitLen specL (pushN10 1 (pushN1 6 N)) := by
                rw [blN_pushN10, blN_pushN1] ; omega
              have htm := tm_mFL_D0_0_D1_0_DW_ge1 (encGuardedHalf specR (decDW d3' rest3)) (encGuardedHalf specL N)
              refine finish_step_DN .mFR .mAL _ (pushD1 2 (decDW d3' rest3)) N (pushN10 1 (pushN1 6 N)) 9 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · refine jblu_DN .mFR .mAL _ _ _ _ 9 (by omega) rdD wrD 0 8 pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun _ => Or.inr ⟨rfl, rfl, by
                    have hbl_aft : guardedStackBitLen specR (pushD1 2 (decDW d3' rest3)) =
                        2 + guardedStackBitLen specR (decDW d3' rest3) := blD_pushD1 2 _
                    have hbl_dr : guardedStackBitLen specR ((.R0, 0) :: (.R1, 0) :: (.RW, d3' + 1) :: rest3) =
                        10 + guardedStackBitLen specR (decDW d3' rest3) := by
                      change 1 + (1 + guardedStackBitLen specR ((.RW, d3' + 1) :: rest3)) = _
                      rw [blD_cons_decDW_sub1] ; omega
                    change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_cons_DW_succ]; exact htm.2
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_cons_DW_succ, encD_pushD1, encN_pushN10, encN_pushN1]; exact htm.1

private lemma step_sound_mFL_D0_0 (rest : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD ((.R0, 0) :: rest) = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mFR, N, (.R0, 0) :: rest⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mFR) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mFR) (N)) (gsEffCushionLen specR (modePfxR .mFR) ((.R0, 0) :: rest))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (N) s'.L ((.R0, 0) :: rest) s'.R n ∧
      (modeIsRight .mFR = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFR, N, (.R0, 0) :: rest⟩) n Dir.left) ∧
      (modeIsRight .mFR = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFR, N, (.R0, 0) :: rest⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mFR, N, (.R0, 0) :: rest⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hvR := validD_tail hvD
  cases rest with
  | nil => nomatch hvD
  | cons f2 rest2 =>
      rcases f2 with ⟨t2, d2⟩
      cases t2 with
      | R0 => nomatch hvD
      | RW =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hv_p1 := validD_pushD1 1 (validD_decDW d2 hvR)
          obtain ⟨a1, r1, h1⟩ := headD1_pushD1 1 (decDW d2 rest2) (by omega)
          have hv_res : validD ((.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 rest2)) = true := by
            rw [h1] at hv_p1 ⊢; exact hv_p1
          have hv2 : evalOneSidedValid guardSpec
              ⟨.mAL, pushN1 2 N, (.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 rest2)⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, hv_res, validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_D1_0_D0_0_pushD1_1_decDW [(.R0, 0)] d2 rest2
          have hblp : guardedStackBitLen specR [(.R0, 0)] = 1 := blD_D0 0
          rw [hblp] at hrdD
          have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
          have hblN := blN_pushN1_ge 2 N
          have htm := tm_mFL_D0_0_DW (encGuardedHalf specR (decDW d2 rest2)) (encGuardedHalf specL N)
          refine finish_step_DN .mFR .mAL ((.R0, 0) :: (.RW, d2) :: rest2)
            ((.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 rest2)) N (pushN1 2 N) 3 hv2 ?_
            (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mFR .mAL _ _ _ _ 3 (by omega) rdD wrD 0 wrN pD false huD huN
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun _ => Or.inr ⟨rfl, rfl, by
                have hbl_aft : guardedStackBitLen specR ((.R1, 0) :: (.R0, 0) :: pushD1 1 (decDW d2 rest2)) =
                    3 + guardedStackBitLen specR (decDW d2 rest2) := by
                  change 1 + (1 + guardedStackBitLen specR (pushD1 1 (decDW d2 rest2))) = _
                  rw [blD_pushD1] ; omega
                have hbl_dr : guardedStackBitLen specR ((.R0, 0) :: (.RW, d2) :: rest2) =
                    5 + guardedStackBitLen specR (decDW d2 rest2) := by
                  change 1 + guardedStackBitLen specR ((.RW, d2) :: rest2) = _
                  rw [blD_cons_decDW] ; omega
                change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              (fun hf => nomatch hf)
          · simp only [evalStackCfg, encD_cons_D0, encD_cons_DW_dec]; exact htm.2
          · simp only [evalStackCfg, encD_cons_D0, encD_cons_DW_dec, encD_cons_D1, encD_pushD1, encN_pushN1]; exact htm.1
      | R1 =>
          match d2 with
          | d2' + 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d1 := validD_D1_any (d2' + 1) d2' hvR
              have hv_out := validD_pushD0 1 (validD_decD1 d2' hv_d1)
              have hv2 : evalOneSidedValid guardSpec ⟨.mEL, pushN1 2 N, pushD0 1 (decD1 d2' rest2)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_out, validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_le⟩ := huD_pushD0_1_decD1 [(.R0, 0)] d2' rest2 hv_d1
              have hblp : guardedStackBitLen specR [(.R0, 0)] = 1 := blD_D0 0
              rw [hblp] at hrdD hpD_le
              rw [List.singleton_append] at huD hpD_le
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
              have hblN := blN_pushN1_ge 2 N
              have htm := tm_mFL_D0_0_D1_ge1 (encGuardedHalf specR (decD1 d2' rest2)) (encGuardedHalf specL N)
              refine finish_step_DN .mFR .mEL ((.R0, 0) :: (.R1, d2' + 1) :: rest2)
                (pushD0 1 (decD1 d2' rest2)) N (pushN1 2 N) 3 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · refine jblu_DN .mFR .mEL _ _ _ _ 3 (by omega) rdD wrD 0 wrN pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun hp => Or.inr ⟨rfl, rfl, by have := hpD_le hp; change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1_succ]; exact htm.2
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1_succ, encD_pushD0 1 (validD_decD1 d2' hv_d1), encN_pushN1]
                exact htm.1
          | 0 => exact step_sound_mFL_D0_0_D1_0 rest2 N s' hvD hvN hs

private lemma step_sound_mFL (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mFR, N, D⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mFR) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mFR) (N)) (gsEffCushionLen specR (modePfxR .mFR) (D))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (N) s'.L (D) s'.R n ∧
      (modeIsRight .mFR = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFR, N, D⟩) n Dir.left) ∧
      (modeIsRight .mFR = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFR, N, D⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mFR, N, D⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases D with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have hv_n' : validN (pushN1 2 N) = true := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)
      have hv2 : evalOneSidedValid guardSpec ⟨.mAL, pushN1 2 N, [(.R1, 0)]⟩ = true :=
        (evalValid_iff _).mpr ⟨rfl, rfl, hv_n'⟩
      have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
      have htm := tm_mFL_empty (encGuardedHalf specL N)
      refine finish_step_DN .mFR .mAL [] [(.R1, 0)] N (pushN1 2 N) 3 hv2 ?_
        (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
      · refine jblu_DN .mFR .mAL [] [(.R1, 0)] N (pushN1 2 N) 3 (by omega) 0 1 0 wrN false false
          (Or.inl ⟨[], [(.R1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩) huN
          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
          (fun hf => nomatch hf) (fun hf => nomatch hf)
      · simp only [evalStackCfg, encD_nil]; exact htm.2
      · simp only [evalStackCfg, encD_nil, encD_cons_D1, encN_pushN1]; exact htm.1
  | cons fD rest =>
      rcases fD with ⟨tD, d⟩
      cases tD with
      | R1 => simp only [stepStack] at hs; nomatch hs
      | RW =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hv2 : evalOneSidedValid guardSpec ⟨.mAL, pushN1 2 N, pushD1 2 (decDW d rest)⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, validD_pushD1 2 (validD_decDW d hvD), validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_2_decDW [] d rest
          rw [List.nil_append] at huD; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
          have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
          have hblN := blN_pushN1_ge 2 N
          have htm := tm_mFL_DW (encGuardedHalf specR (decDW d rest)) (encGuardedHalf specL N)
          refine finish_step_DN .mFR .mAL ((.RW, d) :: rest) (pushD1 2 (decDW d rest)) N (pushN1 2 N) 3 hv2 ?_
            (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mFR .mAL _ _ _ _ 3 (by omega) rdD wrD 0 wrN pD false huD huN
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun _ => Or.inr ⟨rfl, rfl, by
                have hbl_aft : guardedStackBitLen specR (pushD1 2 (decDW d rest)) =
                    2 + guardedStackBitLen specR (decDW d rest) := blD_pushD1 2 _
                have hbl_dr : guardedStackBitLen specR ((.RW, d) :: rest) =
                    4 + guardedStackBitLen specR (decDW d rest) :=
                  blD_cons_decDW d rest
                change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              (fun hf => nomatch hf)
          · simp only [evalStackCfg, encD_cons_DW_dec]; exact htm.2
          · simp only [evalStackCfg, encD_cons_DW_dec, encD_pushD1, encN_pushN1]; exact htm.1
      | R0 =>
          match d with
          | 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hvR := validD_tail hvD
              have hv_n' := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)
              have hv2 : evalOneSidedValid guardSpec (mkCL rest (pushN1 2 N)) = true :=
                (evalValid_iff _).mpr ⟨headD_mkCL hvR _, validD_mkCL hvR _, mkCL_fieldN_valid _ hv_n'⟩
              have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL [(.R0, 1)] rest (pushN1 2 N)
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
              have hblN := blN_pushN1_ge 2 N
              have htm := tm_mFL_D0_1 (encGuardedHalf specR rest) (encGuardedHalf specL N)
              refine finish_step_DN .mFR (mkCL rest (pushN1 2 N)).mode ((.R0, 1) :: rest)
                (mkCL rest (pushN1 2 N)).R N (mkCL rest (pushN1 2 N)).L 2 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
              · rw [mkCL_fieldN]
                refine jblu_DN .mFR (mkCL rest (pushN1 2 N)).mode _ _ _ (pushN1 2 N) 2 (by omega)
                  rdD wrD 0 wrN false false huD huN (by omega) (by omega)
                  (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · rw [eval_mkCL_eta]; simp only [evalStackCfg, encD_cons_D0, encN_pushN1]; exact htm
          | d' + 2 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' := validD_pushD1 1 (validD_decD0_sub2 hvD)
              have hv_n' := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)
              have hv2 : evalOneSidedValid guardSpec ⟨.mAL, pushN1 2 N, pushD1 1 (decD0 d' rest)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_1_decD0_sub2 [] d' rest
              rw [List.nil_append] at huD; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
              have hblN := blN_pushN1_ge 2 N
              have htm := tm_mFL_D0_ge2 (encGuardedHalf specR (decD0 d' rest)) (encGuardedHalf specL N)
              refine finish_step_DN .mFR .mAL ((.R0, d' + 2) :: rest) (pushD1 1 (decD0 d' rest)) N (pushN1 2 N) 3 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · refine jblu_DN .mFR .mAL _ _ _ _ 3 (by omega) rdD wrD 0 wrN pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun _ => Or.inr ⟨rfl, rfl, by
                    have hbl_aft : guardedStackBitLen specR (pushD1 1 (decD0 d' rest)) =
                        1 + guardedStackBitLen specR (decD0 d' rest) := blD_pushD1 1 _
                    have hbl_dr : guardedStackBitLen specR ((.R0, d' + 2) :: rest) =
                        3 + guardedStackBitLen specR (decD0 d' rest) :=
                      blD_cons_decD0_sub2 d' rest
                    change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0_sub2]; exact htm.2
              · simp only [evalStackCfg, encD_cons_D0_sub2, encD_pushD1, encN_pushN1]; exact htm.1
          | 0 => exact step_sound_mFL_D0_0 rest N s' hvD hvN hs

private lemma step_sound_mCL (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mCR, N, D⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mCR) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mCR) (N)) (gsEffCushionLen specR (modePfxR .mCR) (D))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (N) s'.L (D) s'.R n ∧
      (modeIsRight .mCR = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, N, D⟩) n Dir.left) ∧
      (modeIsRight .mCR = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, N, D⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mCR, N, D⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases D with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have hv2 : evalOneSidedValid guardSpec ⟨.mAL, N, [(.R1, 0)]⟩ = true :=
        (evalValid_iff _).mpr ⟨rfl, rfl, hvN⟩
      have htm := tm_mCL_empty (encGuardedHalf specL N)
      refine finish_step_DN .mCR .mAL [] [(.R1, 0)] N N 1 hv2 ?_
        (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
      · refine jblu_DN .mCR .mAL [] [(.R1, 0)] N N 1 (by omega) 0 1 0 0 false false
          (Or.inl ⟨[], [(.R1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩) (hu_id specL N)
          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
          (fun hf => nomatch hf) (fun hf => nomatch hf)
      · simp only [evalStackCfg, encD_nil]; exact htm.2
      · simp only [evalStackCfg, encD_nil, encD_cons_D1]; exact htm.1
  | cons fD rest =>
      rcases fD with ⟨tD, d⟩
      cases tD with
      | R0 =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hv2 : evalOneSidedValid guardSpec ⟨.mAL, N, pushD1 1 (decD0 d rest)⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, validD_pushD1 1 (validD_decD0 d hvD), hvN⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_1_decD0 [] d rest
          rw [List.nil_append] at huD; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
          have htm := tm_mCL_D0 (encGuardedHalf specR (decD0 d rest)) (encGuardedHalf specL N)
          refine finish_step_DN .mCR .mAL ((.R0, d) :: rest) (pushD1 1 (decD0 d rest)) N N 1 hv2 ?_
            (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mCR .mAL _ _ _ _ 1 (by omega) rdD wrD 0 0 pD false huD (hu_id specL N)
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun _ => Or.inr ⟨rfl, rfl, by
                have hbl_aft : guardedStackBitLen specR (pushD1 1 (decD0 d rest)) =
                    1 + guardedStackBitLen specR (decD0 d rest) := blD_pushD1 1 _
                have hbl_dr : guardedStackBitLen specR ((.R0, d) :: rest) =
                    1 + guardedStackBitLen specR (decD0 d rest) :=
                  blD_cons_decD0 d rest
                change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              (fun hf => nomatch hf)
          · simp only [evalStackCfg, encD_cons_D0_dec]; exact htm.2
          · simp only [evalStackCfg, encD_cons_D0_dec, encD_pushD1]; exact htm.1
      | RW =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hv_p1 := validD_pushD1 1 (validD_decDW d hvD)
          obtain ⟨a1, r1, h1⟩ := headD1_pushD1 1 (decDW d rest) (by omega)
          have hv_out : validD ((.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d rest)) = true := by
            rw [h1] at hv_p1 ⊢; exact hv_p1
          have hv2 : evalOneSidedValid guardSpec
              ⟨.mAL, N, (.R1, 0) :: (.R0, 1) :: pushD1 1 (decDW d rest)⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, hv_out, hvN⟩
          have ⟨wrD, pD, huD, hwrD, hpD_eq⟩ := huD_mCL_DW d rest
          have htm := tm_mCL_DW (encGuardedHalf specR (decDW d rest)) (encGuardedHalf specL N)
          refine finish_step_DN .mCR .mAL ((.RW, d) :: rest) _ N N 1 hv2 ?_
            (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mCR .mAL _ _ _ _ 1 (by omega) 4 wrD 0 0 pD false huD (hu_id specL N)
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun hp => Or.inr ⟨rfl, rfl, by have := hpD_eq hp; change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              (fun hf => nomatch hf)
          · simp only [evalStackCfg, encD_cons_DW_dec]; exact htm.2
          · simp only [evalStackCfg, encD_cons_DW_dec, encD_cons_D1, encD_cons_D0, encD_pushD1]; exact htm.1
      | R1 =>
          simp only [stepStack] at hs
          exact step_sound_CL_ones .mCR (Or.inl rfl) (d + 1) (by omega) ((.R1, d) :: rest) rest N s'
            hvD (validD_tail hvD) hvN [(.R1, d)] rfl
            (by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega)
            (by change 0 + (guardedFrameBitLen specR (.R1, d) + guardedStackBitLen specR rest) = _; rw [blD_D1] ; omega)
            (encD_cons_D1 d rest) hs

private lemma step_sound_mCL3 (D : List (TokR × ℕ)) (N : List (TokL × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mCR3, N, D⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mCR3) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mCR3) (N)) (gsEffCushionLen specR (modePfxR .mCR3) (D))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (N) s'.L (D) s'.R n ∧
      (modeIsRight .mCR3 = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCR3, N, D⟩) n Dir.left) ∧
      (modeIsRight .mCR3 = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCR3, N, D⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mCR3, N, D⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases D with
  | nil =>
      simp only [stepStack] at hs
      exact step_sound_CL_ones .mCR3 (Or.inr rfl) 3 (by omega) [] [] N s' rfl rfl hvN [] rfl
        (by decide) (by change 3 + 0 = 3 + 0; rfl) rfl hs
  | cons fD rest =>
      rcases fD with ⟨tD, d⟩
      cases tD with
      | R0 =>
          simp only [stepStack] at hs
          exact step_sound_CL_ones .mCR3 (Or.inr rfl) 3 (by omega) ((.R0, d) :: rest) ((.R0, d) :: rest) N s'
            hvD hvD hvN [] rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons])
            (by change 3 + _ = 3 + _; rfl) rfl hs
      | R1 =>
          simp only [stepStack] at hs
          exact step_sound_CL_ones .mCR3 (Or.inr rfl) (d + 4) (by omega) ((.R1, d) :: rest) rest N s'
            hvD (validD_tail hvD) hvN [(.R1, d)] rfl
            (by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega)
            (by change 3 + (guardedFrameBitLen specR (.R1, d) + guardedStackBitLen specR rest) = _; rw [blD_D1] ; omega)
            (by rw [encD_cons_D1, show (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR rest) = (([1] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR rest) from rfl, ← append_assoc_lb, ← list_pow_add, show 3 + (d + 1) = d + 4 by omega]) hs
      | RW =>
          have hvR := validD_tail hvD
          have ⟨wrN, huN, hwrN⟩ := huN_pushN1 (4 * (d + 1)) N
          have hblN := blN_pushN1_ge (4 * (d + 1)) N
          have hv_n' := validN_pushN1_of_tail (4 * (d + 1)) (by omega) (validNTail_of_validN hvN)
          have hsw := sweep_CL3_W (d + 1) (encGuardedHalf specR rest) (encGuardedHalf specL N)
          cases rest with
          | nil =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv2 : evalOneSidedValid guardSpec ⟨.mCR3, pushN1 (4 * (d + 1)) N, []⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, rfl, hv_n'⟩
              refine finish_step_DN .mCR3 .mCR3 [(.RW, d)] [] N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
              · refine jblu_DN .mCR3 .mCR3 _ [] N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                  (4 * (d + 1)) 0 0 wrN false false
                  (by rw [← blD_DW d]; exact hu_pop_head specR (.RW, d) []) huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_DW, encN_pushN1]; exact hsw
          | cons g rest2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | R0 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv2 : evalOneSidedValid guardSpec ⟨.mCR3, pushN1 (4 * (d + 1)) N, (.R0, dg) :: rest2⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hvR, hv_n'⟩
                  refine finish_step_DN .mCR3 .mCR3 ((.RW, d) :: (.R0, dg) :: rest2) ((.R0, dg) :: rest2)
                    N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                    (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                  · refine jblu_DN .mCR3 .mCR3 _ _ N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                      (4 * (d + 1)) 0 0 wrN false false
                      (by rw [← blD_DW d]; exact hu_pop_head specR (.RW, d) ((.R0, dg) :: rest2)) huN
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_cons_DW, encN_pushN1]; exact hsw
              | RW =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv2 : evalOneSidedValid guardSpec ⟨.mCR3, pushN1 (4 * (d + 1)) N, (.RW, dg) :: rest2⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hvR, hv_n'⟩
                  refine finish_step_DN .mCR3 .mCR3 ((.RW, d) :: (.RW, dg) :: rest2) ((.RW, dg) :: rest2)
                    N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                    (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                  · refine jblu_DN .mCR3 .mCR3 _ _ N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                      (4 * (d + 1)) 0 0 wrN false false
                      (by rw [← blD_DW d]; exact hu_pop_head specR (.RW, d) ((.RW, dg) :: rest2)) huN
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_cons_DW, encN_pushN1]
                    rw [encD_cons_DW] at hsw
                    exact hsw
              | R1 =>
                  cases dg with
                  | zero =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have hv2 : evalOneSidedValid guardSpec ⟨.mCR3, pushN1 (4 * (d + 1)) N, (.R1, 0) :: rest2⟩ = true :=
                        (evalValid_iff _).mpr ⟨rfl, hvR, hv_n'⟩
                      refine finish_step_DN .mCR3 .mCR3 ((.RW, d) :: (.R1, 0) :: rest2) ((.R1, 0) :: rest2)
                        N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                        (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                      · refine jblu_DN .mCR3 .mCR3 _ _ N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                          (4 * (d + 1)) 0 0 wrN false false
                          (by rw [← blD_DW d]; exact hu_pop_head specR (.RW, d) ((.R1, 0) :: rest2)) huN
                          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                          (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · simp only [evalStackCfg, encD_cons_DW, encN_pushN1]; exact hsw
                  | succ d1 =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have hv_d1 := validD_D1_any (d1 + 1) (d1 + 4) hvR
                      have hv2 : evalOneSidedValid guardSpec
                          ⟨.mCR, pushN1 (4 * (d + 1)) N, (.R1, d1 + 4) :: rest2⟩ = true :=
                        (evalValid_iff _).mpr ⟨by simp only [headD]; exact decide_eq_true (by omega), hv_d1, hv_n'⟩
                      have huD : HalfUpdate specR ((.RW, d) :: (.R1, d1 + 1) :: rest2) ((.R1, d1 + 4) :: rest2)
                          (4 * (d + 1)) 3 false := by
                        refine Or.inr ⟨[(.RW, d)], [], .R1, d1 + 1, d1 + 4, rest2, rfl, rfl, by decide,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR] ; omega,
                          (decide_eq_false (by omega)).symm⟩
                      refine finish_step_DN .mCR3 .mCR _ ((.R1, d1 + 4) :: rest2)
                        N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                        (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                      · refine jblu_DN .mCR3 .mCR _ _ N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                          (4 * (d + 1)) 3 0 wrN false false huD huN (by omega) (by omega)
                          (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                          (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · simp only [evalStackCfg, encD_cons_DW, encD_cons_D1, encN_pushN1] at hsw ⊢
                        rw [show d1 + 4 + 1 = 3 + (d1 + 1 + 1) by omega, list_pow_add ([1] : List (Fin 2)) 3 (d1 + 1 + 1), append_assoc_lb]
                        exact hsw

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
  rcases s with ⟨m, N, D⟩
  have ⟨_, hvD, hvN⟩ := (evalValid_iff _).mp hv
  dsimp only at hvD hvN
  cases m with
  | mAL => exact step_sound_mAR D N s' hvD hvN hs
  | mEL => exact step_sound_mER D N s' hvD hvN hs
  | mFR => exact step_sound_mFL D N s' hvD hvN hs
  | mCR => exact step_sound_mCL D N s' hvD hvN hs
  | mCR3 => exact step_sound_mCL3 D N s' hvD hvN hs

private lemma stepCLOnes_none_absurd (n_ones : ℕ) (_hn_pos : 1 ≤ n_ones)
    (Ds : List (TokR × ℕ)) (Ns : List (TokL × ℕ))
    (hvR : validD Ds = true) (hno1 : ∀ d' r', Ds ≠ (.R1, d') :: r')
    (hs : stepCLOnes n_ones Ds Ns = none) : False := by
  have hs_raw := hs
  by_cases hpar : n_ones % 2 = 1
  · have hbeq : (n_ones % 2 == 1) = true := beq_iff_eq.mpr hpar
    simp only [stepCLOnes, hbeq, ↓reduceIte] at hs
    cases Ds with
    | nil => nomatch hs
    | cons f ds2 =>
        rcases f with ⟨t, d⟩
        cases t with
        | RW =>
            have h_is : (stepCLOnes n_ones ((.RW, d) :: ds2) Ns).isSome = true := by
              simp only [stepCLOnes, hbeq, ↓reduceIte]; rfl
            rw [hs_raw] at h_is; exact absurd h_is (by decide)
        | R1 => exact hno1 d ds2 rfl
        | R0 =>
            match d with
            | 1 | _ + 2 => nomatch hs
            | 0 =>
                have hv2 := validD_tail hvR
                cases ds2 with
                | nil => nomatch hvR
                | cons f2 ds3 =>
                    rcases f2 with ⟨t2, d2⟩
                    cases t2 with
                    | R0 => nomatch hvR
                    | RW => nomatch hs
                    | R1 =>
                        match d2 with
                        | _ + 1 => nomatch hs
                        | 0 =>
                            have hv3 := validD_tail hv2
                            cases ds3 with
                            | nil => nomatch hs
                            | cons f3 ds4 =>
                                rcases f3 with ⟨t3, d3⟩
                                cases t3 with
                                | R1 => nomatch hv2
                                | R0 => match d3 with | 0 | 1 | 2 | _ + 3 => nomatch hs
                                | RW => match d3 with | 0 | _ + 1 => nomatch hs
  · have hbeq : (n_ones % 2 == 1) = false := beq_false_of_ne hpar
    simp only [stepCLOnes, hbeq, Bool.false_eq_true, ↓reduceIte] at hs
    cases Ds with
    | nil => nomatch hs
    | cons f ds2 =>
        rcases f with ⟨t, d⟩
        cases t with
        | RW =>
            have h_is : (stepCLOnes n_ones ((.RW, d) :: ds2) Ns).isSome = true := by
              simp only [stepCLOnes, hbeq, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [hs_raw] at h_is; exact absurd h_is (by decide)
        | R1 => exact hno1 d ds2 rfl
        | R0 => match d with | 0 | _ + 1 => simp only at hs; nomatch hs

theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true →
      stepStack s = none →
      ∃ n_h c_h, n_h ≤ 64 ∧
        ((evalStackCfg s) [target_tm]⊢^{n_h} c_h) ∧
        (step target_tm c_h).isNone = true := by
  intro s hv hs
  rcases s with ⟨m, N, D⟩
  have ⟨_, hvD, hvN⟩ := (evalValid_iff _).mp hv
  dsimp only at hvD hvN
  cases m with
  | mAL =>
      cases N with
      | nil => nomatch hvN
      | cons fN ns =>
          rcases fN with ⟨tN, dn⟩
          cases tN with
          | L1 =>
              obtain ⟨e, ns2, rfl⟩ := validN_cons_N1_head hvN
              cases e with
              | zero => cases ns2 <;> (simp only [stepStack] at hs; nomatch hs)
              | succ _ => simp only [stepStack] at hs; nomatch hs
          | L10 =>
              match dn with
              | 0 => cases ns <;> (simp only [stepStack] at hs; nomatch hs)
              | 1 => simp only [stepStack] at hs; nomatch hs
              | dn' + 2 =>
                  dsimp only [stepStack] at hs
                  cases ns with
                  | nil => nomatch hs
                  | cons f_n r_n =>
                      cases D with
                      | nil => nomatch hs
                      | cons f_d restD =>
                          rcases f_d with ⟨t_d, dd⟩
                          cases t_d with
                          | R0 | RW => nomatch hs
                          | R1 =>
                              cases dd with
                              | succ _ => nomatch hs
                              | zero =>
                                  change (match consumeZeros (4 * (dn' / 2 + 1) - 3) restD with
                                    | some rem_tail =>
                                        if ((dn' + 3) % 2 == 1) = true then
                                          some (⟨.mAL, f_n :: r_n, mkDAsweepOdd (dn' / 2 + 1) rem_tail⟩ : GuardedStackState StackMode TokL TokR)
                                        else
                                          some (⟨.mEL, f_n :: r_n, mkDAsweepEven (dn' / 2 + 1) rem_tail⟩ : GuardedStackState StackMode TokL TokR)
                                    | none =>
                                        some (⟨.mFR, pushN1 1 (decN10 (dn' + 1) (f_n :: r_n)), pushD0 2 (pushD1 1 ((.R1, 0) :: restD))⟩ : GuardedStackState StackMode TokL TokR)) = none at hs
                                  cases hcons : consumeZeros (4 * (dn' / 2 + 1) - 3) restD with
                                  | none => rw [hcons] at hs; nomatch hs
                                  | some rem =>
                                      rw [hcons] at hs
                                      dsimp only at hs
                                      by_cases hpar : (dn' + 3) % 2 = 1
                                      · simp [beq_iff_eq.mpr hpar] at hs
                                      · simp [beq_false_of_ne hpar] at hs
  | mEL =>
      cases N with
      | nil => nomatch hvN
      | cons fN ns =>
          rcases fN with ⟨tN, dn⟩
          cases tN with
          | L1 =>
              obtain ⟨e, ns2, rfl⟩ := validN_cons_N1_head hvN
              cases D <;> (simp only [stepStack] at hs; nomatch hs)
          | L10 => cases D <;> (simp only [stepStack] at hs; nomatch hs)
  | mCR =>
      cases D with
      | nil => simp only [stepStack] at hs; nomatch hs
      | cons fD rest =>
          rcases fD with ⟨tD, d⟩
          cases tD with
          | R0 | RW => simp only [stepStack] at hs; nomatch hs
          | R1 =>
              simp only [stepStack] at hs
              exact False.elim (stepCLOnes_none_absurd (d + 1) (by omega) rest N (validD_tail hvD) (fun d' r' h => by rw [h] at hvD; nomatch hvD) hs)
  | mCR3 =>
      cases D with
      | nil => simp only [stepStack] at hs; nomatch hs
      | cons fD rest =>
          rcases fD with ⟨tD, d⟩
          cases tD with
          | R0 =>
              simp only [stepStack] at hs
              exact False.elim (stepCLOnes_none_absurd 3 (by omega) ((.R0, d) :: rest) N hvD (fun _ _ h => nomatch h) hs)
          | R1 =>
              simp only [stepStack] at hs
              exact False.elim (stepCLOnes_none_absurd (d + 4) (by omega) rest N (validD_tail hvD) (fun d' r' h => by rw [h] at hvD; nomatch hvD) hs)
          | RW =>
              cases rest with
              | nil => simp only [stepStack] at hs; nomatch hs
              | cons g rest2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | R0 | RW => simp only [stepStack] at hs; nomatch hs
                  | R1 => cases dg <;> (simp only [stepStack] at hs; nomatch hs)
  | mFR =>
      cases D with
      | nil => simp only [stepStack] at hs; nomatch hs
      | cons fD rest =>
          rcases fD with ⟨tD, d⟩
          cases tD with
          | RW => simp only [stepStack] at hs; nomatch hs
          | R0 =>
              match d with
              | 1 | _ + 2 => simp only [stepStack] at hs; nomatch hs
              | 0 =>
                  have hvR := validD_tail hvD
                  cases rest with
                  | nil => nomatch hvD
                  | cons f2 rest2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | R0 => nomatch hvD
                      | RW => simp only [stepStack] at hs; nomatch hs
                      | R1 =>
                          match d2 with
                          | _ + 1 => simp only [stepStack] at hs; nomatch hs
                          | 0 =>
                              have hvR2 := validD_tail hvR
                              cases rest2 with
                              | nil => simp only [stepStack] at hs; nomatch hs
                              | cons f3 rest3 =>
                                  rcases f3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | R1 => nomatch hvR
                                  | R0 => match d3 with | 0 | 1 | 2 | _ + 3 => simp only [stepStack] at hs; nomatch hs
                                  | RW => match d3 with | 0 | _ + 1 => simp only [stepStack] at hs; nomatch hs
          | R1 =>
              refine ⟨0, evalStackCfg ⟨.mFR, N, (.R1, d) :: rest⟩, by decide, mstep_0 _, ?_⟩
              simp only [evalStackCfg, encD_cons_D1_dec]
              rw [headRight_cons, raw_A1]; rfl


-- ============================================================================
-- Section 9: Audits, Blank-Tape Orbit, & Final `HasOneSidedWordStackReduction`
-- ============================================================================

private lemma specL_word_inj : Function.Injective specL.word := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd h (by decide)

private lemma specR_word_inj : Function.Injective specR.word := by
  intro t₁ t₂ h
  cases t₁ <;> cases t₂ <;> first | rfl | exact absurd h (by decide)

private lemma audit_modes :
    ∃ modes : List StackMode,
      modes.Nodup ∧ 1 ≤ modes.length ∧ modes.length ≤ 6 ∧ ∀ m : StackMode, m ∈ modes := by
  refine ⟨[.mAL, .mCR, .mCR3, .mEL, .mFR], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.L1, .L10], [.R0, .R1, .RW],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro t
    cases t with
    | L1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | L10 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩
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
  | mAL => exact ⟨3, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mCR => exact ⟨2, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mCR3 => exact ⟨2, [], [(1 : Fin 2), 1, 1], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mEL => exact ⟨5, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mFR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩

private lemma audit_frame_hygiene :
    ∀ s, evalOneSidedValid guardSpec s = true →
      GuardedMergedFrames specL s.L ∧ GuardedMergedFrames specR s.R ∧
      NoAdjStride0 specL s.L ∧ NoAdjStride0 specR s.R ∧
      NoTripleCommute specL s.L ∧ NoTripleCommute specR s.R ∧
      NoAdjNonPrimRawNonComm specL s.L ∧ NoAdjNonPrimRawNonComm specR s.R ∧
      No3DistinctNonPrimGe2 specL s.L ∧ No3DistinctNonPrimGe2 specR s.R ∧
      GuardedAnchoredFrames specL s.L ∧ GuardedAnchoredFrames specR s.R := by
  intro s hv
  have ⟨_, hvD, hvN⟩ := (evalValid_iff s).mp hv
  exact ⟨merged_N hvN, merged_D hvD, noAdjStride0_N s.L, noAdjStride0_D s.R,
    noTripleCommute_N hvN, noTripleCommute_D hvD, noAdjNonPrim_N hvN, noAdjNonPrim_D hvD,
    no3Distinct_N s.L, no3Distinct_D s.R, anchored_N hvN, anchored_D hvD⟩

private lemma audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨4, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mAL => change some (3 : Fin 6) ≠ some 4; decide
  | mCR => change some (2 : Fin 6) ≠ some 4; decide
  | mCR3 => change some (2 : Fin 6) ≠ some 4; decide
  | mEL => change some (5 : Fin 6) ≠ some 4; decide
  | mFR => change some (0 : Fin 6) ≠ some 4; decide

private def depthDPair : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.R1, 0) :: (.RW, 0) :: depthDPair k

private lemma validD_depthDPair : ∀ k : ℕ, validD (depthDPair k) = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => validD_depthDPair (k + 1)

private lemma length_depthDPair : ∀ k : ℕ, (depthDPair k).length = 2 * k
  | 0 => rfl
  | k + 1 => by change (depthDPair k).length + 2 = 2 * (k + 1); rw [length_depthDPair k]; omega

private lemma audit_unbounded_depth :
    ∃ s_depth : ℕ → GuardedStackState StackMode TokL TokR,
      ∀ D : ℕ, evalOneSidedValid guardSpec (s_depth D) = true ∧
        D ≤ (s_depth D).L.length + (s_depth D).R.length := by
  refine ⟨fun D => ⟨.mFR, [(.L10, 0)], depthDPair D⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, validD_depthDPair D, rfl⟩, ?_⟩
  change D ≤ 1 + (depthDPair D).length
  rw [length_depthDPair D]; omega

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
  refine ⟨fun D => ⟨.mEL, [(.L1, D), (.L10, 0)], []⟩, fun D => ?_⟩
  dsimp only
  have hv0 : evalOneSidedValid guardSpec ⟨.mEL, [(.L1, D), (.L10, 0)], []⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, rfl, rfl⟩
  have hsw := sweep_ER_1 (D + 1) default (encGuardedHalf specL [(.L10, 0)])
  refine ⟨hv0, ⟨.mEL, [(.L10, 0)], []⟩, D + 1, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine jblu_DN .mEL .mEL [] [] [(.L1, D), (.L10, 0)] [(.L10, 0)] (D + 1) (by omega)
      0 0 (D + 1) 0 false false (hu_id specR [])
      (by rw [← blN_N1 D]; exact hu_pop_head specL (.L1, D) [(.L10, 0)])
      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
      (fun _ => ⟨Or.inl rfl, rfl⟩) (fun hf => nomatch hf) (fun hf => nomatch hf)
  · intro hf _; nomatch hf
  · intro _ hf; nomatch hf
  · simp only [evalStackCfg, encD_nil, encN_cons_N1]
    rwa [pow_0_add_default] at hsw
  · left
    refine ⟨[(.L1, D)], [], [(.L10, 0)], rfl, rfl, ?_⟩
    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega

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

private def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 0), (.L10, 0)], []⟩
private def s_1 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 0), (.L10, 0)], [(.R1, 0)]⟩
private def s_2 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L10, 0)], [(.R1, 0)]⟩
private def s_3 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L10, 0), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0)]⟩
private def s_4 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 1), (.L10, 0)], [(.R0, 1), (.R1, 0)]⟩
private def s_10 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 1), (.L10, 0)], [(.R1, 0), (.R0, 0), (.RW, 0), (.R1, 0)]⟩
private def s_11 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L10, 0)], [(.R1, 4), (.R0, 0), (.RW, 0), (.R1, 0)]⟩
private def s_17 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 4)]⟩
private def s_18 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L10, 2), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], []⟩
private def s_24 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 4), (.L10, 0)], [(.R0, 1), (.R1, 2)]⟩
private def s_30 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 7), (.L10, 2), (.L1, 4), (.L10, 0)], [(.R0, 0), (.R1, 0)]⟩
private def s_36 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 8), (.L10, 0)], [(.R1, 3), (.RW, 1)]⟩
private def s_37 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L10, 0)], [(.R1, 14), (.RW, 1)]⟩
private def s_43 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 1), (.L1, 7), (.L10, 5), (.L1, 0), (.L10, 0)], [(.R1, 0)]⟩
private def s_49 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 4), (.R0, 7), (.RW, 0)]⟩
private def s_55 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 4), (.L1, 3), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R1, 1), (.R0, 3), (.RW, 0)]⟩
private def s_61 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 7), (.L10, 2), (.L1, 3), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0), (.RW, 0)]⟩
private def s_67 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 7), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R1, 3), (.RW, 2)]⟩
private def s_73 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 6), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 0), (.R0, 1), (.R1, 0), (.RW, 1)]⟩
private def s_79 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 6), (.L10, 6), (.L1, 0), (.L10, 0)], [(.R1, 3), (.RW, 0)]⟩
private def s_85 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L10, 0), (.L1, 3), (.L10, 3), (.L1, 3), (.L10, 4), (.L1, 0), (.L10, 0)], [(.R1, 0)]⟩
private def s_91 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 1), (.L1, 3), (.L10, 4), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 10)]⟩
private def s_94 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 5), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 4), (.L1, 0), (.L10, 0)], [(.R1, 0)]⟩
private def s_100 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L10, 3), (.L1, 0), (.L10, 0)], [(.R1, 0), (.RW, 0), (.R1, 3), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 0)]⟩
private def s_106 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 3), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 9), (.R0, 3), (.RW, 0)]⟩
private def s_112 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 3), (.L10, 3), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0), (.RW, 0)]⟩
private def s_118 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 2), (.RW, 0)]⟩
private def s_124 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 10), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1)]⟩
private def s_130 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.RW, 0), (.R1, 7), (.R0, 7), (.RW, 0)]⟩
private def s_136 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 4), (.L1, 4), (.L10, 0)], [(.R1, 5), (.RW, 0), (.R1, 7), (.R0, 7), (.RW, 0)]⟩
private def s_142 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 5), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 4), (.L10, 0)], [(.R1, 0), (.R0, 4), (.RW, 0)]⟩
private def s_148 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L10, 1), (.L1, 4), (.L10, 0)], [(.R1, 0), (.RW, 0), (.R1, 3), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 1)]⟩
private def s_154 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 3), (.L1, 3), (.L10, 0), (.L1, 8), (.L10, 0)], [(.R1, 9), (.R0, 3), (.RW, 1)]⟩
private def s_160 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 3), (.L10, 3), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 8), (.L10, 0)], [(.R0, 0), (.R1, 0), (.RW, 1)]⟩
private def s_166 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 8), (.L10, 0)], [(.R0, 1), (.R1, 2), (.RW, 1)]⟩
private def s_172 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 14), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 8), (.L10, 0)], [(.R1, 1)]⟩
private def s_178 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 8), (.L10, 0)], [(.R1, 0), (.RW, 0), (.R1, 7), (.R0, 11), (.RW, 0)]⟩
private def s_184 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 5), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 6), (.RW, 0), (.R1, 7), (.R0, 11), (.RW, 0)]⟩
private def s_190 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 3), (.L10, 1), (.L1, 3), (.L10, 5), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 8), (.R0, 3), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_196 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 4), (.RW, 0), (.R1, 3), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_202 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 2), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 10), (.R0, 3), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_208 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 2), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 1), (.R0, 3), (.RW, 0)]⟩
private def s_214 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L1, 2), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 2), (.L1, 0), (.L10, 0)], [(.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_220 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 4), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 2), (.L1, 0), (.L10, 0)], [(.R0, 10), (.RW, 1)]⟩
private def s_226 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 4), (.L10, 2), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R1, 3), (.RW, 0), (.R1, 7), (.R0, 7), (.RW, 1)]⟩
private def s_232 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 2), (.L1, 3), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R1, 6), (.RW, 0), (.R1, 7), (.R0, 7), (.RW, 1)]⟩
private def s_238 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 0), (.L1, 3), (.L10, 2), (.L1, 3), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 2)]⟩
private def s_244 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 6), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R1, 4), (.RW, 0), (.R1, 3), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 2)]⟩
private def s_250 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R1, 10), (.R0, 3), (.RW, 2)]⟩
private def s_256 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R1, 0), (.RW, 3)]⟩
private def s_262 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L1, 14), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 0), (.L10, 0)], []⟩
private def s_268 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 4), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R0, 18), (.RW, 0)]⟩
private def s_274 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 8), (.L10, 0), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R1, 3), (.RW, 0), (.R1, 7), (.R0, 15), (.RW, 0)]⟩
private def s_280 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L10, 7), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0), (.R0, 1), (.R1, 4), (.RW, 0), (.R1, 7), (.R0, 15), (.RW, 0)]⟩
private def s_286 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 0), (.L1, 0), (.L10, 0), (.L1, 3), (.L10, 6), (.L1, 0), (.L10, 0)], [(.R1, 10), (.R0, 15), (.RW, 0)]⟩
private def s_292 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 5), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R1, 4), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 0), (.R0, 7), (.RW, 0)]⟩
private def s_298 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 0), (.L1, 3), (.L10, 3), (.L1, 0), (.L10, 0)], [(.R1, 7), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 0), (.R0, 7), (.RW, 0)]⟩
private def s_304 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 0), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 3), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 1), (.R0, 0), (.RW, 0), (.R0, 7), (.RW, 0)]⟩
private def s_310 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 3), (.L1, 0), (.L10, 0)], [(.R1, 4), (.RW, 1), (.R0, 7), (.RW, 0)]⟩
private def s_316 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 8), (.L10, 0), (.L1, 4), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 3), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 1), (.R0, 4), (.RW, 0)]⟩
private def s_322 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 3), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R1, 8), (.R0, 7), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_328 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 8), (.RW, 0), (.R1, 3), (.RW, 0), (.R1, 8), (.R0, 7), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_334 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 11), (.R0, 7), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_340 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R1, 0), (.R0, 3), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_346 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L1, 2), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.R0, 3), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_352 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 4), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 6), (.RW, 0), (.R1, 0), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_358 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 1), (.L1, 3), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R1, 3), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 0), (.R1, 0), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_364 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 6), (.RW, 0), (.R1, 7), (.R0, 3), (.RW, 0), (.R1, 0), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_370 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 3), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.R0, 0), (.RW, 0), (.R1, 0), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_376 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 2), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.RW, 0), (.R1, 0), (.RW, 0), (.R0, 3), (.RW, 0)]⟩
private def s_382 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 10), (.L10, 0), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.R0, 1), (.R1, 0), (.R0, 3), (.RW, 0)]⟩
private def s_388 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 18), (.R0, 0), (.RW, 0)]⟩
private def s_394 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 20), (.R0, 0), (.RW, 0)]⟩
private def s_400 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 7), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R1, 0)]⟩
private def s_406 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L1, 2), (.L10, 0), (.L1, 3), (.L10, 5), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0)]⟩
private def s_412 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 7), (.L10, 0), (.L1, 3), (.L10, 5), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 1)]⟩
private def s_418 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 3), (.L10, 3), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 1), (.R0, 0), (.RW, 0), (.R1, 0)]⟩
private def s_424 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 6), (.L10, 3), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 4), (.RW, 1), (.R1, 0)]⟩
private def s_430 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 8), (.L10, 0), (.L1, 7), (.L10, 3), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 0)]⟩
private def s_436 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 10), (.L10, 3), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.R0, 7), (.RW, 0), (.R1, 0)]⟩
private def s_442 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 3), (.L10, 4), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_448 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 2), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_454 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 4), (.L10, 1), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 6), (.RW, 1), (.R1, 0)]⟩
private def s_460 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 2), (.L1, 7), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.R0, 0), (.RW, 1), (.R1, 0)]⟩
private def s_466 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 2), (.L1, 11), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.RW, 1), (.R1, 0)]⟩
private def s_472 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 14), (.L10, 0), (.L1, 11), (.L10, 1), (.L1, 3), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0)]⟩
private def s_478 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 4), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 16), (.R0, 11), (.RW, 0), (.R1, 0)]⟩
private def s_484 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 5), (.L1, 7), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 0), (.R0, 7), (.RW, 0), (.R1, 0)]⟩
private def s_490 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L1, 2), (.L10, 0), (.L1, 3), (.L10, 3), (.L1, 7), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 7), (.RW, 0), (.R1, 0)]⟩
private def s_496 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 6), (.L10, 3), (.L1, 7), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.R0, 3), (.RW, 0), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_502 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 3), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 7), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0), (.RW, 0), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_508 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 7), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 2), (.RW, 0), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_514 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 11), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 7), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0), (.RW, 0), (.R1, 0)]⟩
private def s_520 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 4), (.L1, 11), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 1), (.R0, 4), (.RW, 1), (.R1, 0)]⟩
private def s_526 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 1), (.L1, 11), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 4), (.RW, 0), (.R0, 3), (.RW, 1), (.R1, 0)]⟩
private def s_532 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 6), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 11), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.R0, 0), (.RW, 1), (.R1, 0)]⟩
private def s_538 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 4), (.L1, 15), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.R0, 0), (.RW, 2), (.R1, 0)]⟩
private def s_544 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 16), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 4), (.RW, 3), (.R1, 0)]⟩
private def s_550 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L10, 0), (.L1, 15), (.L10, 0), (.L1, 19), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0)]⟩
private def s_556 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 20), (.L10, 2), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 18), (.RW, 0), (.R1, 0)]⟩
private def s_562 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 10), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.R0, 12), (.RW, 0), (.R1, 0)]⟩
private def s_568 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 2), (.L1, 3), (.L10, 7), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.R0, 11), (.RW, 0), (.R1, 0)]⟩
private def s_574 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 7), (.L10, 0), (.L1, 3), (.L10, 7), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0), (.R0, 7), (.RW, 0), (.R1, 0)]⟩
private def s_580 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 3), (.L10, 5), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 1), (.R0, 0), (.RW, 0), (.R0, 7), (.RW, 0), (.R1, 0)]⟩
private def s_586 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 6), (.L10, 5), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 4), (.RW, 1), (.R0, 7), (.RW, 0), (.R1, 0)]⟩
private def s_592 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 8), (.L10, 0), (.L1, 7), (.L10, 5), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 1), (.R0, 4), (.RW, 0), (.R1, 0)]⟩
private def s_598 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 3), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 12), (.R0, 7), (.RW, 0), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_604 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L10, 3), (.L1, 3), (.L10, 3), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.RW, 0), (.R0, 3), (.RW, 0), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_610 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 3), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.R0, 0), (.RW, 0), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_616 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 4), (.L10, 3), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 8), (.R0, 3), (.RW, 1), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_622 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 1), (.L1, 7), (.L10, 3), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 2), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_628 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L1, 2), (.L10, 0), (.L1, 11), (.L10, 3), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.RW, 1), (.R0, 3), (.RW, 0), (.R1, 0)]⟩
private def s_634 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 12), (.L10, 3), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 14), (.RW, 1), (.R1, 0)]⟩
private def s_640 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 2), (.L10, 6), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.R0, 8), (.RW, 1), (.R1, 0)]⟩
private def s_646 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 2), (.L1, 3), (.L10, 3), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 1), (.R0, 7), (.RW, 1), (.R1, 0)]⟩
private def s_652 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 7), (.L10, 0), (.L1, 3), (.L10, 3), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 0), (.R0, 3), (.RW, 1), (.R1, 0)]⟩
private def s_658 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 2), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 1), (.R0, 0), (.RW, 0), (.R0, 3), (.RW, 1), (.R1, 0)]⟩
private def s_664 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 6), (.L10, 1), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 4), (.RW, 1), (.R0, 3), (.RW, 1), (.R1, 0)]⟩
private def s_670 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 8), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 3), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 1), (.R0, 0), (.RW, 1), (.R1, 0)]⟩
private def s_676 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR, [(.L1, 6), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 12), (.R0, 7), (.RW, 2), (.R1, 0)]⟩
private def s_682 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L1, 2), (.L10, 3), (.L1, 7), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.RW, 0), (.R0, 3), (.RW, 2), (.R1, 0)]⟩
private def s_688 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, [(.L10, 1), (.L1, 3), (.L10, 0), (.L1, 3), (.L10, 1), (.L1, 7), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0), (.R0, 0), (.RW, 2), (.R1, 0)]⟩
private def s_694 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 8), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 1), (.R1, 8), (.R0, 3), (.RW, 3), (.R1, 0)]⟩
private def s_700 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFR, [(.L1, 0), (.L10, 1), (.L1, 11), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R0, 2), (.RW, 4), (.R1, 0)]⟩
private def s_706 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L1, 2), (.L10, 0), (.L1, 15), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.RW, 3), (.R1, 0)]⟩
private def s_95 : GuardedStackState StackMode TokL TokR :=
  ⟨.mEL, [(.L1, 3), (.L10, 1), (.L1, 3), (.L10, 4), (.L1, 0), (.L10, 0)], [(.R0, 0), (.R1, 8), (.R0, 3), (.RW, 0)]⟩
private def s_707 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCR3, [(.L1, 18), (.L10, 0), (.L1, 15), (.L10, 1), (.L1, 3), (.L10, 0), (.L1, 7), (.L10, 0), (.L1, 7), (.L10, 1), (.L1, 0), (.L10, 0)], [(.R1, 0)]⟩

private theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨2, by decide, ?_⟩
  rw [evalStackCfg, s₀, encN_cons_N1, encN_single_N10_0, encD_nil]
  have hi : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
  rw [hi]; exact tm_init_blank

private lemma hop_0_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := rfl
private lemma hop_1_2 : iterGuardedStack stepStack 1 s_1 = some s_2 := rfl
private lemma hop_2_3 : iterGuardedStack stepStack 1 s_2 = some s_3 := rfl
private lemma hop_3_4 : iterGuardedStack stepStack 1 s_3 = some s_4 := rfl
private lemma hop_4_10 : iterGuardedStack stepStack 6 s_4 = some s_10 := rfl
private lemma hop_10_11 : iterGuardedStack stepStack 1 s_10 = some s_11 := rfl
private lemma hop_11_17 : iterGuardedStack stepStack 6 s_11 = some s_17 := rfl
private lemma hop_17_18 : iterGuardedStack stepStack 1 s_17 = some s_18 := rfl
private lemma hop_18_24 : iterGuardedStack stepStack 6 s_18 = some s_24 := rfl
private lemma hop_24_30 : iterGuardedStack stepStack 6 s_24 = some s_30 := rfl
private lemma hop_30_36 : iterGuardedStack stepStack 6 s_30 = some s_36 := rfl
private lemma hop_36_37 : iterGuardedStack stepStack 1 s_36 = some s_37 := rfl
private lemma hop_37_43 : iterGuardedStack stepStack 6 s_37 = some s_43 := rfl
private lemma hop_43_49 : iterGuardedStack stepStack 6 s_43 = some s_49 := rfl
private lemma hop_49_55 : iterGuardedStack stepStack 6 s_49 = some s_55 := rfl
private lemma hop_55_61 : iterGuardedStack stepStack 6 s_55 = some s_61 := rfl
private lemma hop_61_67 : iterGuardedStack stepStack 6 s_61 = some s_67 := rfl
private lemma hop_67_73 : iterGuardedStack stepStack 6 s_67 = some s_73 := rfl
private lemma hop_73_79 : iterGuardedStack stepStack 6 s_73 = some s_79 := rfl
private lemma hop_79_85 : iterGuardedStack stepStack 6 s_79 = some s_85 := rfl
private lemma hop_85_91 : iterGuardedStack stepStack 6 s_85 = some s_91 := rfl
private lemma hop_91_94 : iterGuardedStack stepStack 3 s_91 = some s_94 := rfl
private lemma hop_94_100 : iterGuardedStack stepStack 6 s_94 = some s_100 := rfl
private lemma hop_100_106 : iterGuardedStack stepStack 6 s_100 = some s_106 := rfl
private lemma hop_106_112 : iterGuardedStack stepStack 6 s_106 = some s_112 := rfl
private lemma hop_112_118 : iterGuardedStack stepStack 6 s_112 = some s_118 := rfl
private lemma hop_118_124 : iterGuardedStack stepStack 6 s_118 = some s_124 := rfl
private lemma hop_124_130 : iterGuardedStack stepStack 6 s_124 = some s_130 := rfl
private lemma hop_130_136 : iterGuardedStack stepStack 6 s_130 = some s_136 := rfl
private lemma hop_136_142 : iterGuardedStack stepStack 6 s_136 = some s_142 := rfl
private lemma hop_142_148 : iterGuardedStack stepStack 6 s_142 = some s_148 := rfl
private lemma hop_148_154 : iterGuardedStack stepStack 6 s_148 = some s_154 := rfl
private lemma hop_154_160 : iterGuardedStack stepStack 6 s_154 = some s_160 := rfl
private lemma hop_160_166 : iterGuardedStack stepStack 6 s_160 = some s_166 := rfl
private lemma hop_166_172 : iterGuardedStack stepStack 6 s_166 = some s_172 := rfl
private lemma hop_172_178 : iterGuardedStack stepStack 6 s_172 = some s_178 := rfl
private lemma hop_178_184 : iterGuardedStack stepStack 6 s_178 = some s_184 := rfl
private lemma hop_184_190 : iterGuardedStack stepStack 6 s_184 = some s_190 := rfl
private lemma hop_190_196 : iterGuardedStack stepStack 6 s_190 = some s_196 := rfl
private lemma hop_196_202 : iterGuardedStack stepStack 6 s_196 = some s_202 := rfl
private lemma hop_202_208 : iterGuardedStack stepStack 6 s_202 = some s_208 := rfl
private lemma hop_208_214 : iterGuardedStack stepStack 6 s_208 = some s_214 := rfl
private lemma hop_214_220 : iterGuardedStack stepStack 6 s_214 = some s_220 := rfl
private lemma hop_220_226 : iterGuardedStack stepStack 6 s_220 = some s_226 := rfl
private lemma hop_226_232 : iterGuardedStack stepStack 6 s_226 = some s_232 := rfl
private lemma hop_232_238 : iterGuardedStack stepStack 6 s_232 = some s_238 := rfl
private lemma hop_238_244 : iterGuardedStack stepStack 6 s_238 = some s_244 := rfl
private lemma hop_244_250 : iterGuardedStack stepStack 6 s_244 = some s_250 := rfl
private lemma hop_250_256 : iterGuardedStack stepStack 6 s_250 = some s_256 := rfl
private lemma hop_256_262 : iterGuardedStack stepStack 6 s_256 = some s_262 := rfl
private lemma hop_262_268 : iterGuardedStack stepStack 6 s_262 = some s_268 := rfl
private lemma hop_268_274 : iterGuardedStack stepStack 6 s_268 = some s_274 := rfl
private lemma hop_274_280 : iterGuardedStack stepStack 6 s_274 = some s_280 := rfl
private lemma hop_280_286 : iterGuardedStack stepStack 6 s_280 = some s_286 := rfl
private lemma hop_286_292 : iterGuardedStack stepStack 6 s_286 = some s_292 := rfl
private lemma hop_292_298 : iterGuardedStack stepStack 6 s_292 = some s_298 := rfl
private lemma hop_298_304 : iterGuardedStack stepStack 6 s_298 = some s_304 := rfl
private lemma hop_304_310 : iterGuardedStack stepStack 6 s_304 = some s_310 := rfl
private lemma hop_310_316 : iterGuardedStack stepStack 6 s_310 = some s_316 := rfl
private lemma hop_316_322 : iterGuardedStack stepStack 6 s_316 = some s_322 := rfl
private lemma hop_322_328 : iterGuardedStack stepStack 6 s_322 = some s_328 := rfl
private lemma hop_328_334 : iterGuardedStack stepStack 6 s_328 = some s_334 := rfl
private lemma hop_334_340 : iterGuardedStack stepStack 6 s_334 = some s_340 := rfl
private lemma hop_340_346 : iterGuardedStack stepStack 6 s_340 = some s_346 := rfl
private lemma hop_346_352 : iterGuardedStack stepStack 6 s_346 = some s_352 := rfl
private lemma hop_352_358 : iterGuardedStack stepStack 6 s_352 = some s_358 := rfl
private lemma hop_358_364 : iterGuardedStack stepStack 6 s_358 = some s_364 := rfl
private lemma hop_364_370 : iterGuardedStack stepStack 6 s_364 = some s_370 := rfl
private lemma hop_370_376 : iterGuardedStack stepStack 6 s_370 = some s_376 := rfl
private lemma hop_376_382 : iterGuardedStack stepStack 6 s_376 = some s_382 := rfl
private lemma hop_382_388 : iterGuardedStack stepStack 6 s_382 = some s_388 := rfl
private lemma hop_388_394 : iterGuardedStack stepStack 6 s_388 = some s_394 := rfl
private lemma hop_394_400 : iterGuardedStack stepStack 6 s_394 = some s_400 := rfl
private lemma hop_400_406 : iterGuardedStack stepStack 6 s_400 = some s_406 := rfl
private lemma hop_406_412 : iterGuardedStack stepStack 6 s_406 = some s_412 := rfl
private lemma hop_412_418 : iterGuardedStack stepStack 6 s_412 = some s_418 := rfl
private lemma hop_418_424 : iterGuardedStack stepStack 6 s_418 = some s_424 := rfl
private lemma hop_424_430 : iterGuardedStack stepStack 6 s_424 = some s_430 := rfl
private lemma hop_430_436 : iterGuardedStack stepStack 6 s_430 = some s_436 := rfl
private lemma hop_436_442 : iterGuardedStack stepStack 6 s_436 = some s_442 := rfl
private lemma hop_442_448 : iterGuardedStack stepStack 6 s_442 = some s_448 := rfl
private lemma hop_448_454 : iterGuardedStack stepStack 6 s_448 = some s_454 := rfl
private lemma hop_454_460 : iterGuardedStack stepStack 6 s_454 = some s_460 := rfl
private lemma hop_460_466 : iterGuardedStack stepStack 6 s_460 = some s_466 := rfl
private lemma hop_466_472 : iterGuardedStack stepStack 6 s_466 = some s_472 := rfl
private lemma hop_472_478 : iterGuardedStack stepStack 6 s_472 = some s_478 := rfl
private lemma hop_478_484 : iterGuardedStack stepStack 6 s_478 = some s_484 := rfl
private lemma hop_484_490 : iterGuardedStack stepStack 6 s_484 = some s_490 := rfl
private lemma hop_490_496 : iterGuardedStack stepStack 6 s_490 = some s_496 := rfl
private lemma hop_496_502 : iterGuardedStack stepStack 6 s_496 = some s_502 := rfl
private lemma hop_502_508 : iterGuardedStack stepStack 6 s_502 = some s_508 := rfl
private lemma hop_508_514 : iterGuardedStack stepStack 6 s_508 = some s_514 := rfl
private lemma hop_514_520 : iterGuardedStack stepStack 6 s_514 = some s_520 := rfl
private lemma hop_520_526 : iterGuardedStack stepStack 6 s_520 = some s_526 := rfl
private lemma hop_526_532 : iterGuardedStack stepStack 6 s_526 = some s_532 := rfl
private lemma hop_532_538 : iterGuardedStack stepStack 6 s_532 = some s_538 := rfl
private lemma hop_538_544 : iterGuardedStack stepStack 6 s_538 = some s_544 := rfl
private lemma hop_544_550 : iterGuardedStack stepStack 6 s_544 = some s_550 := rfl
private lemma hop_550_556 : iterGuardedStack stepStack 6 s_550 = some s_556 := rfl
private lemma hop_556_562 : iterGuardedStack stepStack 6 s_556 = some s_562 := rfl
private lemma hop_562_568 : iterGuardedStack stepStack 6 s_562 = some s_568 := rfl
private lemma hop_568_574 : iterGuardedStack stepStack 6 s_568 = some s_574 := rfl
private lemma hop_574_580 : iterGuardedStack stepStack 6 s_574 = some s_580 := rfl
private lemma hop_580_586 : iterGuardedStack stepStack 6 s_580 = some s_586 := rfl
private lemma hop_586_592 : iterGuardedStack stepStack 6 s_586 = some s_592 := rfl
private lemma hop_592_598 : iterGuardedStack stepStack 6 s_592 = some s_598 := rfl
private lemma hop_598_604 : iterGuardedStack stepStack 6 s_598 = some s_604 := rfl
private lemma hop_604_610 : iterGuardedStack stepStack 6 s_604 = some s_610 := rfl
private lemma hop_610_616 : iterGuardedStack stepStack 6 s_610 = some s_616 := rfl
private lemma hop_616_622 : iterGuardedStack stepStack 6 s_616 = some s_622 := rfl
private lemma hop_622_628 : iterGuardedStack stepStack 6 s_622 = some s_628 := rfl
private lemma hop_628_634 : iterGuardedStack stepStack 6 s_628 = some s_634 := rfl
private lemma hop_634_640 : iterGuardedStack stepStack 6 s_634 = some s_640 := rfl
private lemma hop_640_646 : iterGuardedStack stepStack 6 s_640 = some s_646 := rfl
private lemma hop_646_652 : iterGuardedStack stepStack 6 s_646 = some s_652 := rfl
private lemma hop_652_658 : iterGuardedStack stepStack 6 s_652 = some s_658 := rfl
private lemma hop_658_664 : iterGuardedStack stepStack 6 s_658 = some s_664 := rfl
private lemma hop_664_670 : iterGuardedStack stepStack 6 s_664 = some s_670 := rfl
private lemma hop_670_676 : iterGuardedStack stepStack 6 s_670 = some s_676 := rfl
private lemma hop_676_682 : iterGuardedStack stepStack 6 s_676 = some s_682 := rfl
private lemma hop_682_688 : iterGuardedStack stepStack 6 s_682 = some s_688 := rfl
private lemma hop_688_694 : iterGuardedStack stepStack 6 s_688 = some s_694 := rfl
private lemma hop_694_700 : iterGuardedStack stepStack 6 s_694 = some s_700 := rfl
private lemma hop_700_706 : iterGuardedStack stepStack 6 s_700 = some s_706 := rfl

private lemma orb_1 : iterGuardedStack stepStack 1 s₀ = some s_1 := hop_0_1
private lemma orb_2 : iterGuardedStack stepStack 2 s₀ = some s_2 :=
  iterStack_trans_eq 1 1 2 s₀ s_1 s_2 rfl orb_1 hop_1_2
private lemma orb_3 : iterGuardedStack stepStack 3 s₀ = some s_3 :=
  iterStack_trans_eq 2 1 3 s₀ s_2 s_3 rfl orb_2 hop_2_3
private lemma orb_4 : iterGuardedStack stepStack 4 s₀ = some s_4 :=
  iterStack_trans_eq 3 1 4 s₀ s_3 s_4 rfl orb_3 hop_3_4
private lemma orb_10 : iterGuardedStack stepStack 10 s₀ = some s_10 :=
  iterStack_trans_eq 4 6 10 s₀ s_4 s_10 rfl orb_4 hop_4_10
private lemma orb_11 : iterGuardedStack stepStack 11 s₀ = some s_11 :=
  iterStack_trans_eq 10 1 11 s₀ s_10 s_11 rfl orb_10 hop_10_11
private lemma orb_17 : iterGuardedStack stepStack 17 s₀ = some s_17 :=
  iterStack_trans_eq 11 6 17 s₀ s_11 s_17 rfl orb_11 hop_11_17
private lemma orb_18 : iterGuardedStack stepStack 18 s₀ = some s_18 :=
  iterStack_trans_eq 17 1 18 s₀ s_17 s_18 rfl orb_17 hop_17_18
private lemma orb_24 : iterGuardedStack stepStack 24 s₀ = some s_24 :=
  iterStack_trans_eq 18 6 24 s₀ s_18 s_24 rfl orb_18 hop_18_24
private lemma orb_30 : iterGuardedStack stepStack 30 s₀ = some s_30 :=
  iterStack_trans_eq 24 6 30 s₀ s_24 s_30 rfl orb_24 hop_24_30
private lemma orb_36 : iterGuardedStack stepStack 36 s₀ = some s_36 :=
  iterStack_trans_eq 30 6 36 s₀ s_30 s_36 rfl orb_30 hop_30_36
private lemma orb_37 : iterGuardedStack stepStack 37 s₀ = some s_37 :=
  iterStack_trans_eq 36 1 37 s₀ s_36 s_37 rfl orb_36 hop_36_37
private lemma orb_43 : iterGuardedStack stepStack 43 s₀ = some s_43 :=
  iterStack_trans_eq 37 6 43 s₀ s_37 s_43 rfl orb_37 hop_37_43
private lemma orb_49 : iterGuardedStack stepStack 49 s₀ = some s_49 :=
  iterStack_trans_eq 43 6 49 s₀ s_43 s_49 rfl orb_43 hop_43_49
private lemma orb_55 : iterGuardedStack stepStack 55 s₀ = some s_55 :=
  iterStack_trans_eq 49 6 55 s₀ s_49 s_55 rfl orb_49 hop_49_55
private lemma orb_61 : iterGuardedStack stepStack 61 s₀ = some s_61 :=
  iterStack_trans_eq 55 6 61 s₀ s_55 s_61 rfl orb_55 hop_55_61
private lemma orb_67 : iterGuardedStack stepStack 67 s₀ = some s_67 :=
  iterStack_trans_eq 61 6 67 s₀ s_61 s_67 rfl orb_61 hop_61_67
private lemma orb_73 : iterGuardedStack stepStack 73 s₀ = some s_73 :=
  iterStack_trans_eq 67 6 73 s₀ s_67 s_73 rfl orb_67 hop_67_73
private lemma orb_79 : iterGuardedStack stepStack 79 s₀ = some s_79 :=
  iterStack_trans_eq 73 6 79 s₀ s_73 s_79 rfl orb_73 hop_73_79
private lemma orb_85 : iterGuardedStack stepStack 85 s₀ = some s_85 :=
  iterStack_trans_eq 79 6 85 s₀ s_79 s_85 rfl orb_79 hop_79_85
private lemma orb_91 : iterGuardedStack stepStack 91 s₀ = some s_91 :=
  iterStack_trans_eq 85 6 91 s₀ s_85 s_91 rfl orb_85 hop_85_91
private lemma orb_94 : iterGuardedStack stepStack 94 s₀ = some s_94 :=
  iterStack_trans_eq 91 3 94 s₀ s_91 s_94 rfl orb_91 hop_91_94
private lemma orb_100 : iterGuardedStack stepStack 100 s₀ = some s_100 :=
  iterStack_trans_eq 94 6 100 s₀ s_94 s_100 rfl orb_94 hop_94_100
private lemma orb_106 : iterGuardedStack stepStack 106 s₀ = some s_106 :=
  iterStack_trans_eq 100 6 106 s₀ s_100 s_106 rfl orb_100 hop_100_106
private lemma orb_112 : iterGuardedStack stepStack 112 s₀ = some s_112 :=
  iterStack_trans_eq 106 6 112 s₀ s_106 s_112 rfl orb_106 hop_106_112
private lemma orb_118 : iterGuardedStack stepStack 118 s₀ = some s_118 :=
  iterStack_trans_eq 112 6 118 s₀ s_112 s_118 rfl orb_112 hop_112_118
private lemma orb_124 : iterGuardedStack stepStack 124 s₀ = some s_124 :=
  iterStack_trans_eq 118 6 124 s₀ s_118 s_124 rfl orb_118 hop_118_124
private lemma orb_130 : iterGuardedStack stepStack 130 s₀ = some s_130 :=
  iterStack_trans_eq 124 6 130 s₀ s_124 s_130 rfl orb_124 hop_124_130
private lemma orb_136 : iterGuardedStack stepStack 136 s₀ = some s_136 :=
  iterStack_trans_eq 130 6 136 s₀ s_130 s_136 rfl orb_130 hop_130_136
private lemma orb_142 : iterGuardedStack stepStack 142 s₀ = some s_142 :=
  iterStack_trans_eq 136 6 142 s₀ s_136 s_142 rfl orb_136 hop_136_142
private lemma orb_148 : iterGuardedStack stepStack 148 s₀ = some s_148 :=
  iterStack_trans_eq 142 6 148 s₀ s_142 s_148 rfl orb_142 hop_142_148
private lemma orb_154 : iterGuardedStack stepStack 154 s₀ = some s_154 :=
  iterStack_trans_eq 148 6 154 s₀ s_148 s_154 rfl orb_148 hop_148_154
private lemma orb_160 : iterGuardedStack stepStack 160 s₀ = some s_160 :=
  iterStack_trans_eq 154 6 160 s₀ s_154 s_160 rfl orb_154 hop_154_160
private lemma orb_166 : iterGuardedStack stepStack 166 s₀ = some s_166 :=
  iterStack_trans_eq 160 6 166 s₀ s_160 s_166 rfl orb_160 hop_160_166
private lemma orb_172 : iterGuardedStack stepStack 172 s₀ = some s_172 :=
  iterStack_trans_eq 166 6 172 s₀ s_166 s_172 rfl orb_166 hop_166_172
private lemma orb_178 : iterGuardedStack stepStack 178 s₀ = some s_178 :=
  iterStack_trans_eq 172 6 178 s₀ s_172 s_178 rfl orb_172 hop_172_178
private lemma orb_184 : iterGuardedStack stepStack 184 s₀ = some s_184 :=
  iterStack_trans_eq 178 6 184 s₀ s_178 s_184 rfl orb_178 hop_178_184
private lemma orb_190 : iterGuardedStack stepStack 190 s₀ = some s_190 :=
  iterStack_trans_eq 184 6 190 s₀ s_184 s_190 rfl orb_184 hop_184_190
private lemma orb_196 : iterGuardedStack stepStack 196 s₀ = some s_196 :=
  iterStack_trans_eq 190 6 196 s₀ s_190 s_196 rfl orb_190 hop_190_196
private lemma orb_202 : iterGuardedStack stepStack 202 s₀ = some s_202 :=
  iterStack_trans_eq 196 6 202 s₀ s_196 s_202 rfl orb_196 hop_196_202
private lemma orb_208 : iterGuardedStack stepStack 208 s₀ = some s_208 :=
  iterStack_trans_eq 202 6 208 s₀ s_202 s_208 rfl orb_202 hop_202_208
private lemma orb_214 : iterGuardedStack stepStack 214 s₀ = some s_214 :=
  iterStack_trans_eq 208 6 214 s₀ s_208 s_214 rfl orb_208 hop_208_214
private lemma orb_220 : iterGuardedStack stepStack 220 s₀ = some s_220 :=
  iterStack_trans_eq 214 6 220 s₀ s_214 s_220 rfl orb_214 hop_214_220
private lemma orb_226 : iterGuardedStack stepStack 226 s₀ = some s_226 :=
  iterStack_trans_eq 220 6 226 s₀ s_220 s_226 rfl orb_220 hop_220_226
private lemma orb_232 : iterGuardedStack stepStack 232 s₀ = some s_232 :=
  iterStack_trans_eq 226 6 232 s₀ s_226 s_232 rfl orb_226 hop_226_232
private lemma orb_238 : iterGuardedStack stepStack 238 s₀ = some s_238 :=
  iterStack_trans_eq 232 6 238 s₀ s_232 s_238 rfl orb_232 hop_232_238
private lemma orb_244 : iterGuardedStack stepStack 244 s₀ = some s_244 :=
  iterStack_trans_eq 238 6 244 s₀ s_238 s_244 rfl orb_238 hop_238_244
private lemma orb_250 : iterGuardedStack stepStack 250 s₀ = some s_250 :=
  iterStack_trans_eq 244 6 250 s₀ s_244 s_250 rfl orb_244 hop_244_250
private lemma orb_256 : iterGuardedStack stepStack 256 s₀ = some s_256 :=
  iterStack_trans_eq 250 6 256 s₀ s_250 s_256 rfl orb_250 hop_250_256
private lemma orb_262 : iterGuardedStack stepStack 262 s₀ = some s_262 :=
  iterStack_trans_eq 256 6 262 s₀ s_256 s_262 rfl orb_256 hop_256_262
private lemma orb_268 : iterGuardedStack stepStack 268 s₀ = some s_268 :=
  iterStack_trans_eq 262 6 268 s₀ s_262 s_268 rfl orb_262 hop_262_268
private lemma orb_274 : iterGuardedStack stepStack 274 s₀ = some s_274 :=
  iterStack_trans_eq 268 6 274 s₀ s_268 s_274 rfl orb_268 hop_268_274
private lemma orb_280 : iterGuardedStack stepStack 280 s₀ = some s_280 :=
  iterStack_trans_eq 274 6 280 s₀ s_274 s_280 rfl orb_274 hop_274_280
private lemma orb_286 : iterGuardedStack stepStack 286 s₀ = some s_286 :=
  iterStack_trans_eq 280 6 286 s₀ s_280 s_286 rfl orb_280 hop_280_286
private lemma orb_292 : iterGuardedStack stepStack 292 s₀ = some s_292 :=
  iterStack_trans_eq 286 6 292 s₀ s_286 s_292 rfl orb_286 hop_286_292
private lemma orb_298 : iterGuardedStack stepStack 298 s₀ = some s_298 :=
  iterStack_trans_eq 292 6 298 s₀ s_292 s_298 rfl orb_292 hop_292_298
private lemma orb_304 : iterGuardedStack stepStack 304 s₀ = some s_304 :=
  iterStack_trans_eq 298 6 304 s₀ s_298 s_304 rfl orb_298 hop_298_304
private lemma orb_310 : iterGuardedStack stepStack 310 s₀ = some s_310 :=
  iterStack_trans_eq 304 6 310 s₀ s_304 s_310 rfl orb_304 hop_304_310
private lemma orb_316 : iterGuardedStack stepStack 316 s₀ = some s_316 :=
  iterStack_trans_eq 310 6 316 s₀ s_310 s_316 rfl orb_310 hop_310_316
private lemma orb_322 : iterGuardedStack stepStack 322 s₀ = some s_322 :=
  iterStack_trans_eq 316 6 322 s₀ s_316 s_322 rfl orb_316 hop_316_322
private lemma orb_328 : iterGuardedStack stepStack 328 s₀ = some s_328 :=
  iterStack_trans_eq 322 6 328 s₀ s_322 s_328 rfl orb_322 hop_322_328
private lemma orb_334 : iterGuardedStack stepStack 334 s₀ = some s_334 :=
  iterStack_trans_eq 328 6 334 s₀ s_328 s_334 rfl orb_328 hop_328_334
private lemma orb_340 : iterGuardedStack stepStack 340 s₀ = some s_340 :=
  iterStack_trans_eq 334 6 340 s₀ s_334 s_340 rfl orb_334 hop_334_340
private lemma orb_346 : iterGuardedStack stepStack 346 s₀ = some s_346 :=
  iterStack_trans_eq 340 6 346 s₀ s_340 s_346 rfl orb_340 hop_340_346
private lemma orb_352 : iterGuardedStack stepStack 352 s₀ = some s_352 :=
  iterStack_trans_eq 346 6 352 s₀ s_346 s_352 rfl orb_346 hop_346_352
private lemma orb_358 : iterGuardedStack stepStack 358 s₀ = some s_358 :=
  iterStack_trans_eq 352 6 358 s₀ s_352 s_358 rfl orb_352 hop_352_358
private lemma orb_364 : iterGuardedStack stepStack 364 s₀ = some s_364 :=
  iterStack_trans_eq 358 6 364 s₀ s_358 s_364 rfl orb_358 hop_358_364
private lemma orb_370 : iterGuardedStack stepStack 370 s₀ = some s_370 :=
  iterStack_trans_eq 364 6 370 s₀ s_364 s_370 rfl orb_364 hop_364_370
private lemma orb_376 : iterGuardedStack stepStack 376 s₀ = some s_376 :=
  iterStack_trans_eq 370 6 376 s₀ s_370 s_376 rfl orb_370 hop_370_376
private lemma orb_382 : iterGuardedStack stepStack 382 s₀ = some s_382 :=
  iterStack_trans_eq 376 6 382 s₀ s_376 s_382 rfl orb_376 hop_376_382
private lemma orb_388 : iterGuardedStack stepStack 388 s₀ = some s_388 :=
  iterStack_trans_eq 382 6 388 s₀ s_382 s_388 rfl orb_382 hop_382_388
private lemma orb_394 : iterGuardedStack stepStack 394 s₀ = some s_394 :=
  iterStack_trans_eq 388 6 394 s₀ s_388 s_394 rfl orb_388 hop_388_394
private lemma orb_400 : iterGuardedStack stepStack 400 s₀ = some s_400 :=
  iterStack_trans_eq 394 6 400 s₀ s_394 s_400 rfl orb_394 hop_394_400
private lemma orb_406 : iterGuardedStack stepStack 406 s₀ = some s_406 :=
  iterStack_trans_eq 400 6 406 s₀ s_400 s_406 rfl orb_400 hop_400_406
private lemma orb_412 : iterGuardedStack stepStack 412 s₀ = some s_412 :=
  iterStack_trans_eq 406 6 412 s₀ s_406 s_412 rfl orb_406 hop_406_412
private lemma orb_418 : iterGuardedStack stepStack 418 s₀ = some s_418 :=
  iterStack_trans_eq 412 6 418 s₀ s_412 s_418 rfl orb_412 hop_412_418
private lemma orb_424 : iterGuardedStack stepStack 424 s₀ = some s_424 :=
  iterStack_trans_eq 418 6 424 s₀ s_418 s_424 rfl orb_418 hop_418_424
private lemma orb_430 : iterGuardedStack stepStack 430 s₀ = some s_430 :=
  iterStack_trans_eq 424 6 430 s₀ s_424 s_430 rfl orb_424 hop_424_430
private lemma orb_436 : iterGuardedStack stepStack 436 s₀ = some s_436 :=
  iterStack_trans_eq 430 6 436 s₀ s_430 s_436 rfl orb_430 hop_430_436
private lemma orb_442 : iterGuardedStack stepStack 442 s₀ = some s_442 :=
  iterStack_trans_eq 436 6 442 s₀ s_436 s_442 rfl orb_436 hop_436_442
private lemma orb_448 : iterGuardedStack stepStack 448 s₀ = some s_448 :=
  iterStack_trans_eq 442 6 448 s₀ s_442 s_448 rfl orb_442 hop_442_448
private lemma orb_454 : iterGuardedStack stepStack 454 s₀ = some s_454 :=
  iterStack_trans_eq 448 6 454 s₀ s_448 s_454 rfl orb_448 hop_448_454
private lemma orb_460 : iterGuardedStack stepStack 460 s₀ = some s_460 :=
  iterStack_trans_eq 454 6 460 s₀ s_454 s_460 rfl orb_454 hop_454_460
private lemma orb_466 : iterGuardedStack stepStack 466 s₀ = some s_466 :=
  iterStack_trans_eq 460 6 466 s₀ s_460 s_466 rfl orb_460 hop_460_466
private lemma orb_472 : iterGuardedStack stepStack 472 s₀ = some s_472 :=
  iterStack_trans_eq 466 6 472 s₀ s_466 s_472 rfl orb_466 hop_466_472
private lemma orb_478 : iterGuardedStack stepStack 478 s₀ = some s_478 :=
  iterStack_trans_eq 472 6 478 s₀ s_472 s_478 rfl orb_472 hop_472_478
private lemma orb_484 : iterGuardedStack stepStack 484 s₀ = some s_484 :=
  iterStack_trans_eq 478 6 484 s₀ s_478 s_484 rfl orb_478 hop_478_484
private lemma orb_490 : iterGuardedStack stepStack 490 s₀ = some s_490 :=
  iterStack_trans_eq 484 6 490 s₀ s_484 s_490 rfl orb_484 hop_484_490
private lemma orb_496 : iterGuardedStack stepStack 496 s₀ = some s_496 :=
  iterStack_trans_eq 490 6 496 s₀ s_490 s_496 rfl orb_490 hop_490_496
private lemma orb_502 : iterGuardedStack stepStack 502 s₀ = some s_502 :=
  iterStack_trans_eq 496 6 502 s₀ s_496 s_502 rfl orb_496 hop_496_502
private lemma orb_508 : iterGuardedStack stepStack 508 s₀ = some s_508 :=
  iterStack_trans_eq 502 6 508 s₀ s_502 s_508 rfl orb_502 hop_502_508
private lemma orb_514 : iterGuardedStack stepStack 514 s₀ = some s_514 :=
  iterStack_trans_eq 508 6 514 s₀ s_508 s_514 rfl orb_508 hop_508_514
private lemma orb_520 : iterGuardedStack stepStack 520 s₀ = some s_520 :=
  iterStack_trans_eq 514 6 520 s₀ s_514 s_520 rfl orb_514 hop_514_520
private lemma orb_526 : iterGuardedStack stepStack 526 s₀ = some s_526 :=
  iterStack_trans_eq 520 6 526 s₀ s_520 s_526 rfl orb_520 hop_520_526
private lemma orb_532 : iterGuardedStack stepStack 532 s₀ = some s_532 :=
  iterStack_trans_eq 526 6 532 s₀ s_526 s_532 rfl orb_526 hop_526_532
private lemma orb_538 : iterGuardedStack stepStack 538 s₀ = some s_538 :=
  iterStack_trans_eq 532 6 538 s₀ s_532 s_538 rfl orb_532 hop_532_538
private lemma orb_544 : iterGuardedStack stepStack 544 s₀ = some s_544 :=
  iterStack_trans_eq 538 6 544 s₀ s_538 s_544 rfl orb_538 hop_538_544
private lemma orb_550 : iterGuardedStack stepStack 550 s₀ = some s_550 :=
  iterStack_trans_eq 544 6 550 s₀ s_544 s_550 rfl orb_544 hop_544_550
private lemma orb_556 : iterGuardedStack stepStack 556 s₀ = some s_556 :=
  iterStack_trans_eq 550 6 556 s₀ s_550 s_556 rfl orb_550 hop_550_556
private lemma orb_562 : iterGuardedStack stepStack 562 s₀ = some s_562 :=
  iterStack_trans_eq 556 6 562 s₀ s_556 s_562 rfl orb_556 hop_556_562
private lemma orb_568 : iterGuardedStack stepStack 568 s₀ = some s_568 :=
  iterStack_trans_eq 562 6 568 s₀ s_562 s_568 rfl orb_562 hop_562_568
private lemma orb_574 : iterGuardedStack stepStack 574 s₀ = some s_574 :=
  iterStack_trans_eq 568 6 574 s₀ s_568 s_574 rfl orb_568 hop_568_574
private lemma orb_580 : iterGuardedStack stepStack 580 s₀ = some s_580 :=
  iterStack_trans_eq 574 6 580 s₀ s_574 s_580 rfl orb_574 hop_574_580
private lemma orb_586 : iterGuardedStack stepStack 586 s₀ = some s_586 :=
  iterStack_trans_eq 580 6 586 s₀ s_580 s_586 rfl orb_580 hop_580_586
private lemma orb_592 : iterGuardedStack stepStack 592 s₀ = some s_592 :=
  iterStack_trans_eq 586 6 592 s₀ s_586 s_592 rfl orb_586 hop_586_592
private lemma orb_598 : iterGuardedStack stepStack 598 s₀ = some s_598 :=
  iterStack_trans_eq 592 6 598 s₀ s_592 s_598 rfl orb_592 hop_592_598
private lemma orb_604 : iterGuardedStack stepStack 604 s₀ = some s_604 :=
  iterStack_trans_eq 598 6 604 s₀ s_598 s_604 rfl orb_598 hop_598_604
private lemma orb_610 : iterGuardedStack stepStack 610 s₀ = some s_610 :=
  iterStack_trans_eq 604 6 610 s₀ s_604 s_610 rfl orb_604 hop_604_610
private lemma orb_616 : iterGuardedStack stepStack 616 s₀ = some s_616 :=
  iterStack_trans_eq 610 6 616 s₀ s_610 s_616 rfl orb_610 hop_610_616
private lemma orb_622 : iterGuardedStack stepStack 622 s₀ = some s_622 :=
  iterStack_trans_eq 616 6 622 s₀ s_616 s_622 rfl orb_616 hop_616_622
private lemma orb_628 : iterGuardedStack stepStack 628 s₀ = some s_628 :=
  iterStack_trans_eq 622 6 628 s₀ s_622 s_628 rfl orb_622 hop_622_628
private lemma orb_634 : iterGuardedStack stepStack 634 s₀ = some s_634 :=
  iterStack_trans_eq 628 6 634 s₀ s_628 s_634 rfl orb_628 hop_628_634
private lemma orb_640 : iterGuardedStack stepStack 640 s₀ = some s_640 :=
  iterStack_trans_eq 634 6 640 s₀ s_634 s_640 rfl orb_634 hop_634_640
private lemma orb_646 : iterGuardedStack stepStack 646 s₀ = some s_646 :=
  iterStack_trans_eq 640 6 646 s₀ s_640 s_646 rfl orb_640 hop_640_646
private lemma orb_652 : iterGuardedStack stepStack 652 s₀ = some s_652 :=
  iterStack_trans_eq 646 6 652 s₀ s_646 s_652 rfl orb_646 hop_646_652
private lemma orb_658 : iterGuardedStack stepStack 658 s₀ = some s_658 :=
  iterStack_trans_eq 652 6 658 s₀ s_652 s_658 rfl orb_652 hop_652_658
private lemma orb_664 : iterGuardedStack stepStack 664 s₀ = some s_664 :=
  iterStack_trans_eq 658 6 664 s₀ s_658 s_664 rfl orb_658 hop_658_664
private lemma orb_670 : iterGuardedStack stepStack 670 s₀ = some s_670 :=
  iterStack_trans_eq 664 6 670 s₀ s_664 s_670 rfl orb_664 hop_664_670
private lemma orb_676 : iterGuardedStack stepStack 676 s₀ = some s_676 :=
  iterStack_trans_eq 670 6 676 s₀ s_670 s_676 rfl orb_670 hop_670_676
private lemma orb_682 : iterGuardedStack stepStack 682 s₀ = some s_682 :=
  iterStack_trans_eq 676 6 682 s₀ s_676 s_682 rfl orb_676 hop_676_682
private lemma orb_688 : iterGuardedStack stepStack 688 s₀ = some s_688 :=
  iterStack_trans_eq 682 6 688 s₀ s_682 s_688 rfl orb_682 hop_682_688
private lemma orb_694 : iterGuardedStack stepStack 694 s₀ = some s_694 :=
  iterStack_trans_eq 688 6 694 s₀ s_688 s_694 rfl orb_688 hop_688_694
private lemma orb_700 : iterGuardedStack stepStack 700 s₀ = some s_700 :=
  iterStack_trans_eq 694 6 700 s₀ s_694 s_700 rfl orb_694 hop_694_700
private lemma orb_706 : iterGuardedStack stepStack 706 s₀ = some s_706 :=
  iterStack_trans_eq 700 6 706 s₀ s_700 s_706 rfl orb_700 hop_700_706

private lemma orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨11, 37, s_11, s_37, by decide, by decide, by decide, orb_11, orb_37,
    by decide, by decide, by decide⟩

private lemma orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.L.length ∧
       12 ≤ guardedStackBitLen specL s_nd1.L ∧
       guardedStackBitLen specL s_nd1.L + 12 ≤ guardedStackBitLen specL s_nd2.L) :=
  ⟨18, 85, s_18, s_85, by decide, by decide, by decide, orb_18, orb_85,
    by decide, by decide, by decide⟩

private lemma orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.L10, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨94, s_94, s_95, by decide, orb_94, rfl,
    5, [(.L1, 3), (.L10, 1), (.L1, 3), (.L10, 4), (.L1, 0), (.L10, 0)], rfl, by decide, ⟨(.L10, 5), rfl⟩⟩

private lemma orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.RW, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨706, s_706, s_707, by decide, orb_706, rfl,
    3, [(.R1, 0)], rfl, by decide, ⟨(.RW, 3), rfl⟩⟩

private lemma orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mAL => exact ⟨1, s_1, by decide, orb_1, rfl⟩
  | mCR => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mCR3 => exact ⟨2, s_2, by decide, orb_2, rfl⟩
  | mEL => exact ⟨3, s_3, by decide, orb_3, rfl⟩
  | mFR => exact ⟨4, s_4, by decide, orb_4, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .L10, .RW,
    by decide, by decide, by decide, specL_word_inj, specR_word_inj,
    audit_modes, audit_toks, audit_modes_valid, evalStackCfg_inj,
    fun _ => Iff.rfl, audit_frame_hygiene,
    nd_truly_nowhere_dense,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s _ => coalesced_N s.L⟩,
    ⟨by decide, by decide, by decide, ⟨(1 : Fin 2), by decide, by decide⟩,
      fun s hv => coalesced_D ((evalValid_iff s).mp hv).2.1⟩,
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
  load_rle_machine% "1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` admits a verified `HasOneSidedWordStackReduction`. -/
theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target :=
  target_eq_target_tm ▸ has_one_sided_word_stack_reduction_tm

end BusyBeaver.M_1RBHHH_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF
