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
# Busy Beaver Machine `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` — `has_one_sided_word_stack_reduction` (`HasOneSidedWordStackReduction target_tm`)

This file imports shared trusted definitions from `BusyBeaver.Import`
and defines `target_tm` for `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`. Do not modify the trusted
definitions section or the goal theorem signature.
-/

@[expose] public section

open Mathlib Relation Nat Turing BusyBeaver

namespace BusyBeaver.M_1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LBHHH

-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Transition function for `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`. -/
def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.right)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 4, Stmt.write 1 Dir.left)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.right)
  | 2, 1 => some (some 3, Stmt.write 1 Dir.left)
  | 3, 0 => some (some 1, Stmt.write 0 Dir.left)
  | 3, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 4, 0 => some (some 5, Stmt.write 1 Dir.left)
  | 4, 1 => some (some 4, Stmt.write 0 Dir.right)
  | 5, 0 => some (some 1, Stmt.write 1 Dir.left)
  | 5, 1 => none

-- END TRUSTED DEFINITIONS

-- BEGIN EXPLORATORY DEFINITIONS AND LEMMAS

/-!
# Holdout `797:#45 / 608:#30` (`1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`) — Official One-Sided Word-Stack Reduction

Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm`
with ZERO dependency on `PriorGuarded` or extra options:
- **5 nullary control modes (`StackMode`, `5 ≤ 6`):** `mAR`, `mCL`, `mCL3`, `mER`, `mFL`.
- **1 cushion on `mCL3` (`[1, 1, 1]` on the dense side, `0` on all other modes).**
- **Dense word-stack alphabet (`3 ≤ 5`):** `L0 = [0]`, `L1 = [1]`, `LW = [0, 0, 0, 1]` (designated).
- **Nowhere-dense word-stack alphabet (`2 ≤ 5`, `NoFactor [0, 0, 1]`):** `R1 = [1]`, `R10 = [1, 0]` (designated).
- **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** sliding-window, head, and tail checks.
-/

-- ============================================================================
-- Section 1: Pure Symbolic `StackMode`, `TokL`, `TokR`, `guardSpec`, `stepStack`
-- ============================================================================

inductive StackMode
  | mAR
  | mCL
  | mCL3
  | mER
  | mFL
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  | LW
  deriving DecidableEq, Repr

inductive TokR
  | R1
  | R10
  deriving DecidableEq, Repr

-- ----- Isolated `guardSpec` subtree (ZERO reference to `stepStack` helpers) -----

def headOkL : StackMode → List (TokL × WordStackCountTag) → Bool
  | .mCL, (.L1, (c, _)) :: _ => c.val != 2 && c.val != 3
  | .mCL3, (.L1, (c, _)) :: _ => c.val == 0
  | _, _ => true

def headOkR : StackMode → List (TokR × WordStackCountTag) → Bool
  | _, [] => false
  | _, _ :: _ => true

def winOkL :
    (TokL × WordStackCountTag) → (TokL × WordStackCountTag) →
      Option (TokL × WordStackCountTag) → Bool
  | (.L0, _), (.L0, _), _ => false
  | (.L1, _), (.L1, _), _ => false
  | (.LW, _), (.LW, _), _ => false
  | (.L0, (c, _)), (.L1, _), _ => c.val == 0 || c.val == 1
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

def pushDW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.LW, d) :: rest => (.LW, d + n + 1) :: rest
  | n + 1, xs => (.LW, n) :: xs

def decD1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L1, d) :: rest

def decD0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L0, d) :: rest

def decDW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.LW, d) :: rest

def decN10 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R10, d) :: rest

def pushD0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, (.LW, d) :: rest => (.L0, n) :: (.LW, d) :: rest
  | n + 1, (.L1, d) :: rest =>
      if n + 1 < 3 then (.L0, n) :: (.L1, d) :: rest
      else if n + 1 = 3 then pushDW 1 (decD1 d rest)
      else (.L0, n - 3) :: pushDW 1 (decD1 d rest)
  | n + 1, (.L0, d) :: rest =>
      match rest with
      | (.L1, od) :: rest2 =>
          let tot := n + d + 2
          if tot < 3 then (.L0, tot - 1) :: (.L1, od) :: rest2
          else if tot = 3 then pushDW 1 (decD1 od rest2)
          else (.L0, tot - 4) :: pushDW 1 (decD1 od rest2)
      | _ => (.L0, n + d + 1) :: rest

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

def mkCL (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  match Ds with
  | (.L1, 2) :: rest => ⟨.mCL3, rest, Ns⟩
  | (.L1, 3) :: rest => ⟨.mCL3, (.L1, 0) :: rest, Ns⟩
  | _ => ⟨.mCL, Ds, Ns⟩

def consumeZeros (need : ℕ) : List (TokL × ℕ) → Option (List (TokL × ℕ))
  | [] => some []
  | (.L0, d) :: rest =>
      if Nat.ble need (d + 1) then
        let rem := d + 1 - need
        some (if rem == 0 then rest else (.L0, rem - 1) :: rest)
      else none
  | _ => none

def mkDAsweepOdd (k : ℕ) (rem_tail : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushD1 (4 * k) (pushD0 (4 * k - 1) (pushD1 1 rem_tail))

def mkDAsweepEven (k : ℕ) (rem_tail : List (TokL × ℕ)) : List (TokL × ℕ) :=
  pushD0 1 (pushD1 (4 * k + 1) (pushD0 (4 * k - 1) (pushD1 1 rem_tail)))

def stepCLOnes (n_ones : ℕ) (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    Option (GuardedStackState StackMode TokL TokR) :=
  if n_ones % 2 == 1 then
    let q := n_ones / 2
    let n1 := pushN10 q (pushN1 1 Ns)
    match Ds with
    | [] => some ⟨.mCL, [], pushN10 1 n1⟩
    | (.LW, d) :: ds2 =>
        some ⟨.mAR, pushD1 2 (decDW d ds2), pushN10 1 n1⟩
    | (.L0, 0) :: ds2 =>
        match ds2 with
        | (.LW, d2) :: ds3 =>
            some ⟨.mAR, (.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 ds3), pushN10 1 n1⟩
        | (.L1, 0) :: ds3 =>
            let n2 := pushN1 1 (pushN10 1 n1)
            match ds3 with
            | [] => some ⟨.mFL, [], n2⟩
            | (.L0, 0) :: ds4 => some ⟨.mFL, ds4, n2⟩
            | (.L0, 1) :: ds4 => some ⟨.mFL, (.L0, 0) :: ds4, n2⟩
            | (.L0, 2) :: ds4 => some (mkCL ds4 (pushN1 2 n2))
            | (.L0, d3 + 3) :: ds4 => some ⟨.mAR, pushD1 1 (decD0 d3 ds4), pushN1 2 n2⟩
            | (.LW, 0) :: ds4 => some (mkCL (pushD1 1 ds4) (pushN1 2 n2))
            | (.LW, d3 + 1) :: ds4 =>
                some ⟨.mAR, pushD1 2 (decDW d3 ds4), pushN10 1 (pushN1 3 n2)⟩
            | _ => none
        | (.L1, d2 + 1) :: ds3 =>
            some ⟨.mER, pushD0 1 (decD1 d2 ds3), pushN10 1 n1⟩
        | _ => none
    | (.L0, 1) :: ds2 => some (mkCL ds2 (pushN10 1 n1))
    | (.L0, d + 2) :: ds2 => some ⟨.mAR, pushD1 1 (decD0 d ds2), pushN10 1 n1⟩
    | _ => none
  else
    let q := n_ones / 2 - 1
    let n1 := pushN10 q (pushN1 1 Ns)
    match Ds with
    | [] => some ⟨.mER, [(.L0, 0), (.L1, 0)], n1⟩
    | (.L0, 0) :: ds2 => some ⟨.mER, pushD0 1 (pushD1 1 ds2), n1⟩
    | (.L0, d + 1) :: ds2 =>
        some ⟨.mER, (.L0, 0) :: (.L1, 0) :: (.L0, d) :: ds2, n1⟩
    | (.LW, d) :: ds2 =>
        some ⟨.mER, (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d ds2), n1⟩
    | _ => none

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAR =>
      match s.R with
      | [] => none
      | (.R1, dn) :: (.R10, 0) :: [] =>
          some (mkCL (pushD1 (dn + 3) s.L) [(.R10, 0)])
      | (.R1, dn) :: (.R10, 0) :: f :: ns2 =>
          some ⟨.mER, pushD0 1 (pushD1 (dn + 2) s.L), f :: ns2⟩
      | (.R1, dn) :: (.R10, e + 1) :: ns2 =>
          some ⟨.mFL, pushD0 2 (pushD1 (dn + 2) s.L), pushN1 1 (decN10 e ns2)⟩
      | (.R1, _) :: _ => none
      | (.R10, 0) :: [] =>
          some (mkCL (pushD1 2 s.L) [(.R10, 0)])
      | (.R10, 0) :: f :: ns =>
          some ⟨.mER, pushD0 1 (pushD1 1 s.L), f :: ns⟩
      | (.R10, 1) :: ns =>
          some ⟨.mFL, pushD0 2 (pushD1 1 s.L), pushN1 1 ns⟩
      | (.R10, dn' + 2) :: ns =>
          let k := dn' / 2 + 1
          match ns, s.L with
          | _ :: _, (.L1, 0) :: restD =>
              match consumeZeros (4 * k - 3) restD with
              | some rem_tail =>
                  if (dn' + 3) % 2 == 1 then
                    some ⟨.mAR, mkDAsweepOdd k rem_tail, ns⟩
                  else
                    some ⟨.mER, mkDAsweepEven k rem_tail, ns⟩
              | none =>
                  some ⟨.mFL, pushD0 2 (pushD1 1 s.L), pushN1 1 (decN10 (dn' + 1) ns)⟩
          | _, _ =>
              some ⟨.mFL, pushD0 2 (pushD1 1 s.L), pushN1 1 (decN10 (dn' + 1) ns)⟩
  | .mER =>
      match s.R with
      | [] => none
      | (.R1, dn) :: ns =>
          match s.L with
          | [] => some ⟨.mER, [], ns⟩
          | _ :: _ =>
              match ns with
              | (.R10, e) :: ns2 =>
                  some ⟨.mFL, pushD0 (dn + 2) s.L, pushN1 1 (decN10 e ns2)⟩
              | _ => none
      | (.R10, dn) :: ns =>
          match s.L with
          | [] => some ⟨.mCL, [], pushN1 3 (decN10 dn ns)⟩
          | _ :: _ => some ⟨.mFL, pushD0 1 s.L, pushN1 1 (decN10 dn ns)⟩
  | .mFL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 0)], pushN1 2 s.R⟩
      | (.L1, _) :: _ => none
      | (.LW, d) :: rest => some ⟨.mAR, pushD1 2 (decDW d rest), pushN1 2 s.R⟩
      | (.L0, 0) :: rest =>
          match rest with
          | (.LW, d2) :: rest2 =>
              some ⟨.mAR, (.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 rest2), pushN1 2 s.R⟩
          | (.L1, 0) :: rest2 =>
              match rest2 with
              | [] => some ⟨.mFL, [], pushN1 3 s.R⟩
              | (.L0, 0) :: rest3 => some ⟨.mFL, rest3, pushN1 3 s.R⟩
              | (.L0, 1) :: rest3 => some ⟨.mFL, (.L0, 0) :: rest3, pushN1 3 s.R⟩
              | (.L0, 2) :: rest3 => some (mkCL rest3 (pushN1 5 s.R))
              | (.L0, d3 + 3) :: rest3 => some ⟨.mAR, pushD1 1 (decD0 d3 rest3), pushN1 5 s.R⟩
              | (.LW, 0) :: rest3 => some (mkCL (pushD1 1 rest3) (pushN1 5 s.R))
              | (.LW, d3 + 1) :: rest3 =>
                  some ⟨.mAR, pushD1 2 (decDW d3 rest3), pushN10 1 (pushN1 6 s.R)⟩
              | _ => none
          | (.L1, d2 + 1) :: rest2 =>
              some ⟨.mER, pushD0 1 (decD1 d2 rest2), pushN1 2 s.R⟩
          | _ => none
      | (.L0, 1) :: rest => some (mkCL rest (pushN1 2 s.R))
      | (.L0, d + 2) :: rest => some ⟨.mAR, pushD1 1 (decD0 d rest), pushN1 2 s.R⟩
  | .mCL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 0)], s.R⟩
      | (.L0, d) :: rest => some ⟨.mAR, pushD1 1 (decD0 d rest), s.R⟩
      | (.LW, d) :: rest => some ⟨.mAR, (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d rest), s.R⟩
      | (.L1, d) :: rest => stepCLOnes (d + 1) rest s.R
  | .mCL3 =>
      match s.L with
      | [] => stepCLOnes 3 [] s.R
      | (.LW, d) :: rest =>
          match rest with
          | (.L1, d1 + 1) :: rest2 =>
              some ⟨.mCL, (.L1, d1 + 4) :: rest2, pushN1 (4 * (d + 1)) s.R⟩
          | _ =>
              some ⟨.mCL3, rest, pushN1 (4 * (d + 1)) s.R⟩
      | (.L1, d) :: rest => stepCLOnes (d + 4) rest s.R
      | (.L0, d) :: rest => stepCLOnes 3 ((.L0, d) :: rest) s.R

-- ============================================================================
-- Section 2: `specL`, `specR`, `evalStackCfg`, and `IsInOneSidedWordStackSystem`
-- ============================================================================

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .LW => [0, 0, 0, 1]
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
  | .mAR => true
  | .mCL => false
  | .mCL3 => false
  | .mER => true
  | .mFL => false

def modePfxL : StackMode → List (Fin 2)
  | .mCL3 => [1, 1, 1]
  | _ => []

def modePfxR (_ : StackMode) : List (Fin 2) := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => l {{0}}> r
  | .mCL => l <{{2}} r
  | .mCL3 => ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> l) <{{2}} r
  | .mER => l {{4}}> r
  | .mFL => l <{{5}} r

def IsInOneSidedWordStackSystem (cfg : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, evalOneSidedValid guardSpec s = true ∧ cfg = evalStackCfg s

-- ============================================================================
-- Section 3: Structural Validity Mirrors & `ListBlank` / `^` Algebra
-- ============================================================================

private def headD : StackMode → List (TokL × ℕ) → Bool
  | .mCL, (.L1, d) :: _ => decide (d ≠ 2 ∧ d ≠ 3)
  | .mCL3, (.L1, d) :: _ => decide (d = 0)
  | _, _ => true

private def validD : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.LW, _)] => true
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.LW, _) :: (.LW, _) :: _ => false
  | (.L0, d) :: (.L1, d₂) :: rest => decide (d < 2) && validD ((.L1, d₂) :: rest)
  | _ :: f :: rest => validD (f :: rest)

private def validN : List (TokR × ℕ) → Bool
  | [] => false
  | [(.R1, _)] => false
  | [(.R10, _)] => true
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R10, _) :: (.R10, _) :: _ => false
  | _ :: f :: rest => validN (f :: rest)

private lemma validD_tail : ∀ {f : TokL × ℕ} {rest : List (TokL × ℕ)},
    validD (f :: rest) = true → validD rest = true
  | _, [], _ => rfl
  | (.L0, _), (.L0, _) :: _, hv => by nomatch hv
  | (.L0, _), (.L1, _) :: _, hv => (Bool.and_eq_true _ _ |>.mp hv).2
  | (.L0, _), (.LW, _) :: _, hv => hv
  | (.L1, _), (.L1, _) :: _, hv => by nomatch hv
  | (.L1, _), (.L0, _) :: _, hv => hv
  | (.L1, _), (.LW, _) :: _, hv => hv
  | (.LW, _), (.LW, _) :: _, hv => by nomatch hv
  | (.LW, _), (.L0, _) :: _, hv => hv
  | (.LW, _), (.L1, _) :: _, hv => hv

private lemma validN_tail_cons : ∀ {f g : TokR × ℕ} {rest : List (TokR × ℕ)},
    validN (f :: g :: rest) = true → validN (g :: rest) = true
  | (.R1, _), (.R1, _), _, hv => by nomatch hv
  | (.R10, _), (.R10, _), _, hv => by nomatch hv
  | (.R1, _), (.R10, _), _, hv => hv
  | (.R10, _), (.R1, _), _, hv => hv

private lemma validN_ne_nil : ∀ {xs : List (TokR × ℕ)}, validN xs = true → xs ≠ []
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

private lemma checkWinTailD_eq : ∀ xs : List (TokL × ℕ),
    (checkWordStackWindows winOkL xs && checkWordStackTail tailOkL xs) = validD xs
  | [] => rfl
  | [(t, _)] => by cases t <;> rfl
  | [(t₁, d₁), (t₂, d₂)] => by
      cases t₁ with
      | L0 =>
          cases t₂ with
          | L0 | LW => rfl
          | L1 =>
              change (winOkL (.L0, tagWordStackCount d₁) (.L1, tagWordStackCount d₂) none && true) =
                (decide (d₁ < 2) && true)
              congr 1
              exact winTagD01_eq d₁
      | L1 => cases t₂ <;> rfl
      | LW => cases t₂ <;> rfl
  | (t₁, d₁) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      have ih := checkWinTailD_eq ((t₂, d₂) :: (t₃, d₃) :: rest)
      change ((winOkL (t₁, tagWordStackCount d₁) (t₂, tagWordStackCount d₂)
          (some (t₃, tagWordStackCount d₃)) &&
        checkWordStackWindows winOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) &&
        checkWordStackTail tailOkL ((t₂, d₂) :: (t₃, d₃) :: rest)) = _
      rw [Bool.and_assoc, ih]
      cases t₁ with
      | L0 =>
          cases t₂ with
          | L0 | LW => rfl
          | L1 =>
              rw [show (winOkL (.L0, tagWordStackCount d₁) (.L1, tagWordStackCount d₂)
                (some (t₃, tagWordStackCount d₃))) = decide (d₁ < 2) from winTagD01_eq d₁]
              rfl
      | L1 => cases t₂ <;> rfl
      | LW => cases t₂ <;> rfl

private lemma checkWinTailN_eq : ∀ xs : List (TokR × ℕ),
    (checkWordStackWindows winOkR xs && checkWordStackTail tailOkR xs) =
      match xs with | [] => true | _ => validN xs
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

private lemma evalOneSidedValid_eq (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = (headD s.mode s.L && validD s.L && validN s.R) := by
  have hD := checkWinTailD_eq s.L
  have hN := checkWinTailN_eq s.R
  have hdfa : evalOneSidedDfa trivialDfa s.mode s.R s.L = true := rfl
  have hhdD : headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = headD s.mode s.L := by
    cases s.mode with
    | mAR | mER | mFL => rfl
    | mCL =>
        cases s.L with
        | nil => rfl
        | cons f _ =>
            rcases f with ⟨t, d⟩
            cases t with
            | L0 | LW => rfl
            | L1 => exact headTag_CL_eq d
    | mCL3 =>
        cases s.L with
        | nil => rfl
        | cons f _ =>
            rcases f with ⟨t, d⟩
            cases t with
            | L0 | LW => rfl
            | L1 => exact headTag_CL3_eq d
  have hhdN : headOkR s.mode (s.R.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) = !(s.R.isEmpty) := by
    cases s.R <;> rfl
  change (headOkL s.mode (s.L.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) &&
    headOkR s.mode (s.R.take 2 |>.map fun f => (f.1, tagWordStackCount f.2)) &&
    checkWordStackWindows winOkL s.L &&
    checkWordStackWindows winOkR s.R &&
    checkWordStackTail tailOkL s.L &&
    checkWordStackTail tailOkR s.R &&
    evalOneSidedDfa trivialDfa s.mode s.R s.L) = (headD s.mode s.L && validD s.L && validN s.R)
  rw [hhdD, hhdN, hdfa]
  cases headD s.mode s.L <;> cases hsR : s.R with
  | nil => simp [validN]
  | cons f rs =>
      rw [hsR] at hN
      dsimp only at hN
      rw [← hD, ← hN]
      simp only [List.isEmpty_cons, Bool.not_false]
      cases checkWordStackWindows winOkL s.L <;> cases checkWordStackTail tailOkL s.L <;>
        cases checkWordStackWindows winOkR (f :: rs) <;> cases checkWordStackTail tailOkR (f :: rs) <;>
        rfl

private lemma evalValid_iff (s : GuardedStackState StackMode TokL TokR) :
    evalOneSidedValid guardSpec s = true ↔
      headD s.mode s.L = true ∧ validD s.L = true ∧ validN s.R = true := by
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

private lemma encD_nil : encGuardedHalf specL [] = default := rfl
private lemma encN_nil : encGuardedHalf specR [] = default := rfl

private lemma encD_cons_D0 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: xs) = (([0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encD_cons_D1 (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encD_cons_DW (d : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, d) :: xs) =
      (([0, 0, 0, 1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL xs := by
  change (([0, 0, 0, 1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specL xs = _; rw [Nat.one_mul]

private lemma encN_cons_N1 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R1, d) :: xs) = (([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encN_cons_N10 (d : ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R10, d) :: xs) = (([1, 0] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specR xs := by
  change (([1, 0] : List (Fin 2)) ^ (1 * d + 1)) +> encGuardedHalf specR xs = _; rw [Nat.one_mul]

private lemma encN_single_N10_0 :
    encGuardedHalf specR [(.R10, 0)] = (1 : Fin 2) >> (default : ListBlank (Fin 2)) := by
  rw [encN_cons_N10, encN_nil]
  change (1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)) = _
  rw [zero_cons_default]

private lemma blD_D0 (d : ℕ) : guardedFrameBitLen specL (.L0, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blD_D1 (d : ℕ) : guardedFrameBitLen specL (.L1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blD_DW (d : ℕ) : guardedFrameBitLen specL (.LW, d) = 4 * (d + 1) := by
  change 4 * (1 * d + 1) = 4 * (d + 1); omega
private lemma blN_N1 (d : ℕ) : guardedFrameBitLen specR (.R1, d) = d + 1 := by
  change 1 * (1 * d + 1) = d + 1; omega
private lemma blN_N10 (d : ℕ) : guardedFrameBitLen specR (.R10, d) = 2 * (d + 1) := by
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

private lemma merged_D : ∀ {xs : List (TokL × ℕ)}, validD xs = true → GuardedMergedFrames specL xs
  | [], _ => trivial
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_D (validD_tail hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma merged_N : ∀ {xs : List (TokR × ℕ)}, validN xs = true → GuardedMergedFrames specR xs
  | [], hv => by nomatch hv
  | [(_, _)], _ => fun h => nomatch h
  | (t₁, _) :: (t₂, _) :: _, hv => by
      refine ⟨(fun h => nomatch h), ?_, merged_N (validN_tail_cons hv)⟩
      intro _ heq; subst heq; cases t₁ <;> nomatch hv

private lemma noAdjStride0_D : ∀ xs : List (TokL × ℕ), NoAdjStride0 specL xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_D (f :: rest)⟩

private lemma noAdjStride0_N : ∀ xs : List (TokR × ℕ), NoAdjStride0 specR xs
  | [] => trivial
  | [_] => trivial
  | _ :: f :: rest => ⟨(fun h => nomatch h), noAdjStride0_N (f :: rest)⟩

private lemma noTripleCommute_D : ∀ {xs : List (TokL × ℕ)}, validD xs = true → NoTripleCommute specL xs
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
          | L1 => exact absurd h12 (by decide)
          | LW => exact absurd h12 (by decide)
      | L1 =>
          cases t₂ with
          | L0 => exact absurd h12 (by decide)
          | L1 => nomatch hv
          | LW => exact absurd h12 (by decide)
      | LW =>
          cases t₂ with
          | L0 => exact absurd h12 (by decide)
          | L1 => exact absurd h12 (by decide)
          | LW => nomatch hv

private lemma noTripleCommute_N : ∀ {xs : List (TokR × ℕ)}, validN xs = true → NoTripleCommute specR xs
  | [], hv => by nomatch hv
  | [_], _ => trivial
  | [_, _], _ => trivial
  | (t₁, _) :: (t₂, _) :: (_, _) :: _, hv => by
      refine ⟨?_, noTripleCommute_N (validN_tail_cons hv)⟩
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

private lemma no3Distinct_D : ∀ xs : List (TokL × ℕ), No3DistinctNonPrimGe2 specL xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_D ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma no3Distinct_N : ∀ xs : List (TokR × ℕ), No3DistinctNonPrimGe2 specR xs
  | (t₁, _) :: (t₂, d₂) :: (t₃, d₃) :: rest => by
      refine ⟨?_, no3Distinct_N ((t₂, d₂) :: (t₃, d₃) :: rest)⟩
      cases t₁ <;> cases t₂ <;> cases t₃ <;> decide
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial

private lemma anchored_D : ∀ {xs : List (TokL × ℕ)}, validD xs = true → GuardedAnchoredFrames specL xs
  | [], _ => trivial
  | [(t, _)], hv => by
      cases t with
      | L0 => nomatch hv
      | L1 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
      | LW => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
  | _ :: f :: rest, hv => by
      rw [GuardedAnchoredFrames_cons_cons]
      exact anchored_D (validD_tail hv)

private lemma anchored_N : ∀ {xs : List (TokR × ℕ)}, validN xs = true → GuardedAnchoredFrames specR xs
  | [], hv => by nomatch hv
  | [(t, _)], hv => by
      cases t with
      | R1 => nomatch hv
      | R10 => exact Or.inl ⟨1, by simp [specL, specR], by decide⟩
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

private lemma noAdjNonPrim_D : ∀ {xs : List (TokL × ℕ)}, validD xs = true → NoAdjNonPrimRawNonComm specL xs
  | [], _ => trivial
  | [_], _ => trivial
  | (.L0, _) :: (.L0, _) :: _, hv => by nomatch hv
  | (.L1, _) :: (.L1, _) :: _, hv => by nomatch hv
  | (.LW, _) :: (.LW, _) :: _, hv => by nomatch hv
  | (.L0, a) :: (.L1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specL.word .L0 ^ (specL.stride .L0 * a + specL.offset .L0) ++
          specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_1 a b hp
  | (.L0, a) :: (.LW, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specL.word .L0 ^ (specL.stride .L0 * a + specL.offset .L0) ++
          specL.word .LW ^ (specL.stride .LW * b + specL.offset .LW) =
          ([0] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([0] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_0_W a b hp
  | (.L1, a) :: (.L0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .L0 ^ (specL.stride .L0 * b + specL.offset .L0) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_0 a b hp
  | (.L1, a) :: (.LW, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specL.word .L1 ^ (specL.stride .L1 * a + specL.offset .L1) ++
          specL.word .LW ^ (specL.stride .LW * b + specL.offset .LW) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_W a b hp
  | (.LW, a) :: (.L0, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specL.word .LW ^ (specL.stride .LW * a + specL.offset .LW) ++
          specL.word .L0 ^ (specL.stride .L0 * b + specL.offset .L0) =
          ([0, 0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([0] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 0, 0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_W_0 a b hp
  | (.LW, a) :: (.L1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_D (validD_tail hv)⟩
      have h1 : specL.word .LW ^ (specL.stride .LW * a + specL.offset .LW) ++
          specL.word .L1 ^ (specL.stride .L1 * b + specL.offset .L1) =
          ([0, 0, 0, 1] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([0, 0, 0, 1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_W_1 a b hp

private lemma noAdjNonPrim_N : ∀ {xs : List (TokR × ℕ)}, validN xs = true → NoAdjNonPrimRawNonComm specR xs
  | [], hv => by nomatch hv
  | [_], _ => trivial
  | (.R1, _) :: (.R1, _) :: _, hv => by nomatch hv
  | (.R10, _) :: (.R10, _) :: _, hv => by nomatch hv
  | (.R1, a) :: (.R10, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_N (validN_tail_cons hv)⟩
      have h1 : specR.word .R1 ^ (specR.stride .R1 * a + specR.offset .R1) ++
          specR.word .R10 ^ (specR.stride .R10 * b + specR.offset .R10) =
          ([1] : List (Fin 2)) ^ (a + 1) ++ ([1, 0] : List (Fin 2)) ^ (b + 1) := by
        change ([1] : List (Fin 2)) ^ (1 * a + 1) ++ ([1, 0] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_1_10 a b hp
  | (.R10, a) :: (.R1, b) :: rest, hv => by
      refine ⟨fun ⟨_, hp⟩ => ?_, noAdjNonPrim_N (validN_tail_cons hv)⟩
      have h1 : specR.word .R10 ^ (specR.stride .R10 * a + specR.offset .R10) ++
          specR.word .R1 ^ (specR.stride .R1 * b + specR.offset .R1) =
          ([1, 0] : List (Fin 2)) ^ (a + 1) ++ ([1] : List (Fin 2)) ^ (b + 1) := by
        change ([1, 0] : List (Fin 2)) ^ (1 * a + 1) ++ ([1] : List (Fin 2)) ^ (1 * b + 1) = _
        rw [Nat.one_mul, Nat.one_mul]
      rw [h1] at hp; exact not_pp_10_1 a b hp

-- `takeNonTwPrefix` & `GuardedCoalescedWord`

private lemma takeNonTw_zero {Tok : Type} (spec : GuardedStackSpec (Fin 2) Tok)
    (tw : Tok) (xs : List (Tok × ℕ)) :
    takeNonTwPrefix spec tw xs 0 = [] := by
  cases xs <;> rfl

private lemma takeNonTw_DW (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.LW, d) :: rest) (f + 1) = [] := by
  change (if specL.word .LW ≠ specL.word .LW then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma takeNonTw_D1 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.L1, d) :: rest) (f + 1) =
      ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .LW rest
          (f + 1 - ((([1] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L1 * d + specL.offset .L1 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .LW ((.L1, d) :: rest) (f + 1) =
      if specL.word .L1 ≠ specL.word .LW then
        ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)) ++
          takeNonTwPrefix specL .LW rest
            (f + 1 - ((specL.word .L1 ^ (specL.stride .L1 * d + specL.offset .L1)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L1 ≠ specL.word .LW), he]; rfl

private lemma takeNonTw_D0 (d : ℕ) (rest : List (TokL × ℕ)) (f : ℕ) :
    takeNonTwPrefix specL .LW ((.L0, d) :: rest) (f + 1) =
      ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)) ++
        takeNonTwPrefix specL .LW rest
          (f + 1 - ((([0] : List (Fin 2)) ^ (d + 1)).take (f + 1)).length) := by
  have he : specL.stride .L0 * d + specL.offset .L0 = d + 1 := by change 1 * d + 1 = d + 1; omega
  have h0 : takeNonTwPrefix specL .LW ((.L0, d) :: rest) (f + 1) =
      if specL.word .L0 ≠ specL.word .LW then
        ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)) ++
          takeNonTwPrefix specL .LW rest
            (f + 1 - ((specL.word .L0 ^ (specL.stride .L0 * d + specL.offset .L0)).take (f + 1)).length)
      else [] := rfl
  rw [h0, if_pos (by decide : specL.word .L0 ≠ specL.word .LW), he]; rfl

private lemma takeNonTw_N10 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
    takeNonTwPrefix specR .R10 ((.R10, d) :: rest) (f + 1) = [] := by
  change (if specR.word .R10 ≠ specR.word .R10 then _ else []) = []
  rw [if_neg (fun h => h rfl)]

private lemma takeNonTw_N1 (d : ℕ) (rest : List (TokR × ℕ)) (f : ℕ) :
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

private lemma takeNonTw_D_no0001 : ∀ (xs : List (TokL × ℕ)) (fuel : ℕ),
    validD xs = true → No0001 (takeNonTwPrefix specL .LW xs fuel)
  | [], f, _ => by cases f <;> exact no0001_nil
  | _ :: _, 0, _ => no0001_nil
  | (.LW, _) :: _, _ + 1, _ => by rw [takeNonTw_DW]; exact no0001_nil
  | (.L1, d) :: rest, f + 1, hv => by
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
  | (.L0, d) :: rest, f + 1, hv => by
      rw [takeNonTw_D0]
      cases rest with
      | nil => nomatch hv
      | cons g rest2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | L0 => nomatch hv
          | LW =>
              have hnil : ∀ m, takeNonTwPrefix specL .LW ((.LW, dg) :: rest2) m = [] := by
                intro m; cases m with
                | zero => exact takeNonTw_zero _ _ _
                | succ _ => exact takeNonTw_DW _ _ _
              rw [hnil, List.append_nil]
              exact no0001_take (no0001_pow0 (d + 1)) (f + 1)
          | L1 =>
              have hd2 : d < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
              have hv1 : validD ((.L1, dg) :: rest2) = true := (Bool.and_eq_true _ _ |>.mp hv).2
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

private lemma coalesced_D : ∀ {xs : List (TokL × ℕ)},
    validD xs = true → GuardedCoalescedWord specL .LW xs
  | [], _ => trivial
  | f :: rest, hv => by
      refine ⟨?_, coalesced_D (validD_tail hv)⟩
      rintro ⟨p, q, hpq⟩
      have hno := takeNonTw_D_no0001 (f :: rest) (3 * (specL.word .LW).length) hv
      have hpow : (specL.word .LW ^ 2) = [(0 : Fin 2), 0, 0, 1, 0, 0, 0, 1] := rfl
      have get_eq : ∀ k, k < 4 →
          (takeNonTwPrefix specL .LW (f :: rest) (3 * (specL.word .LW).length))[p.length + k]? =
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

private lemma takeNonTw_N_no0 : ∀ (xs : List (TokR × ℕ)) (fuel : ℕ),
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

private lemma coalesced_N : ∀ (xs : List (TokR × ℕ)), GuardedCoalescedWord specR .R10 xs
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

private def validNTail : List (TokR × ℕ) → Prop
  | [] => True
  | xs => validN xs = true

private lemma validNTail_of_tail : ∀ {f : TokR × ℕ} {rest : List (TokR × ℕ)},
    validN (f :: rest) = true → validNTail rest
  | _, [], _ => trivial
  | _, _ :: _, hv => validN_tail_cons hv

private lemma validNTail_of_validN : ∀ {xs : List (TokR × ℕ)},
    validN xs = true → validNTail xs
  | [], _ => trivial
  | _ :: _, hv => hv

private lemma encD_head_zero_of_D0 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L0, d) :: xs)).head = 0 := by
  rw [encD_cons_D0, lb_pow_0_succ, ListBlank.head_cons]
private lemma encD_head_one_of_D1 (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.L1, d) :: xs)).head = 1 := by
  rw [encD_cons_D1, lb_pow_1_succ, ListBlank.head_cons]
private lemma encD_head_zero_of_DW (d : ℕ) (xs : List (TokL × ℕ)) :
    (encGuardedHalf specL ((.LW, d) :: xs)).head = 0 := by
  rw [encD_cons_DW, lb_pow_W_succ, ListBlank.head_cons]

private lemma encD_ne_default_of_valid_cons : ∀ {f : TokL × ℕ} {xs : List (TokL × ℕ)},
    validD (f :: xs) = true → encGuardedHalf specL (f :: xs) ≠ default
  | (.L1, _), _, _ => by
      intro heq
      have h0 := congrArg ListBlank.head heq
      rw [encD_head_one_of_D1, head_default] at h0; nomatch h0
  | (.LW, d), xs, _ => by
      intro heq
      rw [encD_cons_DW, lb_pow_W_succ] at heq
      have h3 := congrArg (fun t : ListBlank (Fin 2) => t.tail.tail.tail.head) heq
      simp only [ListBlank.tail_cons, ListBlank.head_cons, tail_default, head_default] at h3
      nomatch h3
  | (.L0, d), [], hv => by nomatch hv
  | (.L0, d), _ :: _, hv => by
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

private lemma encD_D1_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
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
              | LW => rw [encD_head_zero_of_DW] at hhd; nomatch hhd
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
              | LW => rw [encD_head_zero_of_DW] at hhd; nomatch hhd
      | succ d₂' =>
          rw [encD_cons_D1, encD_cons_D1] at heq
          change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have htail := (lb_cons_inj heq).2
          rw [← encD_cons_D1, ← encD_cons_D1] at htail
          have ⟨hd, hr⟩ := ih d₂' htail
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encD_eq_0001_absurd {xs : List (TokL × ℕ)} (hv : validD xs = true)
    (hnt : notHeadD .LW xs) (t : ListBlank (Fin 2))
    (heq : encGuardedHalf specL xs = (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> t) :
    False := by
  cases xs with
  | nil =>
      rw [encD_nil] at heq
      have h3 := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.tail.head) heq
      simp only [tail_default, head_default, ListBlank.tail_cons, ListBlank.head_cons] at h3; nomatch h3
  | cons g rest =>
      rcases g with ⟨tg, dg⟩
      cases tg with
      | LW => exact hnt rfl
      | L1 =>
          have h0 := congrArg ListBlank.head heq
          rw [encD_head_one_of_D1, ListBlank.head_cons] at h0; nomatch h0
      | L0 =>
          cases rest with
          | nil => nomatch hv
          | cons g2 rest2 =>
              rcases g2 with ⟨tg2, dg2⟩
              cases tg2 with
              | L0 => nomatch hv
              | L1 =>
                  have hd2 : dg < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                  match dg with
                  | 0 =>
                      rw [encD_cons_D0, lb_pow_0_succ, list_pow_zero, ListBlank.append_nil] at heq
                      have ht1 := (lb_cons_inj heq).2
                      have hhd := congrArg ListBlank.head ht1
                      rw [encD_head_one_of_D1, ListBlank.head_cons] at hhd; nomatch hhd
                  | 1 =>
                      rw [encD_cons_D0] at heq
                      change (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL ((.L1, dg2) :: rest2) = _ at heq
                      have hhd := congrArg (fun x : ListBlank (Fin 2) => x.tail.tail.head) heq
                      simp only [ListBlank.tail_cons, ListBlank.head_cons, encD_head_one_of_D1] at hhd
                      nomatch hhd
                  | _ + 2 => omega
              | LW =>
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

private lemma encD_D0_vs_DW_absurd {d₁ d₂ : ℕ} {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validD ((.L0, d₁) :: xs₁) = true)
    (heq : encGuardedHalf specL ((.L0, d₁) :: xs₁) = encGuardedHalf specL ((.LW, d₂) :: xs₂)) :
    False := by
  rw [encD_cons_DW, lb_pow_W_succ] at heq
  exact encD_eq_0001_absurd hv1 (fun h => nomatch h) _ heq

private lemma encD_DW_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (h1 : notHeadD .LW xs₁) (h2 : notHeadD .LW xs₂)
    (hv1 : validD xs₁ = true) (hv2 : validD xs₂ = true)
    (heq : encGuardedHalf specL ((.LW, d₁) :: xs₁) = encGuardedHalf specL ((.LW, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encD_cons_DW, encD_cons_DW, lb_pow_W_succ 0, lb_pow_W_succ 0, list_pow_zero] at heq
          exact ⟨rfl, (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2⟩
      | succ d₂' =>
          rw [encD_cons_DW, encD_cons_DW, lb_pow_W_succ 0, lb_pow_W_succ (d₂' + 1), list_pow_zero] at heq
          have ht := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
          change encGuardedHalf specL xs₁ =
            ((([0, 0, 0, 1] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at ht
          rw [lb_pow_W_succ] at ht
          exact False.elim (encD_eq_0001_absurd hv1 h1 _ ht)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encD_cons_DW, encD_cons_DW, lb_pow_W_succ (d₁' + 1), lb_pow_W_succ 0, list_pow_zero] at heq
          have ht := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
          change ((([0, 0, 0, 1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            encGuardedHalf specL xs₂ at ht
          rw [lb_pow_W_succ] at ht
          exact False.elim (encD_eq_0001_absurd hv2 h2 _ ht.symm)
      | succ d₂' =>
          rw [encD_cons_DW, encD_cons_DW, lb_pow_W_succ (d₁' + 1), lb_pow_W_succ (d₂' + 1)] at heq
          have ht := (lb_cons_inj (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2).2
          rw [← encD_cons_DW, ← encD_cons_DW] at ht
          have ⟨hd, hr⟩ := ih d₂' ht
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encD_D0_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokL × ℕ)}
    (hv1 : validD ((.L0, d₁) :: xs₁) = true) (hv2 : validD ((.L0, d₂) :: xs₂) = true)
    (heq : encGuardedHalf specL ((.L0, d₁) :: xs₁) = encGuardedHalf specL ((.L0, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D0, encD_cons_D0] at heq
          change (0 : Fin 2) >> encGuardedHalf specL xs₁ = (0 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          exact ⟨rfl, (lb_cons_inj heq).2⟩
      | succ d₂' =>
          rw [encD_cons_D0, encD_cons_D0] at heq
          change (0 : Fin 2) >> encGuardedHalf specL xs₁ =
            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have ht := (lb_cons_inj heq).2
          rw [← encD_cons_D0] at ht
          cases xs₁ with
          | nil => nomatch hv1
          | cons g₁ rest1 =>
              rcases g₁ with ⟨tg1, dg1⟩
              cases tg1 with
              | L0 => nomatch hv1
              | L1 =>
                  have hhd := congrArg ListBlank.head ht
                  rw [encD_head_one_of_D1, encD_head_zero_of_D0] at hhd; nomatch hhd
              | LW =>
                  have hv2' : validD ((.L0, d₂') :: xs₂) = true := by
                    cases xs₂ with
                    | nil => nomatch hv2
                    | cons g₂ _ =>
                        rcases g₂ with ⟨tg2, _⟩
                        cases tg2 with
                        | L0 => nomatch hv2
                        | LW => exact hv2
                        | L1 =>
                            have h2 : d₂' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv2).1
                            have hv2r := (Bool.and_eq_true _ _ |>.mp hv2).2
                            change (decide (d₂' < 2) && validD _) = true
                            rw [decide_eq_true (by omega), hv2r]; rfl
                  exact False.elim (encD_D0_vs_DW_absurd hv2' ht.symm)
  | succ d₁' ih =>
      cases d₂ with
      | zero =>
          rw [encD_cons_D0, encD_cons_D0] at heq
          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> encGuardedHalf specL xs₂ at heq
          have ht := (lb_cons_inj heq).2
          rw [← encD_cons_D0] at ht
          cases xs₂ with
          | nil => nomatch hv2
          | cons g₂ rest2 =>
              rcases g₂ with ⟨tg2, dg2⟩
              cases tg2 with
              | L0 => nomatch hv2
              | L1 =>
                  have hhd := congrArg ListBlank.head ht
                  rw [encD_head_zero_of_D0, encD_head_one_of_D1] at hhd; nomatch hhd
              | LW =>
                  have hv1' : validD ((.L0, d₁') :: xs₁) = true := by
                    cases xs₁ with
                    | nil => nomatch hv1
                    | cons g₁ _ =>
                        rcases g₁ with ⟨tg1, _⟩
                        cases tg1 with
                        | L0 => nomatch hv1
                        | LW => exact hv1
                        | L1 =>
                            have h1 : d₁' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv1).1
                            have hv1r := (Bool.and_eq_true _ _ |>.mp hv1).2
                            change (decide (d₁' < 2) && validD _) = true
                            rw [decide_eq_true (by omega), hv1r]; rfl
                  exact False.elim (encD_D0_vs_DW_absurd hv1' ht)
      | succ d₂' =>
          rw [encD_cons_D0, encD_cons_D0] at heq
          change (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL xs₁) =
            (0 : Fin 2) >> ((([0] : List (Fin 2)) ^ (d₂' + 1)) +> encGuardedHalf specL xs₂) at heq
          have ht := (lb_cons_inj heq).2
          rw [← encD_cons_D0, ← encD_cons_D0] at ht
          have hv1' : validD ((.L0, d₁') :: xs₁) = true := by
            cases xs₁ with
            | nil => nomatch hv1
            | cons g₁ _ =>
                rcases g₁ with ⟨tg1, _⟩
                cases tg1 with
                | L0 => nomatch hv1
                | LW => exact hv1
                | L1 =>
                    have h1 : d₁' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv1).1
                    have hv1r := (Bool.and_eq_true _ _ |>.mp hv1).2
                    change (decide (d₁' < 2) && validD _) = true
                    rw [decide_eq_true (by omega), hv1r]; rfl
          have hv2' : validD ((.L0, d₂') :: xs₂) = true := by
            cases xs₂ with
            | nil => nomatch hv2
            | cons g₂ _ =>
                rcases g₂ with ⟨tg2, _⟩
                cases tg2 with
                | L0 => nomatch hv2
                | LW => exact hv2
                | L1 =>
                    have h2 : d₂' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv2).1
                    have hv2r := (Bool.and_eq_true _ _ |>.mp hv2).2
                    change (decide (d₂' < 2) && validD _) = true
                    rw [decide_eq_true (by omega), hv2r]; rfl
          have ⟨hd, hr⟩ := ih d₂' hv1' hv2' ht
          exact ⟨congrArg Nat.succ hd, hr⟩

private lemma encD_inj : ∀ {xs₁ xs₂ : List (TokL × ℕ)},
    validD xs₁ = true → validD xs₂ = true →
    encGuardedHalf specL xs₁ = encGuardedHalf specL xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hv2, heq => absurd heq.symm (encD_ne_default_of_valid_cons hv2)
  | _ :: _, [], hv1, _, heq => absurd heq (encD_ne_default_of_valid_cons hv1)
  | (.L1, _) :: _, (.L0, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_one_of_D1, encD_head_zero_of_D0] at h; nomatch h
  | (.L1, _) :: _, (.LW, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_one_of_D1, encD_head_zero_of_DW] at h; nomatch h
  | (.L0, _) :: _, (.L1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_zero_of_D0, encD_head_one_of_D1] at h; nomatch h
  | (.LW, _) :: _, (.L1, _) :: _, _, _, heq => by
      have h := congrArg ListBlank.head heq; rw [encD_head_zero_of_DW, encD_head_one_of_D1] at h; nomatch h
  | (.L0, _) :: _, (.LW, _) :: _, hv1, _, heq => False.elim (encD_D0_vs_DW_absurd hv1 heq)
  | (.LW, _) :: _, (.L0, _) :: _, _, hv2, heq => False.elim (encD_D0_vs_DW_absurd hv2 heq.symm)
  | (.L1, d₁) :: rest₁, (.L1, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadD .L1 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => nomatch hv1 | L0 | LW => exact fun h => nomatch h
      have h2 : notHeadD .L1 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => nomatch hv2 | L0 | LW => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encD_D1_cancel d₁ d₂ h1 h2 heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]
  | (.LW, d₁) :: rest₁, (.LW, d₂) :: rest₂, hv1, hv2, heq => by
      have h1 : notHeadD .LW rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | LW => nomatch hv1 | L0 | L1 => exact fun h => nomatch h
      have h2 : notHeadD .LW rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | LW => nomatch hv2 | L0 | L1 => exact fun h => nomatch h
      have ⟨hd, hr⟩ := encD_DW_cancel d₁ d₂ h1 h2 (validD_tail hv1) (validD_tail hv2) heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]
  | (.L0, d₁) :: rest₁, (.L0, d₂) :: rest₂, hv1, hv2, heq => by
      have ⟨hd, hr⟩ := encD_D0_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encD_inj (validD_tail hv1) (validD_tail hv2) hr]

-- Disjointness between `mCL` (`0, 1, 2, ≥ 5` leading `1`s) and `mCL3` (`3, 4` leading `1`s)
private lemma encD_ne_pfx3_of_valid {D₁ D₂ : List (TokL × ℕ)}
    (hh1 : headD .mCL D₁ = true) (hv1 : validD D₁ = true)
    (hh2 : headD .mCL3 D₂ = true) (hv2 : validD D₂ = true)
    (heq : encGuardedHalf specL D₁ = (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL D₂) :
    False := by
  have encD_head_zero_of_noD1 : ∀ {xs : List (TokL × ℕ)}, notHeadD .L1 xs →
      (encGuardedHalf specL xs).head = 0 := by
    intro xs hno
    cases xs with
    | nil => rfl
    | cons f rest =>
        rcases f with ⟨t, d⟩
        cases t with
        | L1 => exact False.elim (hno rfl)
        | L0 => exact encD_head_zero_of_D0 d rest
        | LW => exact encD_head_zero_of_DW d rest
  cases D₁ with
  | nil =>
      rw [encD_nil] at heq
      have h0 := congrArg ListBlank.head heq
      rw [head_default, ListBlank.head_cons] at h0; nomatch h0
  | cons f₁ rest₁ =>
      rcases f₁ with ⟨t₁, d₁⟩
      cases t₁ with
      | L0 =>
          have h0 := congrArg ListBlank.head heq
          rw [encD_head_zero_of_D0, ListBlank.head_cons] at h0; nomatch h0
      | LW =>
          have h0 := congrArg ListBlank.head heq
          rw [encD_head_zero_of_DW, ListBlank.head_cons] at h0; nomatch h0
      | L1 =>
          have hno1 : notHeadD .L1 rest₁ := by
            cases rest₁ with
            | nil => trivial
            | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => nomatch hv1 | L0 | LW => exact fun h => nomatch h
          have hne23 : d₁ ≠ 2 ∧ d₁ ≠ 3 := decide_eq_true_eq.mp hh1
          match d₁ with
          | 0 =>
              rw [encD_cons_D1] at heq
              change (1 : Fin 2) >> encGuardedHalf specL rest₁ = _ at heq
              have hhd := congrArg ListBlank.head (lb_cons_inj heq).2
              rw [encD_head_zero_of_noD1 hno1, ListBlank.head_cons] at hhd; nomatch hhd
          | 1 =>
              rw [encD_cons_D1] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL rest₁ = _ at heq
              have hhd := congrArg ListBlank.head (lb_cons_inj (lb_cons_inj heq).2).2
              rw [encD_head_zero_of_noD1 hno1, ListBlank.head_cons] at hhd; nomatch hhd
          | 2 => exact False.elim (hne23.1 rfl)
          | 3 => exact False.elim (hne23.2 rfl)
          | d₁' + 4 =>
              rw [encD_cons_D1] at heq
              change (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >>
                  ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL rest₁) = _ at heq
              have ht3 := (lb_cons_inj (lb_cons_inj (lb_cons_inj heq).2).2).2
              cases D₂ with
              | nil =>
                  rw [encD_nil] at ht3
                  have h0 := congrArg ListBlank.head ht3
                  rw [ListBlank.head_cons, head_default] at h0; nomatch h0
              | cons f₂ rest₂ =>
                  rcases f₂ with ⟨t₂, d₂⟩
                  cases t₂ with
                  | L0 =>
                      have h0 := congrArg ListBlank.head ht3
                      rw [ListBlank.head_cons, encD_head_zero_of_D0] at h0; nomatch h0
                  | LW =>
                      have h0 := congrArg ListBlank.head ht3
                      rw [ListBlank.head_cons, encD_head_zero_of_DW] at h0; nomatch h0
                  | L1 =>
                      have hd2z : d₂ = 0 := decide_eq_true_eq.mp hh2
                      subst hd2z
                      have hno2 : notHeadD .L1 rest₂ := by
                        cases rest₂ with
                        | nil => trivial
                        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => nomatch hv2 | L0 | LW => exact fun h => nomatch h
                      rw [encD_cons_D1] at ht3
                      change (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d₁' + 1)) +> encGuardedHalf specL rest₁) =
                          (1 : Fin 2) >> encGuardedHalf specL rest₂ at ht3
                      have ht4 := (lb_cons_inj ht3).2
                      have hhd := congrArg ListBlank.head ht4
                      rw [lb_pow_1_succ, ListBlank.head_cons, encD_head_zero_of_noD1 hno2] at hhd
                      nomatch hhd

-- Nowhere-dense side injectivity

private lemma encN_head_one (f : TokR × ℕ) (xs : List (TokR × ℕ)) :
    (encGuardedHalf specR (f :: xs)).head = 1 := by
  rcases f with ⟨t, d⟩
  cases t with
  | R1 => rw [encN_cons_N1, lb_pow_1_succ, ListBlank.head_cons]
  | R10 => rw [encN_cons_N10, lb_pow_10_succ, ListBlank.head_cons]

private lemma encN_ne_default_of_cons (f : TokR × ℕ) (xs : List (TokR × ℕ)) :
    encGuardedHalf specR (f :: xs) ≠ default := by
  intro heq
  have h0 := congrArg ListBlank.head heq
  rw [encN_head_one, head_default] at h0; nomatch h0

private lemma encN_N1_vs_N10_absurd {d₁ d₂ : ℕ} {xs₁ xs₂ : List (TokR × ℕ)}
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

private lemma encN_N10_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
    (h1 : notHeadN .R10 xs₁) (h2 : notHeadN .R10 xs₂)
    (hv1 : validNTail xs₁) (hv2 : validNTail xs₂)
    (heq : encGuardedHalf specR ((.R10, d₁) :: xs₁) = encGuardedHalf specR ((.R10, d₂) :: xs₂)) :
    d₁ = d₂ ∧ encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ := by
  have hnot10 : ∀ {xs : List (TokR × ℕ)}, validNTail xs → notHeadN .R10 xs →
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
            | nil => change validN [(.R1, dg)] = true at hv; nomatch hv
            | cons g2 rest2 =>
                rcases g2 with ⟨tg2, dg2⟩
                cases tg2 with
                | R1 => change validN ((.R1, dg) :: (.R1, dg2) :: rest2) = true at hv; nomatch hv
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

private lemma encN_N1_cancel (d₁ d₂ : ℕ) {xs₁ xs₂ : List (TokR × ℕ)}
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

private lemma encN_inj_tail : ∀ {xs₁ xs₂ : List (TokR × ℕ)},
    validNTail xs₁ → validNTail xs₂ →
    encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], f :: _, _, _, heq => absurd heq.symm (encN_ne_default_of_cons f _)
  | f :: _, [], _, _, heq => absurd heq (encN_ne_default_of_cons f _)
  | (.R1, d₁) :: rest₁, (.R10, d₂) :: rest₂, hv1, _, heq => by
      change validN ((.R1, d₁) :: rest₁) = true at hv1
      exact False.elim (encN_N1_vs_N10_absurd hv1 heq)
  | (.R10, d₁) :: rest₁, (.R1, d₂) :: rest₂, _, hv2, heq => by
      change validN ((.R1, d₂) :: rest₂) = true at hv2
      exact False.elim (encN_N1_vs_N10_absurd hv2 heq.symm)
  | (.R1, d₁) :: rest₁, (.R1, d₂) :: rest₂, hv1, hv2, heq => by
      change validN ((.R1, d₁) :: rest₁) = true at hv1
      change validN ((.R1, d₂) :: rest₂) = true at hv2
      have ⟨hd, hr⟩ := encN_N1_cancel d₁ d₂ hv1 hv2 heq
      rw [hd, encN_inj_tail (validNTail_of_tail hv1) (validNTail_of_tail hv2) hr]
  | (.R10, d₁) :: rest₁, (.R10, d₂) :: rest₂, hv1, hv2, heq => by
      change validN ((.R10, d₁) :: rest₁) = true at hv1
      change validN ((.R10, d₂) :: rest₂) = true at hv2
      have h1 : notHeadN .R10 rest₁ := by
        cases rest₁ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => exact fun h => nomatch h | R10 => nomatch hv1
      have h2 : notHeadN .R10 rest₂ := by
        cases rest₂ with
        | nil => trivial
        | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | R1 => exact fun h => nomatch h | R10 => nomatch hv2
      have hv1t := validNTail_of_tail hv1
      have hv2t := validNTail_of_tail hv2
      have ⟨hd, hr⟩ := encN_N10_cancel d₁ d₂ h1 h2 hv1t hv2t heq
      rw [hd, encN_inj_tail hv1t hv2t hr]

private lemma encN_inj {xs₁ xs₂ : List (TokR × ℕ)}
    (hv1 : validN xs₁ = true) (hv2 : validN xs₂ = true)
    (heq : encGuardedHalf specR xs₁ = encGuardedHalf specR xs₂) : xs₁ = xs₂ := by
  have ht1 : validNTail xs₁ := by cases xs₁ with | nil => nomatch hv1 | cons _ _ => exact hv1
  have ht2 : validNTail xs₂ := by cases xs₂ with | nil => nomatch hv2 | cons _ _ => exact hv2
  exact encN_inj_tail ht1 ht2 heq

private lemma listblank_eq_of_head_tail {t₁ t₂ : ListBlank (Fin 2)}
    (hh : t₁.head = t₂.head) (ht : t₁.tail = t₂.tail) : t₁ = t₂ := by
  rw [← ListBlank.cons_head_tail t₁, ← ListBlank.cons_head_tail t₂, hh, ht]

private lemma evalStackCfg_inj :
    ∀ s₁ s₂, evalOneSidedValid guardSpec s₁ = true → evalOneSidedValid guardSpec s₂ = true →
      evalStackCfg s₁ = evalStackCfg s₂ → s₁ = s₂ := by
  intro ⟨m₁, D₁, N₁⟩ ⟨m₂, D₂, N₂⟩ hv1 hv2 heq
  have ⟨hhd1, hvD1, hvN1⟩ := (evalValid_iff _).mp hv1
  have ⟨hhd2, hvD2, hvN2⟩ := (evalValid_iff _).mp hv2
  dsimp only at hhd1 hvD1 hvN1 hhd2 hvD2 hvN2
  cases m₁ with
  | mAR =>
      cases m₂ with
      | mAR =>
          simp only [evalStackCfg] at heq
          have hD := congrArg (fun c => c.tape.left) heq
          have hN := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.right) heq)
          rw [encD_inj hvD1 hvD2 hD, encN_inj hvN1 hvN2 hN]
      | mCL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCL3 =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mER =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mCL =>
      cases m₂ with
      | mAR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCL =>
          simp only [evalStackCfg] at heq
          have hD := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.left) heq)
          have hN := congrArg (fun c => c.tape.right) heq
          rw [encD_inj hvD1 hvD2 hD, encN_inj hvN1 hvN2 hN]
      | mCL3 =>
          simp only [evalStackCfg] at heq
          have hD := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.left) heq)
          exact False.elim (encD_ne_pfx3_of_valid hhd1 hvD1 hhd2 hvD2 hD)
      | mER =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mCL3 =>
      cases m₂ with
      | mAR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCL =>
          simp only [evalStackCfg] at heq
          have hD := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.left) heq)
          exact False.elim (encD_ne_pfx3_of_valid hhd2 hvD2 hhd1 hvD1 hD.symm)
      | mCL3 =>
          simp only [evalStackCfg] at heq
          have hD3 := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.left) heq)
          have hD : encGuardedHalf specL D₁ = encGuardedHalf specL D₂ :=
            (lb_cons_inj (lb_cons_inj (lb_cons_inj hD3).2).2).2
          have hN := congrArg (fun c => c.tape.right) heq
          rw [encD_inj hvD1 hvD2 hD, encN_inj hvN1 hvN2 hN]
      | mER =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mER =>
      cases m₂ with
      | mAR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCL3 =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mER =>
          simp only [evalStackCfg] at heq
          have hD := congrArg (fun c => c.tape.left) heq
          have hN := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.right) heq)
          rw [encD_inj hvD1 hvD2 hD, encN_inj hvN1 hvN2 hN]
      | mFL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
  | mFL =>
      cases m₂ with
      | mAR =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCL =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mCL3 =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mER =>
          have hq := congrArg Cfg.q heq; simp [evalStackCfg] at hq
      | mFL =>
          simp only [evalStackCfg] at heq
          have hD := listblank_eq_of_head_tail (congrArg (fun c => c.tape.head) heq) (congrArg (fun c => c.tape.left) heq)
          have hN := congrArg (fun c => c.tape.right) heq
          rw [encD_inj hvD1 hvD2 hD, encN_inj hvN1 hvN2 hN]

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

private lemma isNStream_encN (xs : List (TokR × ℕ)) : IsNStream (encGuardedHalf specR xs) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | R1 => exact Or.inr ⟨_, by rw [encN_cons_N1, lb_pow_1_succ]⟩
      | R10 => exact Or.inr ⟨_, by rw [encN_cons_N10, lb_pow_10_succ]⟩

private lemma no001LB_encN : ∀ xs : List (TokR × ℕ), No001LB (encGuardedHalf specR xs)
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

private lemma validD_pushD1 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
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
          | LW => exact hv

private lemma headD1_pushD1 (n : ℕ) (xs : List (TokL × ℕ)) (hn : 1 ≤ n) :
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
          | LW => exact ⟨n', (.LW, d) :: rest, rfl⟩

private lemma encD_pushD1 (n : ℕ) (xs : List (TokL × ℕ)) :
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
          | LW => simp only [pushD1]; rw [encD_cons_D1]

private lemma blD_pushD1 (n : ℕ) (xs : List (TokL × ℕ)) :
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
          | LW => simp [pushD1, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D1]

private lemma huD_pushD1 (n : ℕ) (xs : List (TokL × ℕ)) :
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
          | LW =>
              refine Or.inl ⟨[], [(.L1, n')], (.LW, d) :: rest, rfl, rfl, rfl, ?_, rfl⟩
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

-- `pushDW`

private lemma headDW_pushDW_1 (xs : List (TokL × ℕ)) :
    ∃ w rest, pushDW 1 xs = (.LW, w) :: rest := by
  cases xs with
  | nil => exact ⟨0, [], rfl⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW => exact ⟨d + 1, rest, rfl⟩
      | L0 => exact ⟨0, (.L0, d) :: rest, rfl⟩
      | L1 => exact ⟨0, (.L1, d) :: rest, rfl⟩

private lemma validD_pushDW (n : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (pushDW n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW =>
              change validD ((.LW, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | L0 => exact hv
          | L1 => exact hv

private lemma encD_pushDW (n : ℕ) (xs : List (TokL × ℕ)) :
    encGuardedHalf specL (pushDW n xs) = (([0, 0, 0, 1] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushDW]; rw [encD_cons_DW, encD_nil]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW =>
              simp only [pushDW]; rw [encD_cons_DW, encD_cons_DW,
                show d + n' + 1 + 1 = (n' + 1) + (d + 1) by omega, list_pow_add, append_assoc_lb]
          | L0 => simp only [pushDW]; rw [encD_cons_DW]
          | L1 => simp only [pushDW]; rw [encD_cons_DW]

private lemma blD_pushDW (n : ℕ) (xs : List (TokL × ℕ)) :
    guardedStackBitLen specL (pushDW n xs) = 4 * n + guardedStackBitLen specL xs := by
  cases n with
  | zero => simp [pushDW]
  | succ n' =>
      cases xs with
      | nil => simp [pushDW, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW]
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW => simp [pushDW, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW]; omega
          | L0 => simp [pushDW, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW]
          | L1 => simp [pushDW, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW]

-- `decD1`, `decD0`, `decDW`, `decN10`

private lemma validD_decD1 (d : ℕ) {rest : List (TokL × ℕ)} (hv : validD ((.L1, d) :: rest) = true) :
    validD (decD1 d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encD_cons_D1_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d) :: rest) =
      (1 : Fin 2) >> encGuardedHalf specL (decD1 d rest) := by
  cases d with
  | zero => rw [encD_cons_D1]; rfl
  | succ _ => rw [encD_cons_D1, decD1, encD_cons_D1, lb_pow_1_succ]

private lemma blD_decD1_cons (d : ℕ) (rest : List (TokL × ℕ)) :
    1 + guardedStackBitLen specL (decD1 d rest) = guardedStackBitLen specL ((.L1, d) :: rest) := by
  cases d with
  | zero => change 1 + guardedStackBitLen specL rest = guardedFrameBitLen specL (.L1, 0) + guardedStackBitLen specL rest; rw [blD_D1]
  | succ d' =>
      change 1 + (guardedFrameBitLen specL (.L1, d') + guardedStackBitLen specL rest) =
        guardedFrameBitLen specL (.L1, d' + 1) + guardedStackBitLen specL rest
      simp only [blD_D1]; omega

private lemma validD_decD0 (d : ℕ) {rest : List (TokL × ℕ)} (hv : validD ((.L0, d) :: rest) = true) :
    validD (decD0 d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ d' =>
      cases rest with
      | nil => nomatch hv
      | cons g _ =>
          rcases g with ⟨tg, _⟩
          cases tg with
          | L0 => nomatch hv
          | LW => exact hv
          | L1 =>
              have h1 : d' + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
              have hvr := (Bool.and_eq_true _ _ |>.mp hv).2
              change (decide (d' < 2) && validD _) = true
              rw [decide_eq_true (by omega), hvr]; rfl

private lemma encD_cons_D0_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d) :: rest) =
      (0 : Fin 2) >> encGuardedHalf specL (decD0 d rest) := by
  cases d with
  | zero => rw [encD_cons_D0]; rfl
  | succ _ => rw [encD_cons_D0, decD0, encD_cons_D0, lb_pow_0_succ]

private lemma validD_decDW (d : ℕ) {rest : List (TokL × ℕ)} (hv : validD ((.LW, d) :: rest) = true) :
    validD (decDW d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encD_cons_DW_dec (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, d) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decDW d rest) := by
  cases d with
  | zero => rw [encD_cons_DW, lb_pow_W_succ]; rfl
  | succ _ => rw [encD_cons_DW, decDW, encD_cons_DW, lb_pow_W_succ]

private lemma validN_decN10 (d : ℕ) {rest : List (TokR × ℕ)} (hv : validN ((.R10, d) :: rest) = true) :
    validNTail (decN10 d rest) := by
  cases d with
  | zero => exact validNTail_of_tail hv
  | succ _ =>
      change validN ((.R10, _) :: rest) = true
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma validN_decN10_succ (d : ℕ) {rest : List (TokR × ℕ)}
    (hv : validN ((.R10, d + 1) :: rest) = true) :
    validNTail (decN10 d rest) :=
  validN_decN10 d (by cases rest with | nil => rfl | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv)

private lemma encN_cons_N10_dec (d : ℕ) (rest : List (TokR × ℕ)) :
    encGuardedHalf specR ((.R10, d) :: rest) =
      (1 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specR (decN10 d rest) := by
  cases d with
  | zero => rw [encN_cons_N10]; rfl
  | succ _ => rw [encN_cons_N10, decN10, encN_cons_N10, lb_pow_10_succ]

-- `pushD0`

private lemma validD_pushD0 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (pushD0 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => rfl
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW => exact hv
          | L1 =>
              by_cases hlt : n' + 1 < 3
              · change validD (if n' + 1 < 3 then (.L0, n') :: (.L1, d) :: rest else _) = true
                rw [if_pos hlt]
                change (decide (n' < 2) && validD ((.L1, d) :: rest)) = true
                rw [decide_eq_true (by omega), hv]; rfl
              · by_cases heq : n' + 1 = 3
                · change validD (if n' + 1 < 3 then _ else if n' + 1 = 3 then pushDW 1 (decD1 d rest) else _) = true
                  rw [if_neg hlt, if_pos heq]
                  exact validD_pushDW 1 (validD_decD1 d hv)
                · change validD (if n' + 1 < 3 then _ else if n' + 1 = 3 then _ else (.L0, n' - 3) :: pushDW 1 (decD1 d rest)) = true
                  rw [if_neg hlt, if_neg heq]
                  obtain ⟨w, r2, hw⟩ := headDW_pushDW_1 (decD1 d rest)
                  have hvw := validD_pushDW 1 (validD_decD1 d hv)
                  rw [hw] at hvw ⊢
                  exact hvw
          | L0 =>
              cases rest with
              | nil => nomatch hv
              | cons g rest2 =>
                  rcases g with ⟨tg, od⟩
                  cases tg with
                  | L0 => nomatch hv
                  | LW => exact hv
                  | L1 =>
                      have hd2 : d < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                      have hv1 : validD ((.L1, od) :: rest2) = true := (Bool.and_eq_true _ _ |>.mp hv).2
                      set tot := n' + d + 2
                      by_cases hlt : tot < 3
                      · change validD (if tot < 3 then (.L0, tot - 1) :: (.L1, od) :: rest2 else _) = true
                        rw [if_pos hlt]
                        change (decide (tot - 1 < 2) && validD ((.L1, od) :: rest2)) = true
                        rw [decide_eq_true (by omega), hv1]; rfl
                      · by_cases heq : tot = 3
                        · change validD (if tot < 3 then _ else if tot = 3 then pushDW 1 (decD1 od rest2) else _) = true
                          rw [if_neg hlt, if_pos heq]
                          exact validD_pushDW 1 (validD_decD1 od hv1)
                        · change validD (if tot < 3 then _ else if tot = 3 then _ else (.L0, tot - 4) :: pushDW 1 (decD1 od rest2)) = true
                          rw [if_neg hlt, if_neg heq]
                          obtain ⟨w, r3, hw⟩ := headDW_pushDW_1 (decD1 od rest2)
                          have hvw := validD_pushDW 1 (validD_decD1 od hv1)
                          rw [hw] at hvw ⊢
                          exact hvw

private lemma encD_pushD0_aux_D1 (m d : ℕ) (rest : List (TokL × ℕ)) :
    (([0] : List (Fin 2)) ^ (m + 3)) +> encGuardedHalf specL ((.L1, d) :: rest) =
      (([0] : List (Fin 2)) ^ m) +> encGuardedHalf specL (pushDW 1 (decD1 d rest)) := by
  rw [list_pow_add, append_assoc_lb, encD_pushDW, encD_cons_D1_dec]
  rfl

private lemma encD_pushD0 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    encGuardedHalf specL (pushD0 n xs) = (([0] : List (Fin 2)) ^ n) +> encGuardedHalf specL xs := by
  cases n with
  | zero => rfl
  | succ n' =>
      cases xs with
      | nil => simp only [pushD0, encD_nil]; exact (pow_0_add_default (n' + 1)).symm
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | LW => simp only [pushD0]; rw [encD_cons_D0]
          | L1 =>
              by_cases hlt : n' + 1 < 3
              · change encGuardedHalf specL (if n' + 1 < 3 then (.L0, n') :: (.L1, d) :: rest else _) = _
                rw [if_pos hlt, encD_cons_D0]
              · by_cases heq : n' + 1 = 3
                · change encGuardedHalf specL (if n' + 1 < 3 then _ else if n' + 1 = 3 then pushDW 1 (decD1 d rest) else _) = _
                  rw [if_neg hlt, if_pos heq]
                  have hn2 : n' + 1 = 0 + 3 := by omega
                  rw [hn2, encD_pushD0_aux_D1 0 d rest]; rfl
                · change encGuardedHalf specL (if n' + 1 < 3 then _ else if n' + 1 = 3 then _ else (.L0, n' - 3) :: pushDW 1 (decD1 d rest)) = _
                  rw [if_neg hlt, if_neg heq, encD_cons_D0, show n' + 1 = (n' - 2) + 3 by omega,
                    encD_pushD0_aux_D1 (n' - 2) d rest, show n' - 3 + 1 = n' - 2 by omega]
          | L0 =>
              cases rest with
              | nil => nomatch hv
              | cons g rest2 =>
                  rcases g with ⟨tg, od⟩
                  cases tg with
                  | L0 => nomatch hv
                  | LW =>
                      change encGuardedHalf specL ((.L0, n' + d + 1) :: (.LW, od) :: rest2) = _
                      rw [encD_cons_D0, encD_cons_D0, show n' + d + 1 + 1 = (n' + 1) + (d + 1) by omega,
                        list_pow_add, append_assoc_lb]
                  | L1 =>
                      set tot := n' + d + 2
                      by_cases hlt : tot < 3
                      · change encGuardedHalf specL (if tot < 3 then (.L0, tot - 1) :: (.L1, od) :: rest2 else _) = _
                        rw [if_pos hlt, encD_cons_D0, encD_cons_D0, show tot - 1 + 1 = (n' + 1) + (d + 1) by omega,
                          list_pow_add, append_assoc_lb]
                      · by_cases heq : tot = 3
                        · change encGuardedHalf specL (if tot < 3 then _ else if tot = 3 then pushDW 1 (decD1 od rest2) else _) = _
                          rw [if_neg hlt, if_pos heq, encD_cons_D0, ← append_assoc_lb, ← list_pow_add,
                            show (n' + 1) + (d + 1) = 0 + 3 by omega, encD_pushD0_aux_D1 0 od rest2]; rfl
                        · change encGuardedHalf specL (if tot < 3 then _ else if tot = 3 then _ else (.L0, tot - 4) :: pushDW 1 (decD1 od rest2)) = _
                          rw [if_neg hlt, if_neg heq, encD_cons_D0, encD_cons_D0, ← append_assoc_lb, ← list_pow_add,
                            show (n' + 1) + (d + 1) = (tot - 3) + 3 by omega,
                            encD_pushD0_aux_D1 (tot - 3) od rest2, show tot - 4 + 1 = tot - 3 by omega]

private lemma blD_pushD0_cons (n : ℕ) {f : TokL × ℕ} {rest : List (TokL × ℕ)}
    (hv : validD (f :: rest) = true) :
    guardedStackBitLen specL (pushD0 n (f :: rest)) = n + guardedStackBitLen specL (f :: rest) := by
  cases n with
  | zero => simp [pushD0]
  | succ n' =>
      rcases f with ⟨t, d⟩
      cases t with
      | LW => simp [pushD0, guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]
      | L1 =>
          by_cases hlt : n' + 1 < 3
          · change guardedStackBitLen specL (if n' + 1 < 3 then (.L0, n') :: (.L1, d) :: rest else _) = _
            rw [if_pos hlt]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]
          · by_cases heq : n' + 1 = 3
            · change guardedStackBitLen specL (if n' + 1 < 3 then _ else if n' + 1 = 3 then pushDW 1 (decD1 d rest) else _) = _
              rw [if_neg hlt, if_pos heq, blD_pushDW]
              have hdec := blD_decD1_cons d rest
              omega
            · change guardedStackBitLen specL (if n' + 1 < 3 then _ else if n' + 1 = 3 then _ else (.L0, n' - 3) :: pushDW 1 (decD1 d rest)) = _
              rw [if_neg hlt, if_neg heq]
              change guardedFrameBitLen specL (.L0, n' - 3) + guardedStackBitLen specL (pushDW 1 (decD1 d rest)) = _
              rw [blD_D0, blD_pushDW]
              have hdec := blD_decD1_cons d rest
              omega
      | L0 =>
          cases rest with
          | nil => nomatch hv
          | cons g rest2 =>
              rcases g with ⟨tg, od⟩
              cases tg with
              | L0 => nomatch hv
              | LW =>
                  change guardedStackBitLen specL ((.L0, n' + d + 1) :: (.LW, od) :: rest2) = _
                  simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
              | L1 =>
                  set tot := n' + d + 2
                  by_cases hlt : tot < 3
                  · change guardedStackBitLen specL (if tot < 3 then (.L0, tot - 1) :: (.L1, od) :: rest2 else _) = _
                    rw [if_pos hlt]; simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
                  · by_cases heq : tot = 3
                    · change guardedStackBitLen specL (if tot < 3 then _ else if tot = 3 then pushDW 1 (decD1 od rest2) else _) = _
                      rw [if_neg hlt, if_pos heq, blD_pushDW]
                      change _ = (n' + 1) + (guardedFrameBitLen specL (.L0, d) + guardedStackBitLen specL ((.L1, od) :: rest2))
                      rw [blD_D0]; have hdec := blD_decD1_cons od rest2; omega
                    · change guardedStackBitLen specL (if tot < 3 then _ else if tot = 3 then _ else (.L0, tot - 4) :: pushDW 1 (decD1 od rest2)) = _
                      rw [if_neg hlt, if_neg heq]
                      change guardedFrameBitLen specL (.L0, tot - 4) + guardedStackBitLen specL (pushDW 1 (decD1 od rest2)) =
                        (n' + 1) + (guardedFrameBitLen specL (.L0, d) + guardedStackBitLen specL ((.L1, od) :: rest2))
                      rw [blD_D0, blD_pushDW, blD_D0]; have hdec := blD_decD1_cons od rest2; omega

private lemma huD_pushDW_1_decD1 (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL ((.L1, d) :: rest) (pfx ++ pushDW 1 (decD1 d rest)) rd wr p ∧
      rd ≤ 1 ∧ wr ≤ guardedStackBitLen specL pfx + 4 ∧
      (p = true → rd = 1 ∧ wr = guardedStackBitLen specL pfx + 4) := by
  cases d with
  | zero =>
      cases rest with
      | nil =>
          refine ⟨1, guardedStackBitLen specL pfx + 4, false,
            Or.inl ⟨[(.L1, 0)], pfx ++ [(.LW, 0)], [], rfl, by simp [pushDW, decD1], rfl,
              by rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW], rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
      | cons g r2 =>
          rcases g with ⟨tg, dg⟩
          cases tg with
          | LW =>
              refine ⟨1, guardedStackBitLen specL pfx + 4, false,
                Or.inr ⟨[(.L1, 0)], pfx, .LW, dg, dg + 1, r2, rfl, rfl, by decide,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                  (decide_eq_false (by omega)).symm⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | L0 =>
              refine ⟨1, guardedStackBitLen specL pfx + 4, false,
                Or.inl ⟨[(.L1, 0)], pfx ++ [(.LW, 0)], (.L0, dg) :: r2, rfl,
                  by simp [pushDW, decD1], rfl,
                  by rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW], rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | L1 =>
              refine ⟨1, guardedStackBitLen specL pfx + 4, false,
                Or.inl ⟨[(.L1, 0)], pfx ++ [(.LW, 0)], (.L1, dg) :: r2, rfl,
                  by simp [pushDW, decD1], rfl,
                  by rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW], rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
  | succ d' =>
      refine ⟨1, guardedStackBitLen specL pfx + 4, decide (2 ≤ d' + 1),
        Or.inr ⟨[], pfx ++ [(.LW, 0)], .L1, d' + 1, d', rest, rfl,
          by simp [pushDW, decD1], by decide,
          by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL],
          by rw [bitLen_append]; simp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL],
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD0 (n : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    ∃ rd wr p, HalfUpdate specL xs (pushD0 n xs) rd wr p ∧
      rd ≤ 3 ∧ wr ≤ n + 3 ∧ (p = true → xs ≠ [] ∧ guardedStackBitLen specL xs < guardedStackBitLen specL (pushD0 n xs)) := by
  cases n with
  | zero => exact ⟨0, 0, false, hu_id specL xs, by omega, by omega, fun h => by nomatch h⟩
  | succ n' =>
      cases xs with
      | nil => exact ⟨0, 0, false, hu_id specL [], by omega, by omega, fun h => by nomatch h⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          have hbl_gt : guardedStackBitLen specL ((t, d) :: rest) <
              guardedStackBitLen specL (pushD0 (n' + 1) ((t, d) :: rest)) := by
            rw [blD_pushD0_cons (n' + 1) hv]; omega
          cases t with
          | LW =>
              refine ⟨0, n' + 1, false,
                Or.inl ⟨[], [(.L0, n')], (.LW, d) :: rest, rfl, rfl, rfl,
                  by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0], rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | L1 =>
              by_cases hlt : n' + 1 < 3
              · change ∃ rd wr p, HalfUpdate specL ((.L1, d) :: rest)
                    (if n' + 1 < 3 then (.L0, n') :: (.L1, d) :: rest else _) rd wr p ∧ _
                rw [if_pos hlt]
                refine ⟨0, n' + 1, false,
                  Or.inl ⟨[], [(.L0, n')], (.L1, d) :: rest, rfl, rfl, rfl,
                    by simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0], rfl⟩,
                  by omega, by omega, fun h => by nomatch h⟩
              · by_cases heq : n' + 1 = 3
                · change ∃ rd wr p, HalfUpdate specL ((.L1, d) :: rest)
                      (if n' + 1 < 3 then _ else if n' + 1 = 3 then pushDW 1 (decD1 d rest) else _) rd wr p ∧ _
                  rw [if_neg hlt, if_pos heq]
                  have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huD_pushDW_1_decD1 [] d rest
                  refine ⟨rd, wr, p, ?_, by omega, by simp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwr; omega, fun _ => ⟨List.cons_ne_nil _ _, hbl_gt⟩⟩
                  simpa using hhu
                · change ∃ rd wr p, HalfUpdate specL ((.L1, d) :: rest)
                      (if n' + 1 < 3 then _ else if n' + 1 = 3 then _ else (.L0, n' - 3) :: pushDW 1 (decD1 d rest)) rd wr p ∧ _
                  rw [if_neg hlt, if_neg heq]
                  have ⟨rd, wr, p, hhu, hrd, hwr, _⟩ := huD_pushDW_1_decD1 [(.L0, n' - 3)] d rest
                  have hblp : guardedStackBitLen specL [(.L0, n' - 3)] = n' - 2 := by
                    simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
                  rw [hblp] at hwr
                  refine ⟨rd, wr, p, hhu, by omega, by omega, fun _ => ⟨List.cons_ne_nil _ _, hbl_gt⟩⟩
          | L0 =>
              cases rest with
              | nil => nomatch hv
              | cons g rest2 =>
                  rcases g with ⟨tg, od⟩
                  cases tg with
                  | L0 => nomatch hv
                  | LW =>
                      refine ⟨0, n' + 1, false,
                        Or.inr ⟨[], [], .L0, d, n' + d + 1, (.LW, od) :: rest2, rfl, rfl, by decide,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, (decide_eq_false (by omega)).symm⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                  | L1 =>
                      have hd2 : d < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
                      set tot := n' + d + 2
                      by_cases hlt : tot < 3
                      · change ∃ rd wr p, HalfUpdate specL ((.L0, d) :: (.L1, od) :: rest2)
                            (if tot < 3 then (.L0, tot - 1) :: (.L1, od) :: rest2 else _) rd wr p ∧ _
                        rw [if_pos hlt]
                        refine ⟨0, n' + 1, false,
                          Or.inr ⟨[], [], .L0, d, tot - 1, (.L1, od) :: rest2, rfl, rfl, by decide,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL]; omega, (decide_eq_false (by omega)).symm⟩,
                          by omega, by omega, fun h => by nomatch h⟩
                      · by_cases heq : tot = 3
                        · change ∃ rd wr p, HalfUpdate specL ((.L0, d) :: (.L1, od) :: rest2)
                              (if tot < 3 then _ else if tot = 3 then pushDW 1 (decD1 od rest2) else _) rd wr p ∧ _
                          rw [if_neg hlt, if_pos heq]
                          have ⟨rd, wr, p, hhu0, hrd0, hwr0, _⟩ := huD_pushDW_1_decD1 [] od rest2
                          have hhu := hu_prepend specL [(.L0, d)] (by simpa using hhu0)
                          have hbl0 : guardedStackBitLen specL [(.L0, d)] = d + 1 := blD_D0 d
                          rw [hbl0] at hhu
                          simp only [guardedStackBitLen_nil, guardedStackBitLen_cons] at hwr0
                          refine ⟨(d + 1) + rd, wr, p, hhu, by omega, by omega, fun _ => ⟨List.cons_ne_nil _ _, hbl_gt⟩⟩
                        · change ∃ rd wr p, HalfUpdate specL ((.L0, d) :: (.L1, od) :: rest2)
                              (if tot < 3 then _ else if tot = 3 then _ else (.L0, tot - 4) :: pushDW 1 (decD1 od rest2)) rd wr p ∧ _
                          rw [if_neg hlt, if_neg heq]
                          have ⟨rd, wr, p, hhu0, hrd0, hwr0, _⟩ := huD_pushDW_1_decD1 [(.L0, tot - 4)] od rest2
                          have hhu := hu_prepend specL [(.L0, d)] hhu0
                          have hbl0 : guardedStackBitLen specL [(.L0, d)] = d + 1 := blD_D0 d
                          have hblp : guardedStackBitLen specL [(.L0, tot - 4)] = tot - 3 := by
                            simp [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0]; omega
                          rw [hbl0] at hhu
                          rw [hblp] at hwr0
                          refine ⟨(d + 1) + rd, wr, p, hhu, by omega, by omega, fun _ => ⟨List.cons_ne_nil _ _, hbl_gt⟩⟩

-- `pushN10`, `pushN1`

private lemma validN_pushN10 (n : ℕ) {xs : List (TokR × ℕ)} (hv : validN xs = true) :
    validN (pushN10 n xs) = true := by
  cases n with
  | zero => exact hv
  | succ n' =>
      cases xs with
      | nil => nomatch hv
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R10 =>
              change validN ((.R10, d + n' + 1) :: rest) = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R1 => exact hv

private lemma encN_pushN10 (n : ℕ) (xs : List (TokR × ℕ)) :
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

private lemma blN_pushN10 (n : ℕ) (xs : List (TokR × ℕ)) :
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

private lemma validN_pushN1_of_tail (n : ℕ) (hn : 1 ≤ n) {xs : List (TokR × ℕ)} (hv : validNTail xs) :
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
          | R1 =>
              change validN ((.R1, d + n' + 1) :: rest) = true
              cases rest with
              | nil => nomatch hv
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv
          | R10 => exact hv

private lemma encN_pushN1 (n : ℕ) (xs : List (TokR × ℕ)) :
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

private lemma blN_pushN1 (n : ℕ) (xs : List (TokR × ℕ)) :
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

private lemma blN_pushN1_ge (n : ℕ) (xs : List (TokR × ℕ)) :
    n + guardedStackBitLen specR xs ≤ guardedStackBitLen specR (pushN1 n xs) := by
  rw [blN_pushN1]; omega

private lemma huN_pushN1 (n : ℕ) (xs : List (TokR × ℕ)) :
    ∃ wr, HalfUpdate specR xs (pushN1 n xs) 0 wr false ∧ wr ≤ n + 1 := by
  cases n with
  | zero => exact ⟨0, hu_id specR xs, by omega⟩
  | succ n' =>
      cases xs with
      | nil =>
          cases n' with
          | zero => refine ⟨2, Or.inl ⟨[], [(.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩, by omega⟩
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

private lemma huN_prepend_pushN1 (n : ℕ) (hn : 1 ≤ n) (w : List (TokR × ℕ))
    (Ns : List (TokR × ℕ)) (hNs : Ns ≠ []) :
    HalfUpdate specR Ns (w ++ pushN1 n Ns) 0 (guardedStackBitLen specR w + n) false := by
  cases n with
  | zero => omega
  | succ n' =>
      cases Ns with
      | nil => exact False.elim (hNs rfl)
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | R1 =>
              refine Or.inr ⟨[], w, .R1, d, d + n' + 1, rest, rfl, rfl, by decide,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega, ?_, ?_⟩
              · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
              · exact (decide_eq_false (by omega)).symm
          | R10 =>
              refine Or.inl ⟨[], w ++ [(.R1, n')], (.R10, d) :: rest, rfl,
                by change w ++ ((.R1, n') :: (.R10, d) :: rest) = _; rw [List.append_assoc]; rfl,
                rfl, ?_, rfl⟩
              rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma pushN10_pushN1_eq (q : ℕ) (n : ℕ) (hn : 1 ≤ n) (Ns : List (TokR × ℕ)) (hNs : Ns ≠ []) :
    pushN10 q (pushN1 n Ns) = (match q with | 0 => [] | q' + 1 => [(.R10, q')]) ++ pushN1 n Ns := by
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

private lemma headD_mkCL {Ds : List (TokL × ℕ)} (hv : validD Ds = true) (Ns : List (TokR × ℕ)) :
    headD (mkCL Ds Ns).mode (mkCL Ds Ns).L = true := by
  cases Ds with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | LW => rfl
      | L1 =>
          match d with
          | 0 | 1 | d' + 4 => rfl
          | 2 =>
              change headD .mCL3 rest = true
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg with | L1 => nomatch hv | L0 | LW => rfl
          | 3 => rfl

private lemma validD_mkCL {Ds : List (TokL × ℕ)} (hv : validD Ds = true) (Ns : List (TokR × ℕ)) :
    validD (mkCL Ds Ns).L = true := by
  cases Ds with
  | nil => exact hv
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | LW => exact hv
      | L1 =>
          match d with
          | 0 | 1 | d' + 4 => exact hv
          | 2 => exact validD_tail hv
          | 3 =>
              cases rest with
              | nil => rfl
              | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma eval_mkCL (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    evalStackCfg (mkCL Ds Ns) = evalStackCfg ⟨.mCL, Ds, Ns⟩ := by
  cases Ds with
  | nil => rfl
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | LW => rfl
      | L1 =>
          match d with
          | 0 | 1 | d' + 4 => rfl
          | 2 =>
              simp only [mkCL, evalStackCfg, encD_cons_D1]
              rfl
          | 3 =>
              simp only [mkCL, evalStackCfg, encD_cons_D1]
              rfl

private lemma mkCL_fieldN (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    (mkCL Ds Ns).R = Ns := by
  cases Ds with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | LW => rfl
      | L1 =>
          match d with
          | 0 | 1 | 2 | 3 | _ + 4 => rfl

private lemma mkCL_fieldN_valid (ds : List (TokL × ℕ)) {Ns : List (TokR × ℕ)}
    (hv : validN Ns = true) : validN (mkCL ds Ns).R = true := by
  rw [mkCL_fieldN]; exact hv

private lemma eval_mkCL_eta (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    evalStackCfg ⟨(mkCL Ds Ns).mode, (mkCL Ds Ns).L, (mkCL Ds Ns).R⟩ =
      evalStackCfg ⟨.mCL, Ds, Ns⟩ :=
  eval_mkCL Ds Ns

private lemma consumeZeros_spec (need : ℕ) {xs ys : List (TokL × ℕ)} (hv : validD xs = true)
    (hc : consumeZeros need xs = some ys) :
    validD ys = true ∧
      encGuardedHalf specL xs = (([0] : List (Fin 2)) ^ need) +> encGuardedHalf specL ys := by
  cases xs with
  | nil =>
      simp only [consumeZeros] at hc
      cases Option.some.inj hc
      exact ⟨rfl, by rw [encD_nil, pow_0_add_default]⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 | LW => simp only [consumeZeros] at hc; nomatch hc
      | L0 =>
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
              have hv_dec : validD ((.L0, (d + 1 - need) - 1) :: rest) = true := by
                cases rest with
                | nil => nomatch hv
                | cons g r2 =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | L0 => nomatch hv
                    | LW => exact hv
                    | L1 =>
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

private lemma validD_mkDAsweepOdd (k : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (mkDAsweepOdd k xs) = true :=
  validD_pushD1 (4 * k) (validD_pushD0 (4 * k - 1) (validD_pushD1 1 hv))

private lemma validD_mkDAsweepEven (k : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    validD (mkDAsweepEven k xs) = true :=
  validD_pushD0 1 (validD_pushD1 (4 * k + 1) (validD_pushD0 (4 * k - 1) (validD_pushD1 1 hv)))

private lemma encD_mkDAsweepOdd (k : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    encGuardedHalf specL (mkDAsweepOdd k xs) =
      (([1] : List (Fin 2)) ^ (4 * k)) +>
        ((([0] : List (Fin 2)) ^ (4 * k - 1)) +>
          ((1 : Fin 2) >> encGuardedHalf specL xs)) := by
  rw [mkDAsweepOdd, encD_pushD1, encD_pushD0 (4 * k - 1) (validD_pushD1 1 hv), encD_pushD1]; rfl

private lemma encD_mkDAsweepEven (k : ℕ) {xs : List (TokL × ℕ)} (hv : validD xs = true) :
    encGuardedHalf specL (mkDAsweepEven k xs) =
      (0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * k + 1)) +>
        ((([0] : List (Fin 2)) ^ (4 * k - 1)) +>
          ((1 : Fin 2) >> encGuardedHalf specL xs))) := by
  have hv1 : validD (pushD1 (4 * k + 1) (pushD0 (4 * k - 1) (pushD1 1 xs))) = true :=
    validD_pushD1 (4 * k + 1) (validD_pushD0 (4 * k - 1) (validD_pushD1 1 hv))
  rw [mkDAsweepEven, encD_pushD0 1 hv1, encD_pushD1, encD_pushD0 (4 * k - 1) (validD_pushD1 1 hv), encD_pushD1]; rfl

private lemma blD_pushD0_pushD1_1 (m : ℕ) (xs : List (TokL × ℕ)) (hv : validD xs = true) :
    guardedStackBitLen specL (pushD0 m (pushD1 1 xs)) = m + 1 + guardedStackBitLen specL xs := by
  obtain ⟨a, r, hr⟩ := headD1_pushD1 1 xs (by omega)
  have hv1 := validD_pushD1 1 hv
  rw [hr] at hv1 ⊢
  rw [blD_pushD0_cons m hv1, ← hr, blD_pushD1]; omega

private lemma blD_mkDAsweepOdd (k : ℕ) (xs : List (TokL × ℕ)) (hv : validD xs = true) :
    guardedStackBitLen specL (mkDAsweepOdd k xs) = 4 * k + (4 * k - 1) + 1 + guardedStackBitLen specL xs := by
  rw [mkDAsweepOdd, blD_pushD1, blD_pushD0_pushD1_1 _ _ hv]; omega

private lemma blD_mkDAsweepEven (k : ℕ) (xs : List (TokL × ℕ)) (hv : validD xs = true) :
    guardedStackBitLen specL (mkDAsweepEven k xs) =
      1 + (4 * k + 1) + (4 * k - 1) + 1 + guardedStackBitLen specL xs := by
  have hv1 : validD (pushD0 (4 * k - 1) (pushD1 1 xs)) = true := validD_pushD0 _ (validD_pushD1 1 hv)
  obtain ⟨a, r, hr⟩ := headD1_pushD1 (4 * k + 1) (pushD0 (4 * k - 1) (pushD1 1 xs)) (by omega)
  have hv2 := validD_pushD1 (4 * k + 1) hv1
  rw [mkDAsweepEven]; rw [hr] at hv2 ⊢
  rw [blD_pushD0_cons 1 hv2, ← hr, blD_pushD1, blD_pushD0_pushD1_1 _ _ hv]; omega

-- Unified `HalfUpdate` for `A_sweep_odd` / `A_sweep_even`:
-- Given `consumeZeros (4*k - 3) restD = some rem`, splits cleanly across `restD` (`[]` / `(.D0, d) :: r` with `rem = 0` or `rem > 0`)!

private lemma pushDW_1_decD1_0_DW (dw : ℕ) (r : List (TokL × ℕ)) :
    pushDW 1 (decD1 0 ((.LW, dw) :: r)) = (.LW, dw + 1) :: r := rfl

private lemma pushDW_1_decD1_D0 (a : ℕ) (r : List (TokL × ℕ)) :
    pushDW 1 (decD1 0 ((.L0, a) :: r)) = (.LW, 0) :: (.L0, a) :: r := rfl

private lemma pushDW_1_decD1_succ_D1 (d1 : ℕ) (r : List (TokL × ℕ)) :
    pushDW 1 (decD1 (d1 + 1) r) = (.LW, 0) :: (.L1, d1) :: r := rfl

private lemma huD_asweep_odd (k : ℕ) (hk : 1 ≤ k) {restD rem : List (TokL × ℕ)}
    (hv : validD ((.L1, 0) :: restD) = true)
    (hc : consumeZeros (4 * k - 3) restD = some rem) :
    ∃ rd wr p, HalfUpdate specL ((.L1, 0) :: restD) (mkDAsweepOdd k rem) rd wr p ∧
      rd ≤ 4 * k ∧ wr ≤ 8 * k ∧
      (p = true → guardedStackBitLen specL ((.L1, 0) :: restD) <
        guardedStackBitLen specL (mkDAsweepOdd k rem)) := by
  have hvR : validD restD = true := validD_tail hv
  have hk_cases : k = 1 ∨ 2 ≤ k := by omega
  cases restD with
  | nil =>
      simp only [consumeZeros] at hc; cases Option.some.inj hc
      refine ⟨1, guardedStackBitLen specL (mkDAsweepOdd k []), false,
        Or.inl ⟨[(.L1, 0)], mkDAsweepOdd k [], [], rfl, by simp, rfl, rfl, rfl⟩,
        by omega, ?_, fun h => by nomatch h⟩
      rw [blD_mkDAsweepOdd k [] rfl]; change 4 * k + (4 * k - 1) + 1 + 0 ≤ 8 * k; omega
  | cons f r =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | L1 | LW => simp only [consumeZeros] at hc; nomatch hc
      | L0 =>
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
                  | L0 => nomatch hvR
                  | L1 =>
                      have hshape : ∃ pfx, mkDAsweepOdd k ((.L1, dg) :: r2) = pfx ++ (.L1, dg) :: r2 ∧
                          guardedStackBitLen specL pfx = 8 * k := by
                        rcases hk_cases with rfl | hk2
                        · refine ⟨[(.L1, 3), (.LW, 0)], rfl, by decide⟩
                        · refine ⟨[(.L1, 4 * k - 1), (.L0, 4 * k - 5), (.LW, 0)], ?_,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                          conv_lhs => rw [mkDAsweepOdd, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                          change pushD1 (4 * k) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                            (.L0, (4 * k - 2) - 3) :: pushDW 1 (decD1 (dg + 1) r2)) = _
                          rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_succ_D1,
                            show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                          conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega]
                          rfl
                      obtain ⟨pfx, hpfx, hblp⟩ := hshape
                      rw [hpfx]
                      refine ⟨4 * k - 2, 8 * k, false,
                        Or.inl ⟨[(.L1, 0), (.L0, df)], pfx, (.L1, dg) :: r2, rfl, rfl,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, hblp.symm, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                  | LW =>
                      have hshape : ∃ pfx, mkDAsweepOdd k ((.LW, dg) :: r2) = pfx ++ (.LW, dg + 1) :: r2 ∧
                          guardedStackBitLen specL pfx = 8 * k - 4 := by
                        rcases hk_cases with rfl | hk2
                        · refine ⟨[(.L1, 3)], rfl, by decide⟩
                        · refine ⟨[(.L1, 4 * k - 1), (.L0, 4 * k - 5)], ?_,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                          conv_lhs => rw [mkDAsweepOdd, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                          change pushD1 (4 * k) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                            (.L0, (4 * k - 2) - 3) :: pushDW 1 (decD1 0 ((.LW, dg) :: r2))) = _
                          rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_0_DW,
                            show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                          conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega]
                          rfl
                      obtain ⟨pfx, hpfx, hblp⟩ := hshape
                      rw [hpfx]
                      refine ⟨4 * k - 2, 8 * k, false,
                        Or.inr ⟨[(.L1, 0), (.L0, df)], pfx, .LW, dg, dg + 1, r2, rfl, rfl, by decide,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                          by rw [hblp, show dg + 1 - dg = 1 by omega]; dsimp [specL]; omega, (decide_eq_false (by omega)).symm⟩,
                        by omega, by omega, fun h => by nomatch h⟩
            · have hbeq : (df + 1 - (4 * k - 3) == 0) = false := by
                cases hb : (df + 1 - (4 * k - 3) == 0) with
                | false => rfl
                | true => exact False.elim (hrem (beq_iff_eq.mp hb))
              rw [hbeq, if_neg Bool.false_ne_true] at hc; cases Option.some.inj hc
              set a := df + 1 - (4 * k - 3) - 1
              have hdf_eq : df = a + (4 * k - 3) := by omega
              have hshape : ∃ pfx, mkDAsweepOdd k ((.L0, a) :: r) = pfx ++ (.L0, a) :: r ∧
                  guardedStackBitLen specL pfx = 8 * k := by
                rcases hk_cases with rfl | hk2
                · refine ⟨[(.L1, 3), (.LW, 0)], rfl, by decide⟩
                · refine ⟨[(.L1, 4 * k - 1), (.L0, 4 * k - 5), (.LW, 0)], ?_,
                    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                  conv_lhs => rw [mkDAsweepOdd, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                  change pushD1 (4 * k) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                    (.L0, (4 * k - 2) - 3) :: pushDW 1 (decD1 0 ((.L0, a) :: r))) = _
                  rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_D0,
                    show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                  conv_lhs => rw [show 4 * k = (4 * k - 1) + 1 by omega]
                  rfl
              obtain ⟨pfx, hpfx, hblp⟩ := hshape
              rw [hpfx]
              refine ⟨4 * k - 2, 8 * k, decide (a < df ∧ 2 ≤ df),
                Or.inr ⟨[(.L1, 0)], pfx, .L0, df, a, r, rfl, rfl, by decide,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                  by rw [hblp, show a - df = 0 by omega]; simp only [Nat.zero_mul, Nat.add_zero], rfl⟩,
                by omega, by omega, fun _ => ?_⟩
              rw [← hpfx, blD_mkDAsweepOdd k ((.L0, a) :: r) (by
                cases r with
                | nil => nomatch hvR
                | cons g r2 =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | L0 => nomatch hvR
                    | LW => exact hvR
                    | L1 =>
                        have hd2 : df < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hvR).1
                        have hvr := (Bool.and_eq_true _ _ |>.mp hvR).2
                        change (decide (a < 2) && validD _) = true
                        rw [decide_eq_true (by omega), hvr]; rfl)]
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
          · have hble : Nat.ble (4 * k - 3) (df + 1) = false := by
              cases hb : Nat.ble (4 * k - 3) (df + 1) with
              | false => rfl
              | true => exact False.elim (hle (Nat.ble_eq.mp hb))
            rw [hble] at hc; nomatch hc

private lemma huD_asweep_even (k : ℕ) (hk : 1 ≤ k) {restD rem : List (TokL × ℕ)}
    (hv : validD ((.L1, 0) :: restD) = true)
    (hc : consumeZeros (4 * k - 3) restD = some rem) :
    ∃ rd wr p, HalfUpdate specL ((.L1, 0) :: restD) (mkDAsweepEven k rem) rd wr p ∧
      rd ≤ 4 * k ∧ wr ≤ 8 * k + 2 ∧
      (p = true → guardedStackBitLen specL ((.L1, 0) :: restD) <
        guardedStackBitLen specL (mkDAsweepEven k rem)) := by
  have hvR : validD restD = true := validD_tail hv
  have hk_cases : k = 1 ∨ 2 ≤ k := by omega
  cases restD with
  | nil =>
      simp only [consumeZeros] at hc; cases Option.some.inj hc
      refine ⟨1, guardedStackBitLen specL (mkDAsweepEven k []), false,
        Or.inl ⟨[(.L1, 0)], mkDAsweepEven k [], [], rfl, by simp, rfl, rfl, rfl⟩,
        by omega, ?_, fun h => by nomatch h⟩
      rw [blD_mkDAsweepEven k [] rfl]; change 1 + (4 * k + 1) + (4 * k - 1) + 1 + 0 ≤ 8 * k + 2; omega
  | cons f r =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | L1 | LW => simp only [consumeZeros] at hc; nomatch hc
      | L0 =>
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
                  | L0 => nomatch hvR
                  | L1 =>
                      have hshape : ∃ pfx, mkDAsweepEven k ((.L1, dg) :: r2) = pfx ++ (.L1, dg) :: r2 ∧
                          guardedStackBitLen specL pfx = 8 * k + 2 := by
                        rcases hk_cases with rfl | hk2
                        · refine ⟨[(.L0, 0), (.L1, 4), (.LW, 0)], rfl, by decide⟩
                        · refine ⟨[(.L0, 0), (.L1, 4 * k), (.L0, 4 * k - 5), (.LW, 0)], ?_,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                          conv_lhs => rw [mkDAsweepEven, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                          change pushD0 1 (pushD1 (4 * k + 1) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                            (.L0, (4 * k - 2) - 3) :: pushDW 1 (decD1 (dg + 1) r2))) = _
                          rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_succ_D1,
                            show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                          rfl
                      obtain ⟨pfx, hpfx, hblp⟩ := hshape
                      rw [hpfx]
                      refine ⟨4 * k - 2, 8 * k + 2, false,
                        Or.inl ⟨[(.L1, 0), (.L0, df)], pfx, (.L1, dg) :: r2, rfl, rfl,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, hblp.symm, rfl⟩,
                        by omega, by omega, fun h => by nomatch h⟩
                  | LW =>
                      have hshape : ∃ pfx, mkDAsweepEven k ((.LW, dg) :: r2) = pfx ++ (.LW, dg + 1) :: r2 ∧
                          guardedStackBitLen specL pfx = 8 * k - 2 := by
                        rcases hk_cases with rfl | hk2
                        · refine ⟨[(.L0, 0), (.L1, 4)], rfl, by decide⟩
                        · refine ⟨[(.L0, 0), (.L1, 4 * k), (.L0, 4 * k - 5)], ?_,
                            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                          conv_lhs => rw [mkDAsweepEven, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                          change pushD0 1 (pushD1 (4 * k + 1) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                            (.L0, (4 * k - 2) - 3) :: pushDW 1 (decD1 0 ((.LW, dg) :: r2)))) = _
                          rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_0_DW,
                            show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                          rfl
                      obtain ⟨pfx, hpfx, hblp⟩ := hshape
                      rw [hpfx]
                      refine ⟨4 * k - 2, 8 * k + 2, false,
                        Or.inr ⟨[(.L1, 0), (.L0, df)], pfx, .LW, dg, dg + 1, r2, rfl, rfl, by decide,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                          by rw [hblp, show dg + 1 - dg = 1 by omega]; dsimp [specL]; omega, (decide_eq_false (by omega)).symm⟩,
                        by omega, by omega, fun h => by nomatch h⟩
            · have hbeq : (df + 1 - (4 * k - 3) == 0) = false := by
                cases hb : (df + 1 - (4 * k - 3) == 0) with
                | false => rfl
                | true => exact False.elim (hrem (beq_iff_eq.mp hb))
              rw [hbeq, if_neg Bool.false_ne_true] at hc; cases Option.some.inj hc
              set a := df + 1 - (4 * k - 3) - 1
              have hdf_eq : df = a + (4 * k - 3) := by omega
              have hshape : ∃ pfx, mkDAsweepEven k ((.L0, a) :: r) = pfx ++ (.L0, a) :: r ∧
                  guardedStackBitLen specL pfx = 8 * k + 2 := by
                rcases hk_cases with rfl | hk2
                · refine ⟨[(.L0, 0), (.L1, 4), (.LW, 0)], rfl, by decide⟩
                · refine ⟨[(.L0, 0), (.L1, 4 * k), (.L0, 4 * k - 5), (.LW, 0)], ?_,
                    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega⟩
                  conv_lhs => rw [mkDAsweepEven, show 4 * k - 1 = (4 * k - 2) + 1 by omega]
                  change pushD0 1 (pushD1 (4 * k + 1) (if (4 * k - 2) + 1 < 3 then _ else if (4 * k - 2) + 1 = 3 then _ else
                    (.L0, (4 * k - 2) - 3) :: pushDW 1 (decD1 0 ((.L0, a) :: r)))) = _
                  rw [if_neg (by omega), if_neg (by omega), pushDW_1_decD1_D0,
                    show 4 * k - 2 - 3 = 4 * k - 5 by omega]
                  rfl
              obtain ⟨pfx, hpfx, hblp⟩ := hshape
              rw [hpfx]
              refine ⟨4 * k - 2, 8 * k + 2, decide (a < df ∧ 2 ≤ df),
                Or.inr ⟨[(.L1, 0)], pfx, .L0, df, a, r, rfl, rfl, by decide,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega,
                  by rw [hblp, show a - df = 0 by omega]; simp only [Nat.zero_mul, Nat.add_zero], rfl⟩,
                by omega, by omega, fun _ => ?_⟩
              rw [← hpfx, blD_mkDAsweepEven k ((.L0, a) :: r) (by
                cases r with
                | nil => nomatch hvR
                | cons g r2 =>
                    rcases g with ⟨tg, _⟩
                    cases tg with
                    | L0 => nomatch hvR
                    | LW => exact hvR
                    | L1 =>
                        have hd2 : df < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hvR).1
                        have hvr := (Bool.and_eq_true _ _ |>.mp hvR).2
                        change (decide (a < 2) && validD _) = true
                        rw [decide_eq_true (by omega), hvr]; rfl)]
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega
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
    step target_tm ⟨some 0, ⟨1, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{0}}> R) := rfl
private lemma raw_B0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨0, L, R⟩⟩ = some (L <{{2}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_B1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 1, ⟨1, L, R⟩⟩ = some (L <{{4}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_C0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨0, L, R⟩⟩ = some (((1 : Fin 2) >> L) {{0}}> R) := rfl
private lemma raw_C1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 2, ⟨1, L, R⟩⟩ = some (L <{{3}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_D0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨0, L, R⟩⟩ = some (L <{{1}} ((0 : Fin 2) >> R)) := rfl
private lemma raw_D1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 3, ⟨1, L, R⟩⟩ = some (L <{{2}} ((0 : Fin 2) >> R)) := rfl
private lemma raw_E0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨0, L, R⟩⟩ = some (L <{{5}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_E1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 4, ⟨1, L, R⟩⟩ = some (((0 : Fin 2) >> L) {{4}}> R) := rfl
private lemma raw_F0 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨0, L, R⟩⟩ = some (L <{{1}} ((1 : Fin 2) >> R)) := rfl
private lemma raw_F1 (L R : ListBlank (Fin 2)) :
    step target_tm ⟨some 5, ⟨1, L, R⟩⟩ = none := rfl

-- Live elementary inductive sweeps

theorem sweep_AR_1 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((D) {{0}}> (((([1] : List (Fin 2)) ^ k) +> N))) [target_tm]⊢^{k}
      ((((([1] : List (Fin 2)) ^ k) +> D)) {{0}}> (N)) := by
  induction k generalizing D with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm ((D) {{0}}> (((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> N)))) =
          some ((((1 : Fin 2) >> D)) {{0}}> (((([1] : List (Fin 2)) ^ k) +> N))) := step_headR (raw_A1 _ _)
      have hcomp := mstep_cons h1 (ih ((1 : Fin 2) >> D))
      have hpow : ((([1] : List (Fin 2)) ^ k) +> ((1 : Fin 2) >> D)) =
          ((([1] : List (Fin 2)) ^ (k + 1)) +> D) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

theorem sweep_ER_1 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((D) {{4}}> (((([1] : List (Fin 2)) ^ k) +> N))) [target_tm]⊢^{k}
      ((((([0] : List (Fin 2)) ^ k) +> D)) {{4}}> (N)) := by
  induction k generalizing D with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm ((D) {{4}}> (((1 : Fin 2) >> ((([1] : List (Fin 2)) ^ k) +> N)))) =
          some ((((0 : Fin 2) >> D)) {{4}}> (((([1] : List (Fin 2)) ^ k) +> N))) := step_headR (raw_E1 _ _)
      have hcomp := mstep_cons h1 (ih ((0 : Fin 2) >> D))
      have hpow : ((([0] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> D)) =
          ((([0] : List (Fin 2)) ^ (k + 1)) +> D) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

theorem sweep_CL_11 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((((([1, 1] : List (Fin 2)) ^ k) +> D)) <{{2}} (N)) [target_tm]⊢^{2 * k}
      ((D) <{{2}} (((([0, 1] : List (Fin 2)) ^ k) +> N))) := by
  induction k generalizing N with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm ((((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D))) <{{2}} (N)) =
          some ((((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D))) <{{3}} (((1 : Fin 2) >> N))) := step_headL (raw_C1 _ _)
      have h2 : step target_tm ((((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D))) <{{3}} (((1 : Fin 2) >> N))) =
          some ((((([1, 1] : List (Fin 2)) ^ k) +> D)) <{{2}} (((0 : Fin 2) >> ((1 : Fin 2) >> N)))) := step_headL (raw_D1 _ _)
      have htail := ih ((0 : Fin 2) >> (1 : Fin 2) >> N)
      have hcomp := mstep_cons h1 (mstep_cons h2 htail)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hcomp
      have hpow : ((([0, 1] : List (Fin 2)) ^ k) +> ((0 : Fin 2) >> (1 : Fin 2) >> N)) =
          ((([0, 1] : List (Fin 2)) ^ (k + 1)) +> N) := by
        rw [list_pow_add, append_assoc_lb]; rfl
      rw [hpow] at hcomp
      exact hcomp

theorem sweep_DL_11 (k : ℕ) (D N : ListBlank (Fin 2)) :
    ((((([1, 1] : List (Fin 2)) ^ k) +> D)) <{{3}} (N)) [target_tm]⊢^{2 * k}
      ((D) <{{3}} (((([1, 0] : List (Fin 2)) ^ k) +> N))) := by
  induction k generalizing N with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have h1 : step target_tm ((((1 : Fin 2) >> (1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D))) <{{3}} (N)) =
          some ((((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D))) <{{2}} (((0 : Fin 2) >> N))) := step_headL (raw_D1 _ _)
      have h2 : step target_tm ((((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ k) +> D))) <{{2}} (((0 : Fin 2) >> N))) =
          some ((((([1, 1] : List (Fin 2)) ^ k) +> D)) <{{3}} (((1 : Fin 2) >> ((0 : Fin 2) >> N)))) := step_headL (raw_C1 _ _)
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
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_mCL3_DW_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{6} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs12 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs13 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_0 _)))))))

private lemma tm_mCL3_DW (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{14} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hc0 := tm_mCL3_DW_c0 D N
  have hc1 := tm_mCL3_DW_c1 D N
  have hcat := (mstep_add hc0 hc1)
  rw [show 8 + 6 = 14 by omega] at hcat
  exact hcat

private lemma tm_asweep_init34_c0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs6 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_init34_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  have hs10 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs11 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs14 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs15 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_init34_c2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs16 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs17 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs18 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs19 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs20 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs21 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs22 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs23 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_cons hs19 (mstep_cons hs20 (mstep_cons hs21 (mstep_cons hs22 (mstep_cons hs23 (mstep_0 _)))))))))

private lemma tm_asweep_init34_c3 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs24 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs25 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs26 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs27 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs28 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs29 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs30 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs31 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  exact (mstep_cons hs24 (mstep_cons hs25 (mstep_cons hs26 (mstep_cons hs27 (mstep_cons hs28 (mstep_cons hs29 (mstep_cons hs30 (mstep_cons hs31 (mstep_0 _)))))))))

private lemma tm_asweep_init34_c4 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{2} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs32 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs33 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs32 (mstep_cons hs33 (mstep_0 _)))

private lemma tm_asweep_init34 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{34} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hc0 := tm_asweep_init34_c0 D N
  have hc1 := tm_asweep_init34_c1 D N
  have hc2 := tm_asweep_init34_c2 D N
  have hc3 := tm_asweep_init34_c3 D N
  have hc4 := tm_asweep_init34_c4 D N
  have hcat := (mstep_add (mstep_add (mstep_add (mstep_add hc0 hc1) hc2) hc3) hc4)
  rw [show 8 + 8 + 8 + 8 + 2 = 34 by omega] at hcat
  exact hcat

private lemma tm_asweep_b1_2 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{2} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))

private lemma tm_asweep_b2_up4_c0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} N) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_b2_up4_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs12 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs13 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs14 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs15 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_b2_up4_c2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs16 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs17 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs18 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_0 _))))

private lemma tm_asweep_b2_up4 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{19} (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hc0 := tm_asweep_b2_up4_c0 D N
  have hc1 := tm_asweep_b2_up4_c1 D N
  have hc2 := tm_asweep_b2_up4_c2 D N
  have hcat := (mstep_add (mstep_add hc0 hc1) hc2)
  rw [show 8 + 8 + 3 = 19 by omega] at hcat
  exact hcat

private lemma tm_asweep_b2_up7_c0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} N) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_b2_up7_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs10 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs12 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs13 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs14 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs15 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_b2_up7_c2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs16 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs17 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs18 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_0 _))))

private lemma tm_asweep_b2_up7 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{19} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hc0 := tm_asweep_b2_up7_c0 D N
  have hc1 := tm_asweep_b2_up7_c1 D N
  have hc2 := tm_asweep_b2_up7_c2 D N
  have hcat := (mstep_add (mstep_add hc0 hc1) hc2)
  rw [show 8 + 8 + 3 = 19 by omega] at hcat
  exact hcat

private lemma tm_asweep_b3_turn4 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{4} (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _)))))

private lemma tm_asweep_b4_end7 (D N : ListBlank (Fin 2)) :
    ((D {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{7} (D <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (D {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs6 : step target_tm (((0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (D <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_0 _))))))))

private lemma tm_asweep_dp38_c0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs4 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs6 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs7 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_dp38_c1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs8 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs9 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs10 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs11 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  have hs14 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs15 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_dp38_c2 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs16 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs17 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs18 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs19 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs20 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs21 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs22 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs23 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_cons hs19 (mstep_cons hs20 (mstep_cons hs21 (mstep_cons hs22 (mstep_cons hs23 (mstep_0 _)))))))))

private lemma tm_asweep_dp38_c3 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs24 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs25 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs26 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs27 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs28 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs29 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs30 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs31 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  exact (mstep_cons hs24 (mstep_cons hs25 (mstep_cons hs26 (mstep_cons hs27 (mstep_cons hs28 (mstep_cons hs29 (mstep_cons hs30 (mstep_cons hs31 (mstep_0 _)))))))))

private lemma tm_asweep_dp38_c4 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{6} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs32 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs33 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs34 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs35 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs36 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs37 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs32 (mstep_cons hs33 (mstep_cons hs34 (mstep_cons hs35 (mstep_cons hs36 (mstep_cons hs37 (mstep_0 _)))))))

private lemma tm_asweep_dp38 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{38} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hc0 := tm_asweep_dp38_c0 D N
  have hc1 := tm_asweep_dp38_c1 D N
  have hc2 := tm_asweep_dp38_c2 D N
  have hc3 := tm_asweep_dp38_c3 D N
  have hc4 := tm_asweep_dp38_c4 D N
  have hcat := (mstep_add (mstep_add (mstep_add (mstep_add hc0 hc1) hc2) hc3) hc4)
  rw [show 8 + 8 + 8 + 8 + 6 = 38 by omega] at hcat
  exact hcat

private lemma tm_asweep_odd_1_c0 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs6 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))

private lemma tm_asweep_odd_1_c1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs8 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs9 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D1 _ _)
  have hs10 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs11 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs12 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs13 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs14 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs15 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  exact (mstep_cons hs8 (mstep_cons hs9 (mstep_cons hs10 (mstep_cons hs11 (mstep_cons hs12 (mstep_cons hs13 (mstep_cons hs14 (mstep_cons hs15 (mstep_0 _)))))))))

private lemma tm_asweep_odd_1_c2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{8} (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs16 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs17 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs18 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs19 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs20 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs21 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs22 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs23 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  exact (mstep_cons hs16 (mstep_cons hs17 (mstep_cons hs18 (mstep_cons hs19 (mstep_cons hs20 (mstep_cons hs21 (mstep_cons hs22 (mstep_cons hs23 (mstep_0 _)))))))))

private lemma tm_asweep_odd_1_c3 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{2} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> N))) := by
  have hs24 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs25 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  exact (mstep_cons hs24 (mstep_cons hs25 (mstep_0 _)))

private lemma tm_asweep_odd_1 (D N : ListBlank (Fin 2)) :
    ((((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{26} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> N))) := by
  have hc0 := tm_asweep_odd_1_c0 D N
  have hc1 := tm_asweep_odd_1_c1 D N
  have hc2 := tm_asweep_odd_1_c2 D N
  have hc3 := tm_asweep_odd_1_c3 D N
  have hcat := (mstep_add (mstep_add (mstep_add hc0 hc1) hc2) hc3)
  rw [show 8 + 8 + 8 + 2 = 26 by omega] at hcat
  exact hcat

private lemma tm_asweep_even_suf4 (D N : ListBlank (Fin 2)) :
    ((D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{4} (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _)))))

theorem sweep_CL3_W (k : ℕ) (D N : ListBlank (Fin 2)) :
    (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ k) +> D)) <{{2}} (N)) [target_tm]⊢^{14 * k}
      (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} (((([1] : List (Fin 2)) ^ (4 * k)) +> N))) := by
  induction k generalizing N with
  | zero => exact mstep_0 _
  | succ k ih =>
      rw [list_pow_succ_left, append_assoc_lb]
      have hstep : (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ k) +> D)) <{{2}} (N)) [target_tm]⊢^{14} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0, 0, 0, 1] : List (Fin 2)) ^ k) +> D)) <{{2}} (((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) :=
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
    (((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ (m + 1) ++ ([0] : List (Fin 2)) ^ 4) +> D) <{{2}} (((([1] : List (Fin 2)) ^ (4 * m)) +> N))) [target_tm]⊢^{52 + 22 * m} (((([1] : List (Fin 2)) ^ (4 * m + 4) ++ ([0] : List (Fin 2)) ^ (4 * m + 7) ++ [(1 : Fin 2)]) +> D) {{0}}> (((1 : Fin 2) >> N))) := by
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
      ((a >> X) <{{(4 : Fin 6)}} Y) = (X {{(4 : Fin 6)}}> (a >> Y)) := by
    intro a X Y; rw [headLeft_cons, headRight_cons]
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
    (((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ 7) +> D) <{{2}} ((([1] : List (Fin 2)) ^ (4 * m) ++ [(0 : Fin 2), 1, 0, 1]) +> N)) [target_tm]⊢^{42 + 22 * m} (((([1] : List (Fin 2)) ^ (4 * m + 5) ++ ([0] : List (Fin 2)) ^ (4 * m + 3) ++ [(1 : Fin 2), 0, 0, 0]) +> D) <{{2}} (((([1] : List (Fin 2)) ^ 4) +> N))) := by
  rw [append_assoc_lb, append_assoc_lb, append_assoc_lb]
  have h1 := tm_asweep_b1_2 ((([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ 7) +> D) (([1] : List (Fin 2)) ^ (4 * m) +> ([(0 : Fin 2), 1, 0, 1] +> N))
  rw [append_assoc_lb] at h1
  have h2 := sweep_CL3_W m (([0] : List (Fin 2)) ^ 7 +> D) ((0 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (4 * m) +> ([(0 : Fin 2), 1, 0, 1] +> N)))
  have h3 := tm_asweep_b2_up7 D (([1] : List (Fin 2)) ^ (4 * m) +> ((0 : Fin 2) >> (1 : Fin 2) >> (([1] : List (Fin 2)) ^ (4 * m) +> ([(0 : Fin 2), 1, 0, 1] +> N))))
  rw [show (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([0] : List (Fin 2)) ^ 7) +> D) =
    (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D from rfl] at h2
  have h123 := mstep_add (mstep_add h1 h2) h3
  have hflip : ∀ (a : Fin 2) (X Y : ListBlank (Fin 2)),
      ((a >> X) <{{(4 : Fin 6)}} Y) = (X {{(4 : Fin 6)}}> (a >> Y)) := by
    intro a X Y; rw [headLeft_cons, headRight_cons]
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
    (((([1] : List (Fin 2)) ^ (4 * k + 1) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D) <{{2}} (N)) [target_tm]⊢^{4 * k + 38} (((([1] : List (Fin 2)) ^ 5 ++ [(0 : Fin 2), 0, 0, 1] ++ ([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2)]) +> D) <{{2}} ((([1] : List (Fin 2)) ^ 4 ++ ([0, 1] : List (Fin 2)) ^ (2 * k - 4)) +> N)) := by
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
      (((([1] : List (Fin 2)) ^ (4 * m + 1) ++ ([0] : List (Fin 2)) ^ (4 * m - 1) ++ [(1 : Fin 2)]) +> D) <{{2}} (N)) [target_tm]⊢^{34 * 2 ^ m - 22 * m - 46} (((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m) +> D) <{{2}} (((([1] : List (Fin 2)) ^ (4 * (m - 1))) +> N)))) :
    ∀ s m, 1 ≤ s → 1 ≤ m → m + s ≤ M + 1 → ∀ D N : ListBlank (Fin 2),
      (((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ (4 * s + 3) ++ [(1 : Fin 2)]) +> D) <{{2}} ((([1] : List (Fin 2)) ^ (4 * m) ++ ([0, 1] : List (Fin 2)) ^ (2 * s)) +> N)) [target_tm]⊢^{34 * 2 ^ (m + s) - 34 * 2 ^ (m + 1) + 22 * m + 46 - 4 * s} (((([1] : List (Fin 2)) ^ (4 * (m + s) + 1) ++ ([0] : List (Fin 2)) ^ (4 * (m + s) - 1) ++ [(1 : Fin 2), 0, 0, 0, 1]) +> D) <{{2}} (((([1] : List (Fin 2)) ^ 4) +> N))) := by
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
    (((([1] : List (Fin 2)) ^ (4 * k + 1) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D) <{{2}} (N)) [target_tm]⊢^{34 * 2 ^ (k - 1) - 22} (((([1] : List (Fin 2)) ^ (4 * k - 3) ++ ([0] : List (Fin 2)) ^ (4 * k - 5) ++ [(1 : Fin 2), 0, 0, 0, 1]) +> D) <{{2}} (((([1] : List (Fin 2)) ^ 4) +> N))) := by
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
              (((([1] : List (Fin 2)) ^ (4 * m + 1) ++ ([0] : List (Fin 2)) ^ (4 * m - 1) ++ [(1 : Fin 2)]) +> D₁) <{{2}} (N₁))
                [target_tm]⊢^{34 * 2 ^ m - 22 * m - 46}
              (((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m) +> D₁) <{{2}} (((([1] : List (Fin 2)) ^ (4 * (m - 1))) +> N₁))) := by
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
    (((([1] : List (Fin 2)) ^ (4 * m + 1) ++ ([0] : List (Fin 2)) ^ (4 * m - 1) ++ [(1 : Fin 2)]) +> D) <{{2}} (N)) [target_tm]⊢^{34 * 2 ^ m - 22 * m - 46} (((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m) +> D) <{{2}} (((([1] : List (Fin 2)) ^ (4 * (m - 1))) +> N))) := by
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
    (((([1] : List (Fin 2)) ^ 5 ++ ([0, 0, 0, 1] : List (Fin 2)) ^ m ++ ([0] : List (Fin 2)) ^ (4 * (s + 1))) +> D) <{{2}} ((([1] : List (Fin 2)) ^ (4 * m) ++ ([0, 1] : List (Fin 2)) ^ (2 * s)) +> N)) [target_tm]⊢^{34 * 2 ^ (m + s + 1) - 34 * 2 ^ (m + 1) + 22 * m + 34 - 4 * s} (((([1] : List (Fin 2)) ^ (4 * (m + s + 1)) ++ ([0] : List (Fin 2)) ^ (4 * (m + s + 1) - 1) ++ [(1 : Fin 2)]) +> D) {{0}}> (((1 : Fin 2) >> N))) := by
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
    ((((1 : Fin 2) >> (([0] : List (Fin 2)) ^ (4 * k - 3) +> D))) {{0}}> ((([1, 0] : List (Fin 2)) ^ (2 * k + 1) +> ((1 : Fin 2) >> N)))) [target_tm]⊢^{34 * 2 ^ k - 4 * k - 38} (((([1] : List (Fin 2)) ^ (4 * k) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D) {{0}}> (((1 : Fin 2) >> N))) := by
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
    ((((1 : Fin 2) >> (([0] : List (Fin 2)) ^ (4 * k - 3) +> D))) {{0}}> ((([1, 0] : List (Fin 2)) ^ (2 * k + 2) +> ((1 : Fin 2) >> N)))) [target_tm]⊢^{34 * 2 ^ k - 4 * k - 34} ((((0 : Fin 2) >> ((([1] : List (Fin 2)) ^ (4 * k + 1) ++ ([0] : List (Fin 2)) ^ (4 * k - 1) ++ [(1 : Fin 2)]) +> D))) {{4}}> (((1 : Fin 2) >> N))) := by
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
    ((D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) ∧
    GSFinalStepDir target_tm (D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))) 3 Dir.left := by
  have hs0 : step target_tm (D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) := step_headR (raw_A1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (default : ListBlank (Fin 2)))) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  have hm_pre : multiStep target_tm (D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (default : ListBlank (Fin 2)))) 2 = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> (default : ListBlank (Fin 2))), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mAR_10_cons (D N : ListBlank (Fin 2)) :
    ((D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{4} (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _)))))

private lemma tm_mAR_10_10 (D N : ListBlank (Fin 2)) :
    ((D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) [target_tm]⊢^{6} (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) 6 Dir.left := by
  have hs0 : step target_tm (D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_A1 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hm_pre : multiStep target_tm (D {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) 5 = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_0 _))))))), ⟨(((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mER_N1_tail (D N : ListBlank (Fin 2)) :
    ((D {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) [target_tm]⊢^{2} (((0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (D {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) 2 Dir.left := by
  have hs0 : step target_tm (D {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hm_pre : multiStep target_tm (D {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) 1 = some (((0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_0 _))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_0 _))), ⟨(((0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mER_N10_emptyD (N : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) [target_tm]⊢^{4} ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) 4 Dir.left := by
  have hs0 : step target_tm ((default : ListBlank (Fin 2)) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) {{4}}> ((0 : Fin 2) >> N)) := by
    have h : step target_tm ((default : ListBlank (Fin 2)) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) = _ := step_headR (raw_E1 _ _)
    rw [zero_cons_default] at h; exact h
  have hs1 : step target_tm ((default : ListBlank (Fin 2)) {{4}}> ((0 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hs2 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := raw_F0 _ _
  have hs3 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := raw_B0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) 3 = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mER_N10_consD (D N : ListBlank (Fin 2)) :
    ((D {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) [target_tm]⊢^{2} (((0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (D {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) 2 Dir.left := by
  have hs0 : step target_tm (D {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) := step_headR (raw_E1 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> N)) := step_headR (raw_E0 _ _)
  have hm_pre : multiStep target_tm (D {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) 1 = some (((0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_0 _))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_0 _))), ⟨(((0 : Fin 2) >> D) {{4}}> ((0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headRight_cons]; rfl

private lemma tm_mFL_empty (N : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{5}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{5}} N) 3 Dir.right := by
  have hs0 : step target_tm ((default : ListBlank (Fin 2)) <{{5}} N) = some ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> N)) := raw_F0 _ _
  have hs1 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((1 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := raw_B0 _ _
  have hs2 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := raw_C0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) <{{5}} N) 2 = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mFL_DW (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 3 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 2 = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mFL_D0_ge2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 3 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 2 = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mFL_D0_1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{2} (D <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) = some (((0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (D <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))

private lemma tm_mFL_D0_0_DW (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 3 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 2 = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mFL_D0_0_D1_ge1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} (((0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 3 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 2 = some (((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mFL_D0_0_D1_0_empty (N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} N) [target_tm]⊢^{3} ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{5}} N) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((1 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := raw_E0 _ _
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))

private lemma tm_mFL_D0_0_D1_0_D0_0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{3} (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))

private lemma tm_mFL_D0_0_D1_0_D0_2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{5} (D <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (D <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))

private lemma tm_mFL_D0_0_D1_0_D0_ge3 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{6} (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 6 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} N) 5 = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_0 _))))))), ⟨(((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mFL_D0_0_D1_0_DW_0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{5} (((1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))

private lemma tm_mFL_D0_0_D1_0_DW_ge1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) [target_tm]⊢^{9} (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 9 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs6 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs8 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} N) 8 = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_cons hs8 (mstep_0 _)))))))))), ⟨(((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mCL_empty (N : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{2}} N) [target_tm]⊢^{1} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> N)) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{2}} N) 1 Dir.right := by
  have hs0 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} N) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> N) := raw_C0 _ _
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) <{{2}} N) 0 = some ((default : ListBlank (Fin 2)) <{{2}} N) :=
    rfl
  refine ⟨(mstep_cons hs0 (mstep_0 _)), ⟨((default : ListBlank (Fin 2)) <{{2}} N), hm_pre, ?_⟩⟩
  rfl

private lemma tm_mCL_D0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{1} (((1 : Fin 2) >> D) {{0}}> N)) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> D) <{{2}} N) 1 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> D) <{{2}} N) = some (((1 : Fin 2) >> D) {{0}}> N) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> D) <{{2}} N) 0 = some (((0 : Fin 2) >> D) <{{2}} N) :=
    rfl
  refine ⟨(mstep_cons hs0 (mstep_0 _)), ⟨(((0 : Fin 2) >> D) <{{2}} N), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_mCL_DW (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) [target_tm]⊢^{1} (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> N)) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) 1 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> N) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) 0 = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N) :=
    rfl
  refine ⟨(mstep_cons hs0 (mstep_0 _)), ⟨(((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} N), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_DL_odd_empty (N : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{3}} N) [target_tm]⊢^{2} ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have hs0 : step target_tm ((default : ListBlank (Fin 2)) <{{3}} N) = some ((default : ListBlank (Fin 2)) <{{1}} ((0 : Fin 2) >> N)) := raw_D0 _ _
  have hs1 : step target_tm ((default : ListBlank (Fin 2)) <{{1}} ((0 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := raw_B0 _ _
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))

private lemma tm_DL_odd_DW (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) 3 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) 2 = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_DL_odd_D0_ge2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) 3 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) 2 = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_DL_odd_D0_1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{2} (D <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) = some (((0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (D <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))

private lemma tm_DL_odd_D0_0_DW (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{3} (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) 3 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) 2 = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_DL_odd_D0_0_D1_ge1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{3} (((0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) 3 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) 2 = some (((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _)))), ⟨(((1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_DL_odd_D0_0_D1_0_empty (N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} N) [target_tm]⊢^{3} ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{3}} N) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{1}} ((0 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm ((default : ListBlank (Fin 2)) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some ((default : ListBlank (Fin 2)) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := raw_E0 _ _
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))

private lemma tm_DL_odd_D0_0_D1_0_D0_0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{3} (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (D <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))

private lemma tm_DL_odd_D0_0_D1_0_D0_2 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{5} (D <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (D <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))

private lemma tm_DL_odd_D0_0_D1_0_D0_ge3 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{6} (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) 6 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs5 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> D) <{{3}} N) 5 = some (((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_0 _))))))), ⟨(((0 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_DL_odd_D0_0_D1_0_DW_0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{5} (((1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_0 _))))))

private lemma tm_DL_odd_D0_0_D1_0_DW_ge1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) [target_tm]⊢^{9} (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) 9 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B1 _ _)
  have hs2 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_E0 _ _)
  have hs3 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{5}} ((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_F0 _ _)
  have hs4 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs5 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C1 _ _)
  have hs6 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} ((1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_D0 _ _)
  have hs7 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{1}} ((0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_B0 _ _)
  have hs8 : step target_tm (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{3}} N) 8 = some (((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_0 _)))))))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_cons hs4 (mstep_cons hs5 (mstep_cons hs6 (mstep_cons hs7 (mstep_cons hs8 (mstep_0 _)))))))))), ⟨(((0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_CL_even_empty (N : ListBlank (Fin 2)) :
    (((default : ListBlank (Fin 2)) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{4} (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{4}}> ((1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm ((default : ListBlank (Fin 2)) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) 4 Dir.right := by
  have hs0 : step target_tm ((default : ListBlank (Fin 2)) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := raw_C0 _ _
  have hs1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{4}} ((1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{4}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) {{4}}> ((1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm ((default : ListBlank (Fin 2)) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) 3 = some (((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{4}} ((1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{4}} ((1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_CL_even_D0_0 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{4} (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) 4 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) 3 = some (((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_CL_even_D0_ge1 (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{4} (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) 4 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) 3 = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_CL_even_DW (D N : ListBlank (Fin 2)) :
    ((((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) [target_tm]⊢^{4} (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N))) ∧
    GSFinalStepDir target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) 4 Dir.right := by
  have hs0 : step target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) := step_headL (raw_C0 _ _)
  have hs1 : step target_tm (((1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{0}}> ((0 : Fin 2) >> (1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) := step_headR (raw_A0 _ _)
  have hs2 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{1}}> ((1 : Fin 2) >> N)) = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) := step_headR (raw_B1 _ _)
  have hs3 : step target_tm (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) = some (((0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) {{4}}> ((1 : Fin 2) >> N)) := step_headL (raw_E1 _ _)
  have hm_pre : multiStep target_tm (((0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{2}} ((0 : Fin 2) >> (1 : Fin 2) >> N)) 3 = some (((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)) :=
    (mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_0 _))))
  refine ⟨(mstep_cons hs0 (mstep_cons hs1 (mstep_cons hs2 (mstep_cons hs3 (mstep_0 _))))), ⟨(((1 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> D) <{{4}} ((1 : Fin 2) >> N)), hm_pre, ?_⟩⟩
  rw [headLeft_cons]; rfl

private lemma tm_init_blank  :
    (((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) [target_tm]⊢^{2} (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2))))) := by
  have hs0 : step target_tm ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) := raw_A0 _ _
  have hs1 : step target_tm (((1 : Fin 2) >> (default : ListBlank (Fin 2))) {{1}}> (default : ListBlank (Fin 2))) = some (((1 : Fin 2) >> (default : ListBlank (Fin 2))) <{{2}} ((1 : Fin 2) >> (default : ListBlank (Fin 2)))) := raw_B0 _ _
  exact (mstep_cons hs0 (mstep_cons hs1 (mstep_0 _)))


-- ============================================================================
-- Section 8: `one_sided_word_stack_step_sound` & `one_sided_word_stack_halt_sound`
-- ============================================================================

private def towardN : StackMode → Bool
  | .mAR | .mER => true
  | .mCL | .mCL3 | .mFL => false

private def cushionD : StackMode → ℕ
  | .mCL3 => 3
  | _ => 0

private lemma modeIsRight_eq_towardN (m : StackMode) : modeIsRight m = towardN m := by
  cases m <;> rfl

private lemma gsEffCushionD_eq (m : StackMode) (D : List (TokL × ℕ)) :
    gsEffCushionLen specL (modePfxL m) D = cushionD m := by
  cases m with
  | mCL3 => cases D <;> rfl
  | mAR | mCL | mER | mFL => rfl

private lemma gsEffCushionN_eq (m : StackMode) (N : List (TokR × ℕ)) :
    gsEffCushionLen specR (modePfxR m) N = 0 := rfl

private lemma jblu_DN (m₁ m₂ : StackMode)
    (D₁ D₂ : List (TokL × ℕ)) (N₁ N₂ : List (TokR × ℕ)) (n : ℕ)
    (hn : 1 ≤ n)
    (rdD wrD rdN wrN : ℕ) (pD pN : Bool)
    (huD : HalfUpdate specL D₁ D₂ rdD wrD pD)
    (huN : HalfUpdate specR N₁ N₂ rdN wrN pN)
    (hrd : rdD + rdN ≤ n + 16)
    (hwr : wrD + wrN ≤ n + 16)
    (hboth : ¬ ((pD = true ∧ ¬ (cushionD m₁ + guardedStackBitLen specL D₁ <
        cushionD m₂ + guardedStackBitLen specL D₂)) ∧
        (pN = true ∧ ¬ guardedStackBitLen specR N₁ < guardedStackBitLen specR N₂)))
    (hsame : towardN m₁ = towardN m₂ →
      if towardN m₁ then
        (D₂ = [] ∨ cushionD m₁ + guardedStackBitLen specL D₁ ≤
          cushionD m₂ + guardedStackBitLen specL D₂) ∧ pN = false
      else
        (N₂ = [] ∨ guardedStackBitLen specR N₁ ≤ guardedStackBitLen specR N₂) ∧ pD = false)
    (hpD : pD = true → cushionD m₁ + guardedStackBitLen specL D₁ <
        cushionD m₂ + guardedStackBitLen specL D₂ ∨
      (towardN m₁ = false ∧ towardN m₂ = true ∧
        cushionD m₁ + guardedStackBitLen specL D₁ + guardedStackBitLen specR N₁ ≤
          cushionD m₂ + guardedStackBitLen specL D₂ + guardedStackBitLen specR N₂))
    (hpN : pN = true → guardedStackBitLen specR N₁ < guardedStackBitLen specR N₂ ∨
      (towardN m₁ = true ∧ towardN m₂ = false ∧
        cushionD m₁ + guardedStackBitLen specL D₁ + guardedStackBitLen specR N₁ ≤
          cushionD m₂ + guardedStackBitLen specL D₂ + guardedStackBitLen specR N₂)) :
    UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) D₁)
      (gsEffCushionLen specR (modePfxR m₁) N₁)
      (gsEffCushionLen specL (modePfxL m₂) D₂)
      (gsEffCushionLen specR (modePfxR m₂) N₂)
      D₁ D₂ N₁ N₂ n := by
  simp only [gsEffCushionD_eq, gsEffCushionN_eq]
  refine ⟨hn, rdD, wrD, rdN, wrN, pD, pN, huD, huN, hrd, hwr, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.zero_add]; exact hboth
  · intro hm
    have hmeq : towardN m₁ = towardN m₂ := by rw [modeIsRight_eq_towardN, modeIsRight_eq_towardN] at hm; exact hm
    have hs := hsame hmeq
    rw [modeIsRight_eq_towardN]
    cases ht : towardN m₁
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hs ⊢; exact hs
    · simp only [ht, ↓reduceIte] at hs ⊢; exact hs
  · intro hp
    rcases hpD hp with hlt | ⟨hf, ht, hle⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨by rw [modeIsRight_eq_towardN, hf], by rw [modeIsRight_eq_towardN, ht], hle⟩
  · intro hp
    rcases hpN hp with hlt | ⟨ht, hf, hle⟩
    · exact Or.inl (by simp only [Nat.zero_add]; exact hlt)
    · exact Or.inr ⟨by rw [modeIsRight_eq_towardN, ht], by rw [modeIsRight_eq_towardN, hf], hle⟩

private lemma finish_step_DN (m₁ m₂ : StackMode)
    (D₁ D₂ : List (TokL × ℕ)) (N₁ N₂ : List (TokR × ℕ)) (n : ℕ)
    (hv2 : evalOneSidedValid guardSpec ⟨m₂, D₂, N₂⟩ = true)
    (hjblu : UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
      (gsEffCushionLen specL (modePfxL m₁) D₁)
      (gsEffCushionLen specR (modePfxR m₁) N₁)
      (gsEffCushionLen specL (modePfxL m₂) D₂)
      (gsEffCushionLen specR (modePfxR m₂) N₂)
      D₁ D₂ N₁ N₂ n)
    (hdir_DN : towardN m₁ = true → towardN m₂ = false →
      GSFinalStepDir target_tm (evalStackCfg ⟨m₁, D₁, N₁⟩) n Dir.left)
    (hdir_ND : towardN m₁ = false → towardN m₂ = true →
      GSFinalStepDir target_tm (evalStackCfg ⟨m₁, D₁, N₁⟩) n Dir.right)
    (hreach : (evalStackCfg ⟨m₁, D₁, N₁⟩) [target_tm]⊢^{n} evalStackCfg ⟨m₂, D₂, N₂⟩) :
    evalOneSidedValid guardSpec ⟨m₂, D₂, N₂⟩ = true ∧
      ∃ k,
        UnifiedJBLU specL specR (modeIsRight m₁) (modeIsRight m₂)
          (gsEffCushionLen specL (modePfxL m₁) D₁)
          (gsEffCushionLen specR (modePfxR m₁) N₁)
          (gsEffCushionLen specL (modePfxL m₂) D₂)
          (gsEffCushionLen specR (modePfxR m₂) N₂)
          D₁ D₂ N₁ N₂ k ∧
        (modeIsRight m₁ = true → modeIsRight m₂ = false →
          GSFinalStepDir target_tm (evalStackCfg ⟨m₁, D₁, N₁⟩) k Dir.left) ∧
        (modeIsRight m₁ = false → modeIsRight m₂ = true →
          GSFinalStepDir target_tm (evalStackCfg ⟨m₁, D₁, N₁⟩) k Dir.right) ∧
        ((evalStackCfg ⟨m₁, D₁, N₁⟩) [target_tm]⊢^{k} evalStackCfg ⟨m₂, D₂, N₂⟩) := by
  refine ⟨hv2, n, hjblu, ?_, ?_, hreach⟩
  · intro h1 h2
    rw [modeIsRight_eq_towardN] at h1 h2
    exact hdir_DN h1 h2
  · intro h1 h2
    rw [modeIsRight_eq_towardN] at h1 h2
    exact hdir_ND h1 h2

-- Structural helpers for `step_sound_*`

private lemma validN_cons_N1_head {d : ℕ} {rest : List (TokR × ℕ)}
    (hv : validN ((.R1, d) :: rest) = true) :
    ∃ e rest2, rest = (.R10, e) :: rest2 := by
  cases rest with
  | nil => nomatch hv
  | cons f rest2 =>
      rcases f with ⟨t, e⟩
      cases t with
      | R1 => nomatch hv
      | R10 => exact ⟨e, rest2, rfl⟩

private lemma validD_pushD0_le2_pushD1 {n m : ℕ} (_hn : n = 1 ∨ n = 2) (_hm : 1 ≤ m)
    {D : List (TokL × ℕ)} (hv : validD D = true) :
    validD (pushD0 n (pushD1 m D)) = true :=
  validD_pushD0 n (validD_pushD1 m hv)

private lemma encD_pushD0_le2_pushD1 {n m : ℕ} (_hn : n = 1 ∨ n = 2) (_hm : 1 ≤ m)
    {D : List (TokL × ℕ)} (hv : validD D = true) :
    encGuardedHalf specL (pushD0 n (pushD1 m D)) =
      (([0] : List (Fin 2)) ^ n) +> ((([1] : List (Fin 2)) ^ m) +> encGuardedHalf specL D) := by
  rw [encD_pushD0 n (validD_pushD1 m hv), encD_pushD1]

private lemma huD_pushD0_le2_pushD1 (n m : ℕ) (hn : n = 1 ∨ n = 2) (hm : 1 ≤ m)
    (D : List (TokL × ℕ)) :
    HalfUpdate specL D (pushD0 n (pushD1 m D)) 0 (n + m) false ∧
      guardedStackBitLen specL (pushD0 n (pushD1 m D)) = n + m + guardedStackBitLen specL D := by
  obtain ⟨a, r, hr⟩ := headD1_pushD1 m D hm
  have heq : pushD0 n (pushD1 m D) = [(.L0, n - 1)] ++ pushD1 m D := by
    rw [hr]
    rcases hn with rfl | rfl <;> rfl
  rw [heq]
  have hu := hu_prepend_out specL [(.L0, n - 1)] (huD_pushD1 m D)
  have hbl0 : guardedStackBitLen specL [(.L0, n - 1)] = n := by
    rcases hn with rfl | rfl <;> decide
  rw [hbl0] at hu
  refine ⟨hu, ?_⟩
  rw [bitLen_append, hbl0, blD_pushD1] ; omega

private lemma huD_pfx_mkCL (pfx Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    ∃ rd wr, HalfUpdate specL (pfx ++ Ds) (mkCL Ds Ns).L rd wr false ∧
      rd ≤ guardedStackBitLen specL pfx + 4 ∧ wr ≤ 1 := by
  cases Ds with
  | nil =>
      refine ⟨guardedStackBitLen specL pfx, 0,
        Or.inl ⟨pfx, [], [], by simp, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
  | cons f rest =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 =>
          refine ⟨guardedStackBitLen specL pfx, 0,
            Or.inl ⟨pfx, [], (.L0, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
      | LW =>
          refine ⟨guardedStackBitLen specL pfx, 0,
            Or.inl ⟨pfx, [], (.LW, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
      | L1 =>
          match d with
          | 0 | 1 | d' + 4 =>
              refine ⟨guardedStackBitLen specL pfx, 0,
                Or.inl ⟨pfx, [], (.L1, _) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
          | 2 =>
              refine ⟨guardedStackBitLen specL pfx + 3, 0,
                Or.inl ⟨pfx ++ [(.L1, 2)], [], rest, (by simp [List.append_assoc]), rfl,
                  by rw [bitLen_append]; rfl, rfl, rfl⟩,
                by omega, by omega⟩
          | 3 =>
              refine ⟨guardedStackBitLen specL pfx + 4, 1,
                Or.inl ⟨pfx ++ [(.L1, 3)], [(.L1, 0)], rest, (by simp [List.append_assoc]), rfl,
                  by rw [bitLen_append]; rfl, rfl, rfl⟩,
                by omega, by omega⟩

private lemma huD_pfx_mkCL_pushD1 (pfx Ds : List (TokL × ℕ)) (m : ℕ) (hm : 1 ≤ m) (Ns : List (TokR × ℕ)) :
    ∃ rd wr, HalfUpdate specL (pfx ++ Ds) (mkCL (pushD1 m Ds) Ns).L rd wr false ∧
      rd ≤ guardedStackBitLen specL pfx + 3 ∧ wr ≤ m := by
  cases m with
  | zero => omega
  | succ m' =>
      cases Ds with
      | nil =>
          cases m' with
          | zero =>
              have hu := hu_prepend specL pfx (huD_pushD1 1 [])
              rw [Nat.add_zero] at hu
              exact ⟨guardedStackBitLen specL pfx, 1, hu, by omega, by omega⟩
          | succ m1 =>
              cases m1 with
              | zero =>
                  have hu := hu_prepend specL pfx (huD_pushD1 2 [])
                  rw [Nat.add_zero] at hu
                  exact ⟨guardedStackBitLen specL pfx, 2, hu, by omega, by omega⟩
              | succ m2 =>
                  cases m2 with
                  | zero =>
                      exact ⟨guardedStackBitLen specL pfx, 0,
                        Or.inl ⟨pfx, [], [], by simp, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                  | succ m3 =>
                      cases m3 with
                      | zero =>
                          exact ⟨guardedStackBitLen specL pfx, 1,
                            Or.inl ⟨pfx, [(.L1, 0)], [], by simp, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                      | succ m'' =>
                          have hu := hu_prepend specL pfx (huD_pushD1 (m'' + 5) [])
                          rw [Nat.add_zero] at hu
                          exact ⟨guardedStackBitLen specL pfx, m'' + 5, hu, by omega, by omega⟩
      | cons f rest =>
          rcases f with ⟨t, d⟩
          cases t with
          | L0 =>
              cases m' with
              | zero =>
                  have hu := hu_prepend specL pfx (huD_pushD1 1 ((.L0, d) :: rest))
                  rw [Nat.add_zero] at hu
                  exact ⟨guardedStackBitLen specL pfx, 1, hu, by omega, by omega⟩
              | succ m1 =>
                  cases m1 with
                  | zero =>
                      have hu := hu_prepend specL pfx (huD_pushD1 2 ((.L0, d) :: rest))
                      rw [Nat.add_zero] at hu
                      exact ⟨guardedStackBitLen specL pfx, 2, hu, by omega, by omega⟩
                  | succ m2 =>
                      cases m2 with
                      | zero =>
                          exact ⟨guardedStackBitLen specL pfx, 0,
                            Or.inl ⟨pfx, [], (.L0, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                      | succ m3 =>
                          cases m3 with
                          | zero =>
                              exact ⟨guardedStackBitLen specL pfx, 1,
                                Or.inl ⟨pfx, [(.L1, 0)], (.L0, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                          | succ m'' =>
                              have hu := hu_prepend specL pfx (huD_pushD1 (m'' + 5) ((.L0, d) :: rest))
                              rw [Nat.add_zero] at hu
                              exact ⟨guardedStackBitLen specL pfx, m'' + 5, hu, by omega, by omega⟩
          | LW =>
              cases m' with
              | zero =>
                  have hu := hu_prepend specL pfx (huD_pushD1 1 ((.LW, d) :: rest))
                  rw [Nat.add_zero] at hu
                  exact ⟨guardedStackBitLen specL pfx, 1, hu, by omega, by omega⟩
              | succ m1 =>
                  cases m1 with
                  | zero =>
                      have hu := hu_prepend specL pfx (huD_pushD1 2 ((.LW, d) :: rest))
                      rw [Nat.add_zero] at hu
                      exact ⟨guardedStackBitLen specL pfx, 2, hu, by omega, by omega⟩
                  | succ m2 =>
                      cases m2 with
                      | zero =>
                          exact ⟨guardedStackBitLen specL pfx, 0,
                            Or.inl ⟨pfx, [], (.LW, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                      | succ m3 =>
                          cases m3 with
                          | zero =>
                              exact ⟨guardedStackBitLen specL pfx, 1,
                                Or.inl ⟨pfx, [(.L1, 0)], (.LW, d) :: rest, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega⟩
                          | succ m'' =>
                              have hu := hu_prepend specL pfx (huD_pushD1 (m'' + 5) ((.LW, d) :: rest))
                              rw [Nat.add_zero] at hu
                              exact ⟨guardedStackBitLen specL pfx, m'' + 5, hu, by omega, by omega⟩
          | L1 =>
              by_cases h2 : d + m' + 1 = 2
              · have hpush : (mkCL (pushD1 (m' + 1) ((.L1, d) :: rest)) Ns).L = rest :=
                  congrArg (fun x => (mkCL ((.L1, x) :: rest) Ns).L) h2
                rw [hpush]
                refine ⟨guardedStackBitLen specL pfx + d + 1, 0,
                  Or.inl ⟨pfx ++ [(.L1, d)], [], rest, (by simp [List.append_assoc]), rfl,
                    by rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega, rfl, rfl⟩,
                  by omega, by omega⟩
              · by_cases h3 : d + m' + 1 = 3
                · have hpush : (mkCL (pushD1 (m' + 1) ((.L1, d) :: rest)) Ns).L = (.L1, 0) :: rest :=
                    congrArg (fun x => (mkCL ((.L1, x) :: rest) Ns).L) h3
                  rw [hpush]
                  refine ⟨guardedStackBitLen specL pfx + d + 1, 1,
                    Or.inl ⟨pfx ++ [(.L1, d)], [(.L1, 0)], rest, (by simp [List.append_assoc]), rfl,
                      by rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega, rfl, rfl⟩,
                    by omega, by omega⟩
                · have hpush : (mkCL (pushD1 (m' + 1) ((.L1, d) :: rest)) Ns).L = (.L1, d + m' + 1) :: rest := by
                    change (mkCL ((.L1, d + m' + 1) :: rest) Ns).L = (.L1, d + m' + 1) :: rest
                    match hc : d + m' + 1 with
                    | 2 => exact False.elim (h2 hc)
                    | 3 => exact False.elim (h3 hc)
                    | 0 | 1 | _ + 4 => rfl
                  rw [hpush]
                  have hu := hu_prepend specL pfx (huD_pushD1 (m' + 1) ((.L1, d) :: rest))
                  rw [Nat.add_zero] at hu
                  refine ⟨guardedStackBitLen specL pfx, m' + 1, hu, by omega, by omega⟩

private lemma huD_pushD1_2_decDW (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.LW, d) :: rest) (pushD1 2 (decDW d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 4 ∧ wr ≤ 2 ∧
      (p = true → rd = guardedStackBitLen specL pfx + 4 ∧ wr = 2) := by
  cases d with
  | zero =>
      have hu := hu_prepend specL (pfx ++ [(.LW, 0)]) (huD_pushD1 2 rest)
      have hbl : guardedStackBitLen specL (pfx ++ [(.LW, 0)]) + 0 = guardedStackBitLen specL pfx + 4 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specL pfx + 4, 2, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specL pfx + 4, 2, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.L1, 1)], .LW, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD1_2_decDW_sub1 (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.LW, d + 1) :: rest) (pushD1 2 (decDW d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 8 ∧ wr ≤ 2 ∧
      (p = true → rd = guardedStackBitLen specL pfx + 8 ∧ wr = 2) := by
  cases d with
  | zero =>
      have hu := hu_prepend specL (pfx ++ [(.LW, 1)]) (huD_pushD1 2 rest)
      have hbl : guardedStackBitLen specL (pfx ++ [(.LW, 1)]) + 0 = guardedStackBitLen specL pfx + 8 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specL pfx + 8, 2, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specL pfx + 8, 2, decide (2 ≤ d' + 2),
        Or.inr ⟨pfx, [(.L1, 1)], .LW, d' + 2, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD1_1_decD0 (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.L0, d) :: rest) (pushD1 1 (decD0 d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 1 ∧ wr ≤ 1 ∧
      (p = true → rd = guardedStackBitLen specL pfx + 1 ∧ wr = 1) := by
  cases d with
  | zero =>
      have hu := hu_prepend specL (pfx ++ [(.L0, 0)]) (huD_pushD1 1 rest)
      have hbl : guardedStackBitLen specL (pfx ++ [(.L0, 0)]) + 0 = guardedStackBitLen specL pfx + 1 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specL pfx + 1, 1, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specL pfx + 1, 1, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.L1, 0)], .L0, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD1_1_decD0_sub2 (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.L0, d + 2) :: rest) (pushD1 1 (decD0 d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 3 ∧ wr ≤ 1 ∧
      (p = true → rd = guardedStackBitLen specL pfx + 3 ∧ wr = 1) := by
  cases d with
  | zero =>
      have hu := hu_prepend specL (pfx ++ [(.L0, 2)]) (huD_pushD1 1 rest)
      have hbl : guardedStackBitLen specL (pfx ++ [(.L0, 2)]) + 0 = guardedStackBitLen specL pfx + 3 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specL pfx + 3, 1, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specL pfx + 3, 1, decide (2 ≤ d' + 3),
        Or.inr ⟨pfx, [(.L1, 0)], .L0, d' + 3, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD1_1_decD0_sub3 (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.L0, d + 3) :: rest) (pushD1 1 (decD0 d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 4 ∧ wr ≤ 1 ∧
      (p = true → rd = guardedStackBitLen specL pfx + 4 ∧ wr = 1) := by
  cases d with
  | zero =>
      have hu := hu_prepend specL (pfx ++ [(.L0, 3)]) (huD_pushD1 1 rest)
      have hbl : guardedStackBitLen specL (pfx ++ [(.L0, 3)]) + 0 = guardedStackBitLen specL pfx + 4 := by
        rw [bitLen_append]; rfl
      rw [hbl] at hu
      refine ⟨guardedStackBitLen specL pfx + 4, 1, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specL pfx + 4, 1, decide (2 ≤ d' + 4),
        Or.inr ⟨pfx, [(.L1, 0)], .L0, d' + 4, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_D1_0_D0_0_pushD1_1_decDW (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.LW, d) :: rest)
      ((.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 4 ∧ wr ≤ 3 ∧
      (p = true → rd = guardedStackBitLen specL pfx + 4 ∧ wr = 3) := by
  cases d with
  | zero =>
      have hu := hu_prepend_out specL [(.L1, 0), (.L0, 0)]
        (hu_prepend specL (pfx ++ [(.LW, 0)]) (huD_pushD1 1 rest))
      have hrd : guardedStackBitLen specL (pfx ++ [(.LW, 0)]) + 0 = guardedStackBitLen specL pfx + 4 := by
        rw [bitLen_append]; rfl
      have hwr : guardedStackBitLen specL [(.L1, 0), (.L0, 0)] + 1 = 3 := by decide
      rw [hrd, hwr] at hu
      refine ⟨guardedStackBitLen specL pfx + 4, 3, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specL pfx + 4, 3, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.L1, 0), (.L0, 0), (.L1, 0)], .LW, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_mCL_DW (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ wr p, HalfUpdate specL ((.LW, d) :: rest)
      ((.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d rest)) 4 wr p ∧
      wr ≤ 4 ∧
      (p = true → guardedStackBitLen specL ((.LW, d) :: rest) =
        guardedStackBitLen specL ((.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d rest))) := by
  cases d with
  | zero =>
      have hu := hu_prepend_out specL [(.L1, 0), (.L0, 1)]
        (hu_prepend specL [(.LW, 0)] (huD_pushD1 1 rest))
      have hrd : guardedStackBitLen specL [(.LW, 0)] + 0 = 4 := by decide
      have hwr : guardedStackBitLen specL [(.L1, 0), (.L0, 1)] + 1 = 4 := by decide
      rw [hrd, hwr] at hu
      exact ⟨4, false, hu, by omega, fun h => by nomatch h⟩
  | succ d' =>
      refine ⟨4, decide (2 ≤ d' + 1),
        Or.inr ⟨[], [(.L1, 0), (.L0, 1), (.L1, 0)], .LW, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, fun _ => ?_⟩
      have hdec : pushD1 1 (decDW (d' + 1) rest) = (.L1, 0) :: (.LW, d') :: rest := rfl
      rw [hdec]
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_DW, blD_D1, blD_D0] ; omega

private lemma huD_mCL_even_DW (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ)) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.LW, d) :: rest)
      ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 4 ∧ wr ≤ 5 ∧
      (p = true → rd = guardedStackBitLen specL pfx + 4 ∧ wr = 5) := by
  cases d with
  | zero =>
      have hu := hu_prepend_out specL [(.L0, 0), (.L1, 0), (.L0, 1)]
        (hu_prepend specL (pfx ++ [(.LW, 0)]) (huD_pushD1 1 rest))
      have hrd : guardedStackBitLen specL (pfx ++ [(.LW, 0)]) + 0 = guardedStackBitLen specL pfx + 4 := by
        rw [bitLen_append]; rfl
      have hwr : guardedStackBitLen specL [(.L0, 0), (.L1, 0), (.L0, 1)] + 1 = 5 := by decide
      rw [hrd, hwr] at hu
      refine ⟨guardedStackBitLen specL pfx + 4, 5, false, ?_, by omega, by omega, fun h => by nomatch h⟩
      rw [List.append_assoc] at hu; exact hu
  | succ d' =>
      refine ⟨guardedStackBitLen specL pfx + 4, 5, decide (2 ≤ d' + 1),
        Or.inr ⟨pfx, [(.L0, 0), (.L1, 0), (.L0, 1), (.L1, 0)], .LW, d' + 1, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩

private lemma huD_pushD0_1_decD1 (pfx : List (TokL × ℕ)) (d : ℕ) (rest : List (TokL × ℕ))
    (hvR : validD ((.L1, d) :: rest) = true) :
    ∃ rd wr p, HalfUpdate specL (pfx ++ (.L1, d + 1) :: rest) (pushD0 1 (decD1 d rest)) rd wr p ∧
      rd ≤ guardedStackBitLen specL pfx + 5 ∧ wr ≤ 4 ∧
      (p = true → guardedStackBitLen specL (pfx ++ (.L1, d + 1) :: rest) ≤
        guardedStackBitLen specL (pushD0 1 (decD1 d rest)) + (guardedStackBitLen specL pfx + 1)) := by
  cases d with
  | zero =>
      have hvR0 : validD rest = true := validD_tail hvR
      have ⟨rd0, wr0, p0, hhu0, hrd0, hwr0, hp0⟩ := huD_pushD0 1 hvR0
      have hu := hu_prepend specL (pfx ++ [(.L1, 1)]) hhu0
      have hbl : guardedStackBitLen specL (pfx ++ [(.L1, 1)]) = guardedStackBitLen specL pfx + 2 := by
        rw [bitLen_append]; rfl
      rw [hbl, Nat.add_assoc] at hu
      refine ⟨guardedStackBitLen specL pfx + (2 + rd0), wr0, p0, ?_, by omega, by omega, fun hp => ?_⟩
      · rw [List.append_assoc] at hu; exact hu
      · obtain ⟨hne, _⟩ := hp0 hp
        cases rest with
        | nil => exact False.elim (hne rfl)
        | cons f0 r0 =>
            have hdec : decD1 0 (f0 :: r0) = f0 :: r0 := rfl
            rw [hdec, bitLen_append, blD_pushD0_cons 1 hvR0]
            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
  | succ d' =>
      refine ⟨guardedStackBitLen specL pfx + 2, 1, decide (2 ≤ d' + 2),
        Or.inr ⟨pfx, [(.L0, 0)], .L1, d' + 2, d', rest, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ?_⟩
      have hdec : pushD0 1 (decD1 (d' + 1) rest) = (.L0, 0) :: (.L1, d') :: rest := rfl
      rw [hdec, bitLen_append]
      simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0, blD_D1] ; omega

private lemma huN_N1_N10_tail (pfx : List (TokR × ℕ)) (e : ℕ) (ns2 : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.R10, e) :: ns2) (pushN1 1 (decN10 e ns2)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 2 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specR (pfx ++ (.R10, e) :: ns2) =
        guardedStackBitLen specR (pushN1 1 (decN10 e ns2)) + (guardedStackBitLen specR pfx + 1)) := by
  cases e with
  | zero =>
      cases ns2 with
      | nil =>
          refine ⟨guardedStackBitLen specR pfx + 2, 2, false,
            Or.inl ⟨pfx ++ [(.R10, 0)], [(.R10, 0)], [], by simp, rfl,
              by rw [bitLen_append]; rfl, rfl, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
      | cons f r2 =>
          rcases f with ⟨tf, df⟩
          cases tf with
          | R1 =>
              refine ⟨guardedStackBitLen specR pfx + 2, 1, false,
                Or.inr ⟨pfx ++ [(.R10, 0)], [], .R1, df, df + 1, r2,
                  (by simp [List.append_assoc]), rfl, by decide,
                  by rw [bitLen_append]; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
                  by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR] ; omega,
                  (decide_eq_false (by omega)).symm⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | R10 =>
              refine ⟨guardedStackBitLen specR pfx + 2, 1, false,
                Or.inl ⟨pfx ++ [(.R10, 0)], [(.R1, 0)], (.R10, df) :: r2,
                  (by simp [List.append_assoc]), rfl,
                  by rw [bitLen_append]; rfl, rfl, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
  | succ e' =>
      refine ⟨guardedStackBitLen specR pfx + 2, 1, decide (2 ≤ e' + 1),
        Or.inr ⟨pfx, [(.R1, 0)], .R10, e' + 1, e', ns2, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ?_⟩
      rw [bitLen_append]
      change guardedStackBitLen specR pfx + (guardedFrameBitLen specR (.R10, e' + 1) + guardedStackBitLen specR ns2) =
        guardedFrameBitLen specR (.R1, 0) + (guardedFrameBitLen specR (.R10, e') + guardedStackBitLen specR ns2) +
          (guardedStackBitLen specR pfx + 1)
      simp only [blN_N1, blN_N10] ; omega

private lemma huN_N10_1_pushN1_1 (ns : List (TokR × ℕ)) :
    ∃ rd wr, HalfUpdate specR ((.R10, 1) :: ns) (pushN1 1 ns) rd wr false ∧
      rd ≤ 4 ∧ wr ≤ 2 := by
  cases ns with
  | nil =>
      refine ⟨2, 0, Or.inr ⟨[], [], .R10, 1, 0, [], rfl, rfl, by decide,
        by decide, by decide,
        (decide_eq_false (by omega)).symm⟩, by omega, by omega⟩
  | cons f r2 =>
      rcases f with ⟨tf, df⟩
      cases tf with
      | R1 =>
          refine ⟨4, 1, Or.inr ⟨[(.R10, 1)], [], .R1, df, df + 1, r2, rfl, rfl, by decide,
            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
            by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR] ; omega, (decide_eq_false (by omega)).symm⟩,
            by omega, by omega⟩
      | R10 =>
          refine ⟨4, 1, Or.inl ⟨[(.R10, 1)], [(.R1, 0)], (.R10, df) :: r2, rfl, rfl, rfl, rfl, rfl⟩,
            by omega, by omega⟩

private lemma huN_N1_N10_succ_tail (pfx : List (TokR × ℕ)) (e : ℕ) (ns2 : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR (pfx ++ (.R10, e + 1) :: ns2) (pushN1 1 (decN10 e ns2)) rd wr p ∧
      rd ≤ guardedStackBitLen specR pfx + 4 ∧ wr ≤ 2 ∧
      (p = true → guardedStackBitLen specR (pfx ++ (.R10, e + 1) :: ns2) =
        guardedStackBitLen specR (pushN1 1 (decN10 e ns2)) + (guardedStackBitLen specR pfx + 3)) := by
  cases e with
  | zero =>
      have ⟨rd0, wr0, hhu0, hrd0, hwr0⟩ := huN_N10_1_pushN1_1 ns2
      refine ⟨guardedStackBitLen specR pfx + rd0, wr0, false,
        hu_prepend specR pfx hhu0, by omega, by omega, fun h => by nomatch h⟩
  | succ e' =>
      refine ⟨guardedStackBitLen specR pfx + 4, 1, decide (2 ≤ e' + 2),
        Or.inr ⟨pfx, [(.R1, 0)], .R10, e' + 2, e', ns2, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ?_⟩
      rw [bitLen_append]
      change guardedStackBitLen specR pfx + (guardedFrameBitLen specR (.R10, e' + 2) + guardedStackBitLen specR ns2) =
        guardedFrameBitLen specR (.R1, 0) + (guardedFrameBitLen specR (.R10, e') + guardedStackBitLen specR ns2) +
          (guardedStackBitLen specR pfx + 3)
      simp only [blN_N1, blN_N10] ; omega

private lemma huN_N10_pushN1_3 (dn : ℕ) (ns : List (TokR × ℕ)) :
    ∃ rd wr p, HalfUpdate specR ((.R10, dn) :: ns) (pushN1 3 (decN10 dn ns)) rd wr p ∧
      rd ≤ 2 ∧ wr ≤ 4 ∧
      (p = true → guardedStackBitLen specR ((.R10, dn) :: ns) <
        guardedStackBitLen specR (pushN1 3 (decN10 dn ns))) := by
  cases dn with
  | zero =>
      cases ns with
      | nil =>
          refine ⟨2, 4, false, Or.inl ⟨[(.R10, 0)], [(.R1, 1), (.R10, 0)], [], rfl, rfl, rfl, rfl, rfl⟩,
            by omega, by omega, fun h => by nomatch h⟩
      | cons f r2 =>
          rcases f with ⟨tf, df⟩
          cases tf with
          | R1 =>
              refine ⟨2, 3, false, Or.inr ⟨[(.R10, 0)], [], .R1, df, df + 3, r2, rfl, rfl, by decide,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
                by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR] ; omega, (decide_eq_false (by omega)).symm⟩,
                by omega, by omega, fun h => by nomatch h⟩
          | R10 =>
              refine ⟨2, 3, false, Or.inl ⟨[(.R10, 0)], [(.R1, 2)], (.R10, df) :: r2, rfl, rfl, rfl, rfl, rfl⟩,
                by omega, by omega, fun h => by nomatch h⟩
  | succ dn' =>
      refine ⟨2, 3, decide (2 ≤ dn' + 1),
        Or.inr ⟨[], [(.R1, 2)], .R10, dn' + 1, dn', ns, rfl, rfl, by decide,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR] ; omega,
          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega,
          by exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩⟩,
        by omega, by omega, fun _ => ?_⟩
      change guardedStackBitLen specR ((.R10, dn' + 1) :: ns) <
        guardedStackBitLen specR ((.R1, 2) :: (.R10, dn') :: ns)
      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma huN_N10_ge2_fallback (dn' : ℕ) (ns : List (TokR × ℕ)) :
    HalfUpdate specR ((.R10, dn' + 2) :: ns) (pushN1 1 (decN10 (dn' + 1) ns)) 4 1 true ∧
      guardedStackBitLen specR ((.R10, dn' + 2) :: ns) =
        guardedStackBitLen specR (pushN1 1 (decN10 (dn' + 1) ns)) + 3 := by
  refine ⟨Or.inr ⟨[], [(.R1, 0)], .R10, dn' + 2, dn', ns, rfl, rfl, by decide,
    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specR]; omega,
    by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega,
    (decide_eq_true (by omega)).symm⟩, ?_⟩
  change guardedStackBitLen specR ((.R10, dn' + 2) :: ns) =
    guardedStackBitLen specR ((.R1, 0) :: (.R10, dn') :: ns) + 3
  dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma pushN10_1_n1_eq (q : ℕ) (Ns : List (TokR × ℕ)) (hNs : Ns ≠ []) :
    pushN10 1 (pushN10 q (pushN1 1 Ns)) = [(.R10, q)] ++ pushN1 1 Ns := by
  cases q with
  | zero => exact pushN10_pushN1_eq 1 1 (by omega) Ns hNs
  | succ q' =>
      rw [pushN10_pushN1_eq (q' + 1) 1 (by omega) Ns hNs]
      rfl

private lemma encN_exists_cons_one (xs : List (TokR × ℕ)) (hne : xs ≠ []) :
    ∃ t, encGuardedHalf specR xs = (1 : Fin 2) >> t := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons f rs =>
      have hc := ListBlank.cons_head_tail (encGuardedHalf specR (f :: rs))
      rw [encN_head_one] at hc
      exact ⟨(encGuardedHalf specR (f :: rs)).tail, hc.symm⟩

private lemma validD_D1_any (a b : ℕ) {rest : List (TokL × ℕ)}
    (hv : validD ((.L1, a) :: rest) = true) : validD ((.L1, b) :: rest) = true := by
  cases rest with
  | nil => rfl
  | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma validD_decD0_sub2 {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.L0, d + 2) :: rest) = true) : validD (decD0 d rest) = true := by
  cases rest with
  | nil => nomatch hv
  | cons g _ =>
      rcases g with ⟨tg, _⟩
      cases tg with
      | L0 => nomatch hv
      | L1 =>
          have hlt : d + 2 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
          omega
      | LW => cases d <;> exact hv

private lemma validD_decD0_sub3 {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.L0, d + 3) :: rest) = true) : validD (decD0 d rest) = true := by
  cases rest with
  | nil => nomatch hv
  | cons g _ =>
      rcases g with ⟨tg, _⟩
      cases tg with
      | L0 => nomatch hv
      | L1 =>
          have hlt : d + 3 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
          omega
      | LW => cases d <;> exact hv

private lemma validD_decD0_dec {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.L0, d + 1) :: rest) = true) : validD ((.L0, d) :: rest) = true := by
  cases rest with
  | nil => nomatch hv
  | cons g _ =>
      rcases g with ⟨tg, _⟩
      cases tg with
      | L0 => nomatch hv
      | LW => exact hv
      | L1 =>
          have hlt : d + 1 < 2 := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hv).1
          have hvr := (Bool.and_eq_true _ _ |>.mp hv).2
          change (decide (d < 2) && validD _) = true
          rw [decide_eq_true (by omega), hvr]; rfl

private lemma validD_decDW_sub1 {d : ℕ} {rest : List (TokL × ℕ)}
    (hv : validD ((.LW, d + 1) :: rest) = true) : validD (decDW d rest) = true := by
  cases d with
  | zero => exact validD_tail hv
  | succ _ =>
      cases rest with
      | nil => rfl
      | cons g _ => rcases g with ⟨tg, _⟩; cases tg <;> exact hv

private lemma encD_cons_D0_sub2 (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d + 2) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (decD0 d rest) := by
  rw [encD_cons_D0, show d + 2 + 1 = 2 + (d + 1) by omega, list_pow_add, append_assoc_lb,
    ← encD_cons_D0, encD_cons_D0_dec]
  rfl

private lemma encD_cons_D0_sub3 (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L0, d + 3) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> encGuardedHalf specL (decD0 d rest) := by
  rw [encD_cons_D0, show d + 3 + 1 = 3 + (d + 1) by omega, list_pow_add, append_assoc_lb,
    ← encD_cons_D0, encD_cons_D0_dec]
  rfl

private lemma encD_cons_D1_succ (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.L1, d + 1) :: rest) =
      (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decD1 d rest) := by
  rw [encD_cons_D1, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_add, append_assoc_lb,
    ← encD_cons_D1, encD_cons_D1_dec]
  rfl

private lemma encD_cons_DW_succ (d : ℕ) (rest : List (TokL × ℕ)) :
    encGuardedHalf specL ((.LW, d + 1) :: rest) =
      (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >>
        (0 : Fin 2) >> (0 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL (decDW d rest) := by
  rw [encD_cons_DW, show d + 1 + 1 = 1 + (d + 1) by omega, list_pow_add, append_assoc_lb,
    ← encD_cons_DW, encD_cons_DW_dec]
  rfl

private lemma towardN_mkCL (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ)) :
    towardN (mkCL Ds Ns).mode = false := by
  cases Ds with
  | nil => rfl
  | cons f _ =>
      rcases f with ⟨t, d⟩
      cases t with
      | L0 | LW => rfl
      | L1 => match d with | 0 | 1 | 2 | 3 | _ + 4 => rfl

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

private lemma blD_consumeZeros_le (need : ℕ) {xs ys : List (TokL × ℕ)}
    (hc : consumeZeros need xs = some ys) :
    guardedStackBitLen specL xs ≤ need + guardedStackBitLen specL ys := by
  cases xs with
  | nil => simp only [consumeZeros] at hc; cases Option.some.inj hc ; omega
  | cons f r =>
      rcases f with ⟨t, d⟩
      cases t with
      | L1 | LW => simp only [consumeZeros] at hc; nomatch hc
      | L0 =>
          simp only [consumeZeros] at hc
          by_cases hle : need ≤ d + 1
          · rw [Nat.ble_eq.mpr hle] at hc; simp only [↓reduceIte] at hc
            split at hc
            · rename_i hz
              cases Option.some.inj hc
              have hrem0 : d + 1 - need = 0 := beq_iff_eq.mp hz
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
            · cases Option.some.inj hc
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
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

private lemma blD_cons_decDW (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.LW, d) :: rest) = 4 + guardedStackBitLen specL (decDW d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decDW, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma blD_cons_decDW_sub1 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.LW, d + 1) :: rest) = 8 + guardedStackBitLen specL (decDW d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decDW, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma blD_cons_decD0 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L0, d) :: rest) = 1 + guardedStackBitLen specL (decD0 d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decD0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma blD_cons_decD0_sub2 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L0, d + 2) :: rest) = 3 + guardedStackBitLen specL (decD0 d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decD0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

private lemma blD_cons_decD0_sub3 (d : ℕ) (rest : List (TokL × ℕ)) :
    guardedStackBitLen specL ((.L0, d + 3) :: rest) = 4 + guardedStackBitLen specL (decD0 d rest) := by
  cases d with
  | zero => rfl
  | succ _ => dsimp [decD0, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL]; omega

-- Combined odd/even step helper for `mCL` (with D1 head) and `mCL3`

private def optN10Pfx : ℕ → List (TokR × ℕ)
  | 0 => []
  | q' + 1 => [(.R10, q')]

private lemma blN_optN10Pfx (q : ℕ) :
    guardedStackBitLen specR (optN10Pfx q) = 2 * q := by
  cases q with
  | zero => rfl
  | succ q' => dsimp [optN10Pfx, guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega

private lemma pushN10_pushN1_opt_eq (k m : ℕ) (hm : 1 ≤ m) (Ns : List (TokR × ℕ)) (hNs : Ns ≠ []) :
    pushN10 k (pushN1 m Ns) = optN10Pfx k ++ pushN1 m Ns := by
  have h := pushN10_pushN1_eq k m hm Ns hNs
  cases k <;> exact h

private lemma step_sound_CL_ones (c_mode : StackMode)
    (hc_mode : c_mode = .mCL ∨ c_mode = .mCL3)
    (n_ones : ℕ) (hn_pos : 1 ≤ n_ones)
    (D_in D_rest : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (_hvD : validD D_in = true) (hvR : validD D_rest = true) (hvN : validN N = true)
    (pfx_in : List (TokL × ℕ)) (hpfx_eq : D_in = pfx_in ++ D_rest)
    (hpfx_le : guardedStackBitLen specL pfx_in ≤ n_ones)
    (hc_sum : cushionD c_mode + guardedStackBitLen specL D_in =
      n_ones + guardedStackBitLen specL D_rest)
    (henc_in : (match c_mode with
      | .mCL => encGuardedHalf specL D_in
      | .mCL3 => (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> encGuardedHalf specL D_in
      | _ => default) = (([1] : List (Fin 2)) ^ n_ones) +> encGuardedHalf specL D_rest)
    (hs : stepCLOnes n_ones D_rest N = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight c_mode) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL c_mode) (D_in)) (gsEffCushionLen specR (modePfxR c_mode) (N))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (D_in) s'.L (N) s'.R n ∧
      (modeIsRight c_mode = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨c_mode, D_in, N⟩) n Dir.left) ∧
      (modeIsRight c_mode = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨c_mode, D_in, N⟩) n Dir.right) ∧
      ((evalStackCfg ⟨c_mode, D_in, N⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hc_eval : evalStackCfg ⟨c_mode, D_in, N⟩ =
      ((((([1] : List (Fin 2)) ^ n_ones) +> encGuardedHalf specL D_rest)) <{{2}} (encGuardedHalf specR N)) := by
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
    have hn1'_eq : n1' = [(.R10, q)] ++ pushN1 1 N := pushN10_1_n1_eq q N hN_ne
    have hu_n1' : HalfUpdate specR N n1' 0 (2 * q + 3) false := by
      have hu := huN_prepend_pushN1 1 (by omega) [(.R10, q)] N hN_ne
      have hbl : guardedStackBitLen specR [(.R10, q)] + 1 = 2 * q + 3 := by
        dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
      rw [hn1'_eq, ← hbl]; exact hu
    have hbl_n1' : guardedStackBitLen specR n1' = 2 * q + 3 + guardedStackBitLen specR N := by
      rw [hn1'_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
    have hpre_steps : ((((([1] : List (Fin 2)) ^ n_ones) +> encGuardedHalf specL D_rest)) <{{2}} (encGuardedHalf specR N))
        [target_tm]⊢^{1 + 2 * q}
        ((encGuardedHalf specL D_rest) <{{3}} (encGuardedHalf specR n1)) := by
      rw [hn_eq, pow1_odd]
      have hs1 : step target_tm ((((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specL D_rest))) <{{2}} (encGuardedHalf specR N)) =
          some ((((([1, 1] : List (Fin 2)) ^ q) +> encGuardedHalf specL D_rest)) <{{3}} (((1 : Fin 2) >> encGuardedHalf specR N))) :=
        step_headL (raw_C1 _ _)
      have hsw := sweep_DL_11 q (encGuardedHalf specL D_rest) ((1 : Fin 2) >> encGuardedHalf specR N)
      rw [show (([1, 0] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> encGuardedHalf specR N) =
        encGuardedHalf specR n1 from
        (Eq.trans (encN_pushN10 q (pushN1 1 N))
          (congrArg ((([1, 0] : List (Fin 2)) ^ q) +> ·) (encN_pushN1 1 N))).symm] at hsw
      rw [Nat.add_comm 1 (2 * q)]
      exact mstep_cons hs1 hsw
    simp only [stepCLOnes, hbeq, ↓reduceIte] at hs
    cases D_rest with
    | nil =>
        simp only at hs; cases Option.some.inj hs
        have hv2 : evalOneSidedValid guardSpec ⟨.mCL, [], n1'⟩ = true :=
          (evalValid_iff _).mpr ⟨rfl, rfl, hv_n1'⟩
        refine finish_step_DN c_mode .mCL D_in [] N n1' (n_ones + 2) hv2 ?_
          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ hf => by nomatch hf) ?_
        · refine jblu_DN c_mode .mCL _ _ _ _ (n_ones + 2) (by omega)
            (guardedStackBitLen specL pfx_in) 0 0 (2 * q + 3) false false
            (by rw [hpfx_eq]; exact Or.inl ⟨pfx_in, [], [], rfl, rfl, rfl, rfl, rfl⟩)
            hu_n1' (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
            (fun hf => nomatch hf) (fun hf => nomatch hf)
        · rw [hc_eval]; simp only [evalStackCfg, encD_nil, n1', encN_pushN10]
          have htail := tm_DL_odd_empty (encGuardedHalf specR n1)
          have htot := mstep_add hpre_steps htail
          rw [show 1 + 2 * q + 2 = n_ones + 2 by omega] at htot
          exact htot
    | cons f ds2 =>
        rcases f with ⟨t, d⟩
        cases t with
        | L1 => simp only at hs; nomatch hs
        | LW =>
            simp only at hs; cases Option.some.inj hs
            have hv2 : evalOneSidedValid guardSpec ⟨.mAR, pushD1 2 (decDW d ds2), n1'⟩ = true :=
              (evalValid_iff _).mpr ⟨rfl, validD_pushD1 2 (validD_decDW d hvR), hv_n1'⟩
            have htm := tm_DL_odd_DW (encGuardedHalf specL (decDW d ds2)) (encGuardedHalf specR n1)
            refine finish_step_DN c_mode .mAR D_in (pushD1 2 (decDW d ds2)) N n1' (n_ones + 3) hv2 ?_
              (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
            · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_eq⟩ := huD_pushD1_2_decDW pfx_in d ds2
              rw [← hpfx_eq] at huD
              refine jblu_DN c_mode .mAR D_in (pushD1 2 (decDW d ds2)) N n1' (n_ones + 3) (by omega)
                rdD wrD 0 (2 * q + 3) pD false huD hu_n1'
                (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                (fun hm => by rw [hc_tn] at hm; nomatch hm)
                (fun _ => Or.inr ⟨hc_tn, rfl, by
                  have hbl_aft : guardedStackBitLen specL (pushD1 2 (decDW d ds2)) =
                      2 + guardedStackBitLen specL (decDW d ds2) := blD_pushD1 2 _
                  have hbl_dr : guardedStackBitLen specL ((.LW, d) :: ds2) =
                      4 + guardedStackBitLen specL (decDW d ds2) :=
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
        | L0 =>
            match d with
            | 1 =>
                simp only at hs; cases Option.some.inj hs
                have hv_ds2 : validD ds2 = true := validD_tail hvR
                have hv2 : evalOneSidedValid guardSpec (mkCL ds2 n1') = true :=
                  (evalValid_iff _).mpr ⟨headD_mkCL hv_ds2 _, validD_mkCL hv_ds2 _, mkCL_fieldN_valid _ hv_n1'⟩
                refine finish_step_DN c_mode (mkCL ds2 n1').mode D_in (mkCL ds2 n1').L N (mkCL ds2 n1').R (n_ones + 2) hv2 ?_
                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht)
                  (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
                · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL (pfx_in ++ [(.L0, 1)]) ds2 n1'
                  have hpfx_ds2 : D_in = (pfx_in ++ [(.L0, 1)]) ++ ds2 := by rw [hpfx_eq]; simp [List.append_assoc]
                  have hblp : guardedStackBitLen specL (pfx_in ++ [(.L0, 1)]) = guardedStackBitLen specL pfx_in + 2 := by
                    rw [bitLen_append]; rfl
                  rw [hblp] at hrdD
                  rw [← hpfx_ds2] at huD
                  rw [mkCL_fieldN]
                  refine jblu_DN c_mode (mkCL ds2 n1').mode D_in (mkCL ds2 n1').L N n1' (n_ones + 2) (by omega)
                    rdD wrD 0 (2 * q + 3) false false huD hu_n1'
                    (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                    (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                    (fun hf => nomatch hf) (fun hf => nomatch hf)
                · rw [hc_eval, eval_mkCL_eta]; simp only [evalStackCfg, n1', encN_pushN10]
                  rw [encD_cons_D0] at hpre_steps ⊢
                  have htail := tm_DL_odd_D0_1 (encGuardedHalf specL ds2) (encGuardedHalf specR n1)
                  have htot := mstep_add hpre_steps htail
                  rwa [show (1 + 2 * q) + 2 = n_ones + 2 by omega] at htot
            | d' + 2 =>
                simp only at hs; cases Option.some.inj hs
                have hv_res : validD (pushD1 1 (decD0 d' ds2)) = true := validD_pushD1 1 (validD_decD0_sub2 hvR)
                have hv2 : evalOneSidedValid guardSpec ⟨.mAR, pushD1 1 (decD0 d' ds2), n1'⟩ = true :=
                  (evalValid_iff _).mpr ⟨rfl, hv_res, hv_n1'⟩
                have htm := tm_DL_odd_D0_ge2 (encGuardedHalf specL (decD0 d' ds2)) (encGuardedHalf specR n1)
                refine finish_step_DN c_mode .mAR D_in (pushD1 1 (decD0 d' ds2)) N n1' (n_ones + 3) hv2 ?_
                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_eq⟩ := huD_pushD1_1_decD0_sub2 pfx_in d' ds2
                  rw [← hpfx_eq] at huD
                  refine jblu_DN c_mode .mAR D_in (pushD1 1 (decD0 d' ds2)) N n1' (n_ones + 3) (by omega)
                    rdD wrD 0 (2 * q + 3) pD false huD hu_n1'
                    (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                    (fun hm => by rw [hc_tn] at hm; nomatch hm)
                    (fun _ => Or.inr ⟨hc_tn, rfl, by
                      have hbl_aft : guardedStackBitLen specL (pushD1 1 (decD0 d' ds2)) =
                          1 + guardedStackBitLen specL (decD0 d' ds2) := blD_pushD1 1 _
                      have hbl_dr : guardedStackBitLen specL ((.L0, d' + 2) :: ds2) =
                          3 + guardedStackBitLen specL (decD0 d' ds2) :=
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
                    | L0 => nomatch hvR
                    | LW =>
                        simp only at hs; cases Option.some.inj hs
                        have hv_dw : validD ((.LW, d2) :: ds3) = true := hvR_tail
                        have hv_p1 : validD (pushD1 1 (decDW d2 ds3)) = true := validD_pushD1 1 (validD_decDW d2 hv_dw)
                        obtain ⟨a1, r1, h1⟩ := headD1_pushD1 1 (decDW d2 ds3) (by omega)
                        have hv_res : validD ((.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 ds3)) = true := by
                          rw [h1] at hv_p1 ⊢; exact hv_p1
                        have hv2 : evalOneSidedValid guardSpec
                            ⟨.mAR, (.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 ds3), n1'⟩ = true :=
                          (evalValid_iff _).mpr ⟨rfl, hv_res, hv_n1'⟩
                        have htm := tm_DL_odd_D0_0_DW (encGuardedHalf specL (decDW d2 ds3)) (encGuardedHalf specR n1)
                        refine finish_step_DN c_mode .mAR D_in ((.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 ds3)) N n1' (n_ones + 3) hv2 ?_
                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                        · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_eq⟩ := huD_D1_0_D0_0_pushD1_1_decDW (pfx_in ++ [(.L0, 0)]) d2 ds3
                          have hpfx2 : D_in = (pfx_in ++ [(.L0, 0)]) ++ (.LW, d2) :: ds3 := by rw [hpfx_eq]; simp [List.append_assoc]
                          have hblp : guardedStackBitLen specL (pfx_in ++ [(.L0, 0)]) = guardedStackBitLen specL pfx_in + 1 := by
                            rw [bitLen_append]; rfl
                          rw [hblp] at hrdD
                          rw [← hpfx2] at huD
                          refine jblu_DN c_mode .mAR D_in _ N n1' (n_ones + 3) (by omega)
                            rdD wrD 0 (2 * q + 3) pD false huD hu_n1'
                            (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                            (fun hm => by rw [hc_tn] at hm; nomatch hm)
                            (fun _ => Or.inr ⟨hc_tn, rfl, by
                              have hbl_aft : guardedStackBitLen specL ((.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 ds3)) =
                                  3 + guardedStackBitLen specL (decDW d2 ds3) := by
                                change 1 + (1 + guardedStackBitLen specL (pushD1 1 (decDW d2 ds3))) = _
                                rw [blD_pushD1] ; omega
                              have hbl_dr : guardedStackBitLen specL ((.L0, 0) :: (.LW, d2) :: ds3) =
                                  5 + guardedStackBitLen specL (decDW d2 ds3) := by
                                change 1 + guardedStackBitLen specL ((.LW, d2) :: ds3) = _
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
                    | L1 =>
                        match d2 with
                        | d2' + 1 =>
                            simp only at hs; cases Option.some.inj hs
                            have hv_d1 : validD ((.L1, d2') :: ds3) = true := validD_D1_any (d2' + 1) d2' hvR_tail
                            have hv2 : evalOneSidedValid guardSpec ⟨.mER, pushD0 1 (decD1 d2' ds3), n1'⟩ = true :=
                              (evalValid_iff _).mpr ⟨rfl, validD_pushD0 1 (validD_decD1 d2' hv_d1), hv_n1'⟩
                            have htm := tm_DL_odd_D0_0_D1_ge1 (encGuardedHalf specL (decD1 d2' ds3)) (encGuardedHalf specR n1)
                            refine finish_step_DN c_mode .mER D_in (pushD0 1 (decD1 d2' ds3)) N n1' (n_ones + 3) hv2 ?_
                              (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                            · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_le⟩ := huD_pushD0_1_decD1 (pfx_in ++ [(.L0, 0)]) d2' ds3 hv_d1
                              have hpfx2 : D_in = (pfx_in ++ [(.L0, 0)]) ++ (.L1, d2' + 1) :: ds3 := by rw [hpfx_eq]; simp [List.append_assoc]
                              have hblp : guardedStackBitLen specL (pfx_in ++ [(.L0, 0)]) = guardedStackBitLen specL pfx_in + 1 := by
                                rw [bitLen_append]; rfl
                              rw [hblp] at hrdD hpD_le
                              rw [← hpfx2] at huD hpD_le
                              refine jblu_DN c_mode .mER D_in (pushD0 1 (decD1 d2' ds3)) N n1' (n_ones + 3) (by omega)
                                rdD wrD 0 (2 * q + 3) pD false huD hu_n1'
                                (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                (fun hm => by rw [hc_tn] at hm; nomatch hm)
                                (fun hp => Or.inr ⟨hc_tn, rfl, by
                                  have hbl_in : guardedStackBitLen specL D_in =
                                      guardedStackBitLen specL pfx_in +
                                        guardedStackBitLen specL ((.L0, 0) :: (.L1, d2' + 1) :: ds3) := by
                                    rw [hpfx_eq, bitLen_append]
                                  have h1 := hpD_le hp
                                  change _ ≤ 0 + _ + _
                                  cases c_mode with
                                  | mCL => have hc_sum' := hc_sum; simp only [cushionD] at hc_sum' ⊢; omega
                                  | mCL3 => have hc_sum' := hc_sum; simp only [cushionD] at hc_sum' ⊢; omega
                                  | mAR | mER | mFL => rcases hc_mode with hc | hc <;> nomatch hc⟩)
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
                            have hn2_eq : n2 = [(.R1, 0), (.R10, q)] ++ pushN1 1 N :=
                              congrArg (pushN1 1) hn1'_eq
                            have hu_n2 : HalfUpdate specR N n2 0 (2 * q + 4) false := by
                              have hu := huN_prepend_pushN1 1 (by omega) [(.R1, 0), (.R10, q)] N hN_ne
                              have hbl : guardedStackBitLen specR [(.R1, 0), (.R10, q)] + 1 = 2 * q + 4 := by
                                dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                              rw [hn2_eq, ← hbl]; exact hu
                            have hbl_n2 : guardedStackBitLen specR n2 = 2 * q + 4 + guardedStackBitLen specR N := by
                              rw [hn2_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                            have hvR3 : validD ds3 = true := validD_tail hvR_tail
                            have hpfx_ds3 : D_in = (pfx_in ++ [(.L0, 0), (.L1, 0)]) ++ ds3 := by rw [hpfx_eq]; simp [List.append_assoc]
                            have hbl_pfx2 : guardedStackBitLen specL (pfx_in ++ [(.L0, 0), (.L1, 0)]) =
                                guardedStackBitLen specL pfx_in + 2 := by
                              rw [bitLen_append]; rfl
                            cases ds3 with
                            | nil =>
                                simp only at hs; cases Option.some.inj hs
                                have hv2 : evalOneSidedValid guardSpec ⟨.mFL, [], n2⟩ = true :=
                                  (evalValid_iff _).mpr ⟨rfl, rfl, hv_n2⟩
                                refine finish_step_DN c_mode .mFL D_in [] N n2 (n_ones + 3) hv2 ?_
                                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ hf => by nomatch hf) ?_
                                · refine jblu_DN c_mode .mFL D_in [] N n2 (n_ones + 3) (by omega)
                                    (guardedStackBitLen specL (pfx_in ++ [(.L0, 0), (.L1, 0)])) 0 0 (2 * q + 4) false false
                                    (by rw [hpfx_ds3]; exact Or.inl ⟨pfx_in ++ [(.L0, 0), (.L1, 0)], [], [], rfl, rfl, rfl, rfl, rfl⟩)
                                    hu_n2 (by rw [hbl_pfx2]; omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                    (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                    (fun hf => nomatch hf) (fun hf => nomatch hf)
                                · rw [hc_eval, encD_cons_D0, encD_cons_D1]
                                  simp only [evalStackCfg, encD_nil, n2, encN_pushN1, n1', encN_pushN10]
                                  rw [encD_cons_D0, encD_cons_D1, encD_nil] at hpre_steps
                                  have htail := tm_DL_odd_D0_0_D1_0_empty (encGuardedHalf specR n1)
                                  have htot := mstep_add hpre_steps htail
                                  rw [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
                                  exact htot
                            | cons f3 ds4 =>
                                rcases f3 with ⟨t3, d3⟩
                                cases t3 with
                                | L1 => simp only at hs; nomatch hs
                                | L0 =>
                                    have hvR4 : validD ds4 = true := validD_tail hvR3
                                    match d3 with
                                    | 0 =>
                                        simp only at hs; cases Option.some.inj hs
                                        have hv2 : evalOneSidedValid guardSpec ⟨.mFL, ds4, n2⟩ = true :=
                                          (evalValid_iff _).mpr ⟨rfl, hvR4, hv_n2⟩
                                        refine finish_step_DN c_mode .mFL D_in ds4 N n2 (n_ones + 3) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ hf => by nomatch hf) ?_
                                        · have hbl_p3 : guardedStackBitLen specL (pfx_in ++ [(.L0, 0), (.L1, 0), (.L0, 0)]) =
                                              guardedStackBitLen specL pfx_in + 3 := by
                                            rw [bitLen_append]; rfl
                                          have hpfx_ds4 : D_in = (pfx_in ++ [(.L0, 0), (.L1, 0), (.L0, 0)]) ++ ds4 := by
                                            rw [hpfx_eq]; simp [List.append_assoc]
                                          refine jblu_DN c_mode .mFL D_in ds4 N n2 (n_ones + 3) (by omega)
                                            (guardedStackBitLen specL (pfx_in ++ [(.L0, 0), (.L1, 0), (.L0, 0)])) 0 0 (2 * q + 4) false false
                                            (by rw [hpfx_ds4]; exact Or.inl ⟨pfx_in ++ [(.L0, 0), (.L1, 0), (.L0, 0)], [], ds4, rfl, rfl, rfl, rfl, rfl⟩)
                                            hu_n2 (by rw [hbl_p3]; omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                                        · rw [hc_eval, encD_cons_D0, encD_cons_D1, encD_cons_D0]
                                          simp only [evalStackCfg, n2, encN_pushN1, n1', encN_pushN10]
                                          rw [encD_cons_D0, encD_cons_D1, encD_cons_D0] at hpre_steps
                                          have htail := tm_DL_odd_D0_0_D1_0_D0_0 (encGuardedHalf specL ds4) (encGuardedHalf specR n1)
                                          have htot := mstep_add hpre_steps htail
                                          rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
                                    | 1 =>
                                        simp only at hs; cases Option.some.inj hs
                                        have hv_out : validD ((.L0, 0) :: ds4) = true := validD_decD0_dec hvR3
                                        have hv2 : evalOneSidedValid guardSpec ⟨.mFL, (.L0, 0) :: ds4, n2⟩ = true :=
                                          (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n2⟩
                                        refine finish_step_DN c_mode .mFL D_in ((.L0, 0) :: ds4) N n2 (n_ones + 3) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ hf => by nomatch hf) ?_
                                        · have huD : HalfUpdate specL D_in ((.L0, 0) :: ds4) (guardedStackBitLen specL pfx_in + 3) 0 false := by
                                            rw [hpfx_ds3]
                                            refine Or.inr ⟨pfx_in ++ [(.L0, 0), (.L1, 0)], [], .L0, 1, 0, ds4, rfl, rfl, by decide, ?_, ?_, rfl⟩
                                            · rw [hbl_pfx2]; rfl
                                            · decide
                                          refine jblu_DN c_mode .mFL D_in ((.L0, 0) :: ds4) N n2 (n_ones + 3) (by omega)
                                            (guardedStackBitLen specL pfx_in + 3) 0 0 (2 * q + 4) false false huD hu_n2
                                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                                        · rw [hc_eval]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0] at hpre_steps ⊢
                                          simp only [evalStackCfg, encD_cons_D0, n2, encN_pushN1, n1', encN_pushN10]
                                          have htail := tm_DL_odd_D0_0_D1_0_D0_0 ((0 : Fin 2) >> encGuardedHalf specL ds4) (encGuardedHalf specR n1)
                                          have htot := mstep_add hpre_steps htail
                                          rwa [show (1 + 2 * q) + 3 = n_ones + 3 by omega] at htot
                                    | 2 =>
                                        simp only at hs; cases Option.some.inj hs
                                        set n2_p2 := pushN1 2 n2
                                        have hv_n2_p2 : validN n2_p2 = true := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hv_n2)
                                        have hv2 : evalOneSidedValid guardSpec (mkCL ds4 n2_p2) = true :=
                                          (evalValid_iff _).mpr ⟨headD_mkCL hvR4 _, validD_mkCL hvR4 _, mkCL_fieldN_valid _ hv_n2_p2⟩
                                        have hn2p2_eq : n2_p2 = [(.R1, 2), (.R10, q)] ++ pushN1 1 N :=
                                          congrArg (fun x => pushN1 2 (pushN1 1 x)) hn1'_eq
                                        have hu_n2p2 : HalfUpdate specR N n2_p2 0 (2 * q + 6) false := by
                                          have hu := huN_prepend_pushN1 1 (by omega) [(.R1, 2), (.R10, q)] N hN_ne
                                          have hbl : guardedStackBitLen specR [(.R1, 2), (.R10, q)] + 1 = 2 * q + 6 := by
                                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                          rw [hn2p2_eq, ← hbl]; exact hu
                                        have hbl_n2p2 : guardedStackBitLen specR n2_p2 = 2 * q + 6 + guardedStackBitLen specR N := by
                                          rw [hn2p2_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                        refine finish_step_DN c_mode (mkCL ds4 n2_p2).mode D_in (mkCL ds4 n2_p2).L N (mkCL ds4 n2_p2).R (n_ones + 5) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht)
                                          (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
                                        · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL (pfx_in ++ [(.L0, 0), (.L1, 0), (.L0, 2)]) ds4 n2_p2
                                          have hpfx4 : D_in = (pfx_in ++ [(.L0, 0), (.L1, 0), (.L0, 2)]) ++ ds4 := by rw [hpfx_eq]; simp [List.append_assoc]
                                          have hblp4 : guardedStackBitLen specL (pfx_in ++ [(.L0, 0), (.L1, 0), (.L0, 2)]) =
                                              guardedStackBitLen specL pfx_in + 5 := by
                                            rw [bitLen_append]; rfl
                                          rw [hblp4] at hrdD
                                          rw [← hpfx4] at huD; rw [mkCL_fieldN]
                                          refine jblu_DN c_mode (mkCL ds4 n2_p2).mode D_in (mkCL ds4 n2_p2).L N n2_p2 (n_ones + 5) (by omega)
                                            rdD wrD 0 (2 * q + 6) false false huD hu_n2p2
                                            (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                                            (fun _ => by rw [hc_tn]; exact ⟨Or.inr (by omega), rfl⟩)
                                            (fun hf => nomatch hf) (fun hf => nomatch hf)
                                        · rw [hc_eval, eval_mkCL_eta]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0] at hpre_steps ⊢
                                          simp only [evalStackCfg, n2_p2, n2, encN_pushN1, n1', encN_pushN10]
                                          have htail := tm_DL_odd_D0_0_D1_0_D0_2 (encGuardedHalf specL ds4) (encGuardedHalf specR n1)
                                          have htot := mstep_add hpre_steps htail
                                          rwa [show (1 + 2 * q) + 5 = n_ones + 5 by omega] at htot
                                    | d3' + 3 =>
                                        simp only at hs; cases Option.some.inj hs
                                        set n2_p2 := pushN1 2 n2
                                        have hv_n2_p2 : validN n2_p2 = true := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hv_n2)
                                        have hv_out : validD (pushD1 1 (decD0 d3' ds4)) = true := validD_pushD1 1 (validD_decD0_sub3 hvR3)
                                        have hv2 : evalOneSidedValid guardSpec ⟨.mAR, pushD1 1 (decD0 d3' ds4), n2_p2⟩ = true :=
                                          (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n2_p2⟩
                                        have hn2p2_eq : n2_p2 = [(.R1, 2), (.R10, q)] ++ pushN1 1 N :=
                                          congrArg (fun x => pushN1 2 (pushN1 1 x)) hn1'_eq
                                        have hu_n2p2 : HalfUpdate specR N n2_p2 0 (2 * q + 6) false := by
                                          have hu := huN_prepend_pushN1 1 (by omega) [(.R1, 2), (.R10, q)] N hN_ne
                                          have hbl : guardedStackBitLen specR [(.R1, 2), (.R10, q)] + 1 = 2 * q + 6 := by
                                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                                          rw [hn2p2_eq, ← hbl]; exact hu
                                        have hbl_n2p2 : guardedStackBitLen specR n2_p2 = 2 * q + 6 + guardedStackBitLen specR N := by
                                          rw [hn2p2_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                                        have htm := tm_DL_odd_D0_0_D1_0_D0_ge3 (encGuardedHalf specL (decD0 d3' ds4)) (encGuardedHalf specR n1)
                                        refine finish_step_DN c_mode .mAR D_in (pushD1 1 (decD0 d3' ds4)) N n2_p2 (n_ones + 6) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                                        · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_1_decD0_sub3 (pfx_in ++ [(.L0, 0), (.L1, 0)]) d3' ds4
                                          rw [hbl_pfx2] at hrdD
                                          rw [← hpfx_ds3] at huD
                                          refine jblu_DN c_mode .mAR D_in (pushD1 1 (decD0 d3' ds4)) N n2_p2 (n_ones + 6) (by omega)
                                            rdD wrD 0 (2 * q + 6) pD false huD hu_n2p2
                                            (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                            (fun hm => by rw [hc_tn] at hm; nomatch hm)
                                            (fun _ => Or.inr ⟨hc_tn, rfl, by
                                              have hbl_aft : guardedStackBitLen specL (pushD1 1 (decD0 d3' ds4)) =
                                                  1 + guardedStackBitLen specL (decD0 d3' ds4) := blD_pushD1 1 _
                                              have hbl_dr : guardedStackBitLen specL ((.L0, 0) :: (.L1, 0) :: (.L0, d3' + 3) :: ds4) =
                                                  6 + guardedStackBitLen specL (decD0 d3' ds4) := by
                                                change 1 + (1 + guardedStackBitLen specL ((.L0, d3' + 3) :: ds4)) = _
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
                                | LW =>
                                    match d3 with
                                    | 0 =>
                                        simp only at hs; cases Option.some.inj hs
                                        set n2_p2 := pushN1 2 n2
                                        have hv_n2_p2 : validN n2_p2 = true := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hv_n2)
                                        have hvR4 : validD ds4 = true := validD_tail hvR3
                                        have hv_p1 : validD (pushD1 1 ds4) = true := validD_pushD1 1 hvR4
                                        have hv2 : evalOneSidedValid guardSpec (mkCL (pushD1 1 ds4) n2_p2) = true :=
                                          (evalValid_iff _).mpr ⟨headD_mkCL hv_p1 _, validD_mkCL hv_p1 _, mkCL_fieldN_valid _ hv_n2_p2⟩
                                        have hn2p2_eq : n2_p2 = [(.R1, 2), (.R10, q)] ++ pushN1 1 N :=
                                          congrArg (fun x => pushN1 2 (pushN1 1 x)) hn1'_eq
                                        have hu_n2p2 : HalfUpdate specR N n2_p2 0 (2 * q + 6) false := by
                                          have hu := huN_prepend_pushN1 1 (by omega) [(.R1, 2), (.R10, q)] N hN_ne
                                          have hbl : guardedStackBitLen specR [(.R1, 2), (.R10, q)] + 1 = 2 * q + 6 := by
                                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                          rw [hn2p2_eq, ← hbl]; exact hu
                                        have hbl_n2p2 : guardedStackBitLen specR n2_p2 = 2 * q + 6 + guardedStackBitLen specR N := by
                                          rw [hn2p2_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR]; omega
                                        refine finish_step_DN c_mode (mkCL (pushD1 1 ds4) n2_p2).mode D_in (mkCL (pushD1 1 ds4) n2_p2).L N (mkCL (pushD1 1 ds4) n2_p2).R (n_ones + 5) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht)
                                          (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
                                        · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL_pushD1 (pfx_in ++ [(.L0, 0), (.L1, 0), (.LW, 0)]) ds4 1 (by omega) n2_p2
                                          have hpfx4 : D_in = (pfx_in ++ [(.L0, 0), (.L1, 0), (.LW, 0)]) ++ ds4 := by rw [hpfx_eq]; simp [List.append_assoc]
                                          have hblp4 : guardedStackBitLen specL (pfx_in ++ [(.L0, 0), (.L1, 0), (.LW, 0)]) =
                                              guardedStackBitLen specL pfx_in + 6 := by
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
                                          have htail := tm_DL_odd_D0_0_D1_0_DW_0 (encGuardedHalf specL ds4) (encGuardedHalf specR n1)
                                          have htot := mstep_add hpre_steps htail
                                          rwa [show (1 + 2 * q) + 5 = n_ones + 5 by omega] at htot
                                    | d3' + 1 =>
                                        simp only at hs; cases Option.some.inj hs
                                        set n2_fin := pushN10 1 (pushN1 3 n2)
                                        have hv_n2fin : validN n2_fin = true := validN_pushN10 1 (validN_pushN1_of_tail 3 (by omega) (validNTail_of_validN hv_n2))
                                        have hv_out : validD (pushD1 2 (decDW d3' ds4)) = true := validD_pushD1 2 (validD_decDW_sub1 hvR3)
                                        have hv2 : evalOneSidedValid guardSpec ⟨.mAR, pushD1 2 (decDW d3' ds4), n2_fin⟩ = true :=
                                          (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n2fin⟩
                                        have hn2fin_eq : n2_fin = [(.R10, 0), (.R1, 3), (.R10, q)] ++ pushN1 1 N :=
                                          congrArg (fun x => pushN10 1 (pushN1 3 (pushN1 1 x))) hn1'_eq
                                        have hu_n2fin : HalfUpdate specR N n2_fin 0 (2 * q + 9) false := by
                                          have hu := huN_prepend_pushN1 1 (by omega) [(.R10, 0), (.R1, 3), (.R10, q)] N hN_ne
                                          have hbl : guardedStackBitLen specR [(.R10, 0), (.R1, 3), (.R10, q)] + 1 = 2 * q + 9 := by
                                            dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                                          rw [hn2fin_eq, ← hbl]; exact hu
                                        have hbl_n2fin : guardedStackBitLen specR n2_fin = 2 * q + 9 + guardedStackBitLen specR N := by
                                          rw [hn2fin_eq, bitLen_append, blN_pushN1, if_neg (fun h => hN_ne h.1)]
                                          dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                                        have htm := tm_DL_odd_D0_0_D1_0_DW_ge1 (encGuardedHalf specL (decDW d3' ds4)) (encGuardedHalf specR n1)
                                        refine finish_step_DN c_mode .mAR D_in (pushD1 2 (decDW d3' ds4)) N n2_fin (n_ones + 9) hv2 ?_
                                          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                                        · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_2_decDW_sub1 (pfx_in ++ [(.L0, 0), (.L1, 0)]) d3' ds4
                                          rw [hbl_pfx2] at hrdD
                                          rw [← hpfx_ds3] at huD
                                          refine jblu_DN c_mode .mAR D_in (pushD1 2 (decDW d3' ds4)) N n2_fin (n_ones + 9) (by omega)
                                            rdD wrD 0 (2 * q + 9) pD false huD hu_n2fin
                                            (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                            (fun hm => by rw [hc_tn] at hm; nomatch hm)
                                            (fun _ => Or.inr ⟨hc_tn, rfl, by
                                              have hbl_aft : guardedStackBitLen specL (pushD1 2 (decDW d3' ds4)) =
                                                  2 + guardedStackBitLen specL (decDW d3' ds4) := blD_pushD1 2 _
                                              have hbl_dr : guardedStackBitLen specL ((.L0, 0) :: (.L1, 0) :: (.LW, d3' + 1) :: ds4) =
                                                  10 + guardedStackBitLen specL (decDW d3' ds4) := by
                                                change 1 + (1 + guardedStackBitLen specL ((.LW, d3' + 1) :: ds4)) = _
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
    have hu_n1 : HalfUpdate specR N n1 0 (2 * q + 1) false := by
      have hp10 : n1 = optN10Pfx q ++ pushN1 1 N := pushN10_pushN1_opt_eq q 1 (by omega) N hN_ne
      rw [hp10]
      have hu := huN_prepend_pushN1 1 (by omega) (optN10Pfx q) N hN_ne
      rwa [blN_optN10Pfx q] at hu
    have hbl_n1 : guardedStackBitLen specR n1 = 2 * q + 1 + guardedStackBitLen specR N := by
      rw [blN_pushN10, blN_pushN1, if_neg (fun h => hN_ne h.1)]; omega
    have hpre_even : ((((([1] : List (Fin 2)) ^ n_ones) +> encGuardedHalf specL D_rest)) <{{2}} (encGuardedHalf specR N))
        [target_tm]⊢^{2 * q + 2}
        ((encGuardedHalf specL D_rest) <{{2}} (((0 : Fin 2) >> encGuardedHalf specR n1))) := by
      rw [hn_eq, pow1_even]
      have hs1 : step target_tm ((((1 : Fin 2) >> ((([1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> encGuardedHalf specL D_rest)))) <{{2}} (encGuardedHalf specR N)) =
          some ((((([1, 1] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> encGuardedHalf specL D_rest))) <{{3}} (((1 : Fin 2) >> encGuardedHalf specR N))) :=
        step_headL (raw_C1 _ _)
      have hsw := sweep_DL_11 q ((1 : Fin 2) >> encGuardedHalf specL D_rest) ((1 : Fin 2) >> encGuardedHalf specR N)
      rw [show (([1, 0] : List (Fin 2)) ^ q) +> ((1 : Fin 2) >> encGuardedHalf specR N) =
        encGuardedHalf specR n1 from
        (Eq.trans (encN_pushN10 q (pushN1 1 N))
          (congrArg ((([1, 0] : List (Fin 2)) ^ q) +> ·) (encN_pushN1 1 N))).symm] at hsw
      have hs2 : step target_tm ((((1 : Fin 2) >> encGuardedHalf specL D_rest)) <{{3}} (encGuardedHalf specR n1)) =
          some ((encGuardedHalf specL D_rest) <{{2}} (((0 : Fin 2) >> encGuardedHalf specR n1))) :=
        step_headL (raw_D1 _ _)
      have hcomb := mstep_cons hs1 (mstep_add hsw (mstep_cons hs2 (mstep_0 _)))
      rwa [show 2 * q + (0 + 1) + 1 = 2 * q + 2 by omega] at hcomb
    obtain ⟨t_n, ht_n⟩ := encN_exists_cons_one n1 hn1_ne
    rw [ht_n] at hpre_even
    simp only [stepCLOnes, hbeq, Bool.false_eq_true, ↓reduceIte] at hs
    cases D_rest with
    | nil =>
        simp only at hs; cases Option.some.inj hs
        have hv2 : evalOneSidedValid guardSpec ⟨.mER, [(.L0, 0), (.L1, 0)], n1⟩ = true :=
          (evalValid_iff _).mpr ⟨rfl, rfl, hv_n1⟩
        have htm := tm_CL_even_empty t_n
        refine finish_step_DN c_mode .mER D_in [(.L0, 0), (.L1, 0)] N n1 (n_ones + 4) hv2 ?_
          (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
        · have huD : HalfUpdate specL D_in [(.L0, 0), (.L1, 0)] (guardedStackBitLen specL pfx_in) 2 false := by
            rw [hpfx_eq]
            exact Or.inl ⟨pfx_in, [(.L0, 0), (.L1, 0)], [], rfl, rfl, rfl, by decide, rfl⟩
          refine jblu_DN c_mode .mER D_in [(.L0, 0), (.L1, 0)] N n1 (n_ones + 4) (by omega)
            (guardedStackBitLen specL pfx_in) 2 0 (2 * q + 1) false false huD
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
        | L1 => simp only at hs; nomatch hs
        | LW =>
            simp only at hs; cases Option.some.inj hs
            have hv_p1 : validD (pushD1 1 (decDW d ds2)) = true := validD_pushD1 1 (validD_decDW d hvR)
            obtain ⟨a1, r1, h1⟩ := headD1_pushD1 1 (decDW d ds2) (by omega)
            have hv_out : validD ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d ds2)) = true := by
              rw [h1] at hv_p1 ⊢; exact hv_p1
            have hv2 : evalOneSidedValid guardSpec
                ⟨.mER, (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d ds2), n1⟩ = true :=
              (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n1⟩
            have htm := tm_CL_even_DW (encGuardedHalf specL (decDW d ds2)) t_n
            refine finish_step_DN c_mode .mER D_in ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d ds2)) N n1 (n_ones + 4) hv2 ?_
              (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
            · have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_mCL_even_DW pfx_in d ds2
              rw [← hpfx_eq] at huD
              refine jblu_DN c_mode .mER D_in _ N n1 (n_ones + 4) (by omega)
                rdD wrD 0 (2 * q + 1) pD false huD hu_n1
                (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                (fun hm => by rw [hc_tn] at hm; nomatch hm)
                (fun _ => Or.inr ⟨hc_tn, rfl, by
                  have hbl_aft : guardedStackBitLen specL ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d ds2)) =
                      5 + guardedStackBitLen specL (decDW d ds2) := by
                    change 1 + (1 + (2 + guardedStackBitLen specL (pushD1 1 (decDW d ds2)))) = _
                    rw [blD_pushD1] ; omega
                  have hbl_dr : guardedStackBitLen specL ((.LW, d) :: ds2) =
                      4 + guardedStackBitLen specL (decDW d ds2) :=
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
        | L0 =>
            match d with
            | 0 =>
                simp only at hs; cases Option.some.inj hs
                have hv_ds2 : validD ds2 = true := validD_tail hvR
                have hv_out : validD (pushD0 1 (pushD1 1 ds2)) = true := validD_pushD0 1 (validD_pushD1 1 hv_ds2)
                have hv2 : evalOneSidedValid guardSpec ⟨.mER, pushD0 1 (pushD1 1 ds2), n1⟩ = true :=
                  (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n1⟩
                have htm := tm_CL_even_D0_0 (encGuardedHalf specL ds2) t_n
                refine finish_step_DN c_mode .mER D_in (pushD0 1 (pushD1 1 ds2)) N n1 (n_ones + 4) hv2 ?_
                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                · have ⟨hu_d, _⟩ := huD_pushD0_le2_pushD1 1 1 (Or.inl rfl) (by omega) ds2
                  have huD := hu_prepend specL (pfx_in ++ [(.L0, 0)]) hu_d
                  have hpfx2 : D_in = (pfx_in ++ [(.L0, 0)]) ++ ds2 := by rw [hpfx_eq]; simp [List.append_assoc]
                  have hblp : guardedStackBitLen specL (pfx_in ++ [(.L0, 0)]) = guardedStackBitLen specL pfx_in + 1 := by
                    rw [bitLen_append]; rfl
                  rw [← hpfx2, hblp] at huD
                  refine jblu_DN c_mode .mER D_in (pushD0 1 (pushD1 1 ds2)) N n1 (n_ones + 4) (by omega)
                    (guardedStackBitLen specL pfx_in + 1) 2 0 (2 * q + 1) false false huD hu_n1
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
                have hv_dec : validD ((.L0, d') :: ds2) = true := validD_decD0_dec hvR
                have hv2 : evalOneSidedValid guardSpec
                    ⟨.mER, (.L0, 0) :: (.L1, 0) :: (.L0, d') :: ds2, n1⟩ = true :=
                  (evalValid_iff _).mpr ⟨rfl, hv_dec, hv_n1⟩
                have htm := tm_CL_even_D0_ge1 ((([0] : List (Fin 2)) ^ d') +> encGuardedHalf specL ds2) t_n
                refine finish_step_DN c_mode .mER D_in ((.L0, 0) :: (.L1, 0) :: (.L0, d') :: ds2) N n1 (n_ones + 4) hv2 ?_
                  (fun ht _ => by rw [hc_tn] at ht; nomatch ht) (fun _ _ => ?_) ?_
                · have huD : HalfUpdate specL D_in ((.L0, 0) :: (.L1, 0) :: (.L0, d') :: ds2)
                      (guardedStackBitLen specL pfx_in + 1) 2 (decide (2 ≤ d' + 1)) := by
                    rw [hpfx_eq]
                    refine Or.inr ⟨pfx_in, [(.L0, 0), (.L1, 0)], .L0, d' + 1, d', ds2, rfl, rfl, by decide, ?_, ?_, ?_⟩
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                    · dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega
                    · exact decide_eq_decide.mpr ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
                  refine jblu_DN c_mode .mER D_in _ N n1 (n_ones + 4) (by omega)
                    (guardedStackBitLen specL pfx_in + 1) 2 0 (2 * q + 1) (decide (2 ≤ d' + 1)) false huD hu_n1
                    (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                    (fun hm => by rw [hc_tn] at hm; nomatch hm)
                    (fun _ => Or.inr ⟨hc_tn, rfl, by
                      have hbl_aft : guardedStackBitLen specL ((.L0, 0) :: (.L1, 0) :: (.L0, d') :: ds2) =
                          2 + guardedStackBitLen specL ((.L0, d') :: ds2) := by
                        change 1 + (1 + guardedStackBitLen specL ((.L0, d') :: ds2)) = _ ; omega
                      have hbl_dr : guardedStackBitLen specL ((.L0, d' + 1) :: ds2) =
                          1 + guardedStackBitLen specL ((.L0, d') :: ds2) := by
                        simp only [guardedStackBitLen_nil, guardedStackBitLen_cons, blD_D0] ; omega
                      change _ ≤ 0 + _ + _; omega⟩)
                    (fun hf => nomatch hf)
                · have hdec0 : decD0 (d' + 1) ds2 = (.L0, d') :: ds2 := rfl
                  rw [hc_eval]; rw [encD_cons_D0_dec, hdec0, encD_cons_D0] at hpre_even ⊢
                  have hd := gsDir_add (by omega) hpre_even htm.2
                  rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at hd
                · have hdec0 : decD0 (d' + 1) ds2 = (.L0, d') :: ds2 := rfl
                  rw [hc_eval, encD_cons_D0_dec, hdec0, encD_cons_D0]
                  simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, ht_n]
                  rw [encD_cons_D0_dec, hdec0, encD_cons_D0] at hpre_even
                  have htot := mstep_add hpre_even htm.1
                  rwa [show (2 * q + 2) + 4 = n_ones + 4 by omega] at htot

private lemma step_sound_mAR_N10_ge2_fallback (dn' : ℕ) (D : List (TokL × ℕ)) (ns : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN ((.R10, dn' + 2) :: ns) = true)
    (hs : some ⟨.mFL, pushD0 2 (pushD1 1 D), pushN1 1 (decN10 (dn' + 1) ns)⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mAR) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mAR) (D)) (gsEffCushionLen specR (modePfxR .mAR) ((.R10, dn' + 2) :: ns))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (D) s'.L ((.R10, dn' + 2) :: ns) s'.R n ∧
      (modeIsRight .mAR = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAR, D, (.R10, dn' + 2) :: ns⟩) n Dir.left) ∧
      (modeIsRight .mAR = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAR, D, (.R10, dn' + 2) :: ns⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mAR, D, (.R10, dn' + 2) :: ns⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases Option.some.inj hs
  have hv_d' := validD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ 1) hvD
  have hv_n' := validN_pushN1_of_tail 1 (by omega) (validN_decN10_succ (dn' + 1) hvN)
  have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD0 2 (pushD1 1 D), pushN1 1 (decN10 (dn' + 1) ns)⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
  have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 2 1 (Or.inr rfl) (by omega) D
  have ⟨huN, hblN⟩ := huN_N10_ge2_fallback dn' ns
  have htm := tm_mAR_10_10 (encGuardedHalf specL D) ((([1, 0] : List (Fin 2)) ^ (dn' + 1)) +> encGuardedHalf specR ns)
  refine finish_step_DN .mAR .mFL D (pushD0 2 (pushD1 1 D)) ((.R10, dn' + 2) :: ns) (pushN1 1 (decN10 (dn' + 1) ns)) 6 hv2 ?_
    (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
  · refine jblu_DN .mAR .mFL _ _ _ _ 6 (by omega) 0 3 4 1 false true huD huN
      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
      (fun hf => nomatch hf) (fun _ => Or.inr ⟨rfl, rfl, by dsimp [cushionD]; omega⟩)
  · simp only [evalStackCfg, encN_cons_N10, show dn' + 2 + 1 = 2 + (dn' + 1) by omega,
      list_pow_add ([1, 0] : List (Fin 2)) 2 (dn' + 1), append_assoc_lb]
    exact htm.2
  · simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ 1) hvD, encN_cons_N10, encN_pushN1]
    have heq_n : (([1, 0] : List (Fin 2)) ^ (dn' + 2 + 1)) +> encGuardedHalf specR ns =
        (1 : Fin 2) >> (0 : Fin 2) >> (1 : Fin 2) >> (0 : Fin 2) >>
          ((([1, 0] : List (Fin 2)) ^ (dn' + 1)) +> encGuardedHalf specR ns) := by
      rw [show dn' + 2 + 1 = 2 + (dn' + 1) by omega, list_pow_add ([1, 0] : List (Fin 2)) 2 (dn' + 1), append_assoc_lb]; rfl
    have heq_n2 : (([1] : List (Fin 2)) ^ 1) +> encGuardedHalf specR (decN10 (dn' + 1) ns) =
        (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ (dn' + 1)) +> encGuardedHalf specR ns) := by
      change (1 : Fin 2) >> encGuardedHalf specR (decN10 (dn' + 1) ns) = _
      cases dn' with
      | zero => simp [decN10, encN_cons_N10]
      | succ d'' => simp [decN10, encN_cons_N10]
    rw [heq_n, heq_n2]; exact htm.1

private lemma step_sound_mAR (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mAR, D, N⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mAR) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mAR) (D)) (gsEffCushionLen specR (modePfxR .mAR) (N))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (D) s'.L (N) s'.R n ∧
      (modeIsRight .mAR = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAR, D, N⟩) n Dir.left) ∧
      (modeIsRight .mAR = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mAR, D, N⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mAR, D, N⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases N with
  | nil => nomatch hvN
  | cons fN ns =>
      rcases fN with ⟨tN, dn⟩
      cases tN with
      | R1 =>
          obtain ⟨e, ns2, rfl⟩ := validN_cons_N1_head hvN
          have hv_n10 : validN ((.R10, e) :: ns2) = true := validN_tail_cons hvN
          cases e with
          | zero =>
              cases ns2 with
              | nil =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  set ds_out := pushD1 (dn + 3) D
                  have hv_out : validD ds_out = true := validD_pushD1 (dn + 3) hvD
                  have hv2 : evalOneSidedValid guardSpec (mkCL ds_out [(.R10, 0)]) = true :=
                    (evalValid_iff _).mpr ⟨headD_mkCL hv_out _, validD_mkCL hv_out _, mkCL_fieldN_valid _ rfl⟩
                  have hsw := sweep_AR_1 (dn + 1) (encGuardedHalf specL D) (encGuardedHalf specR [(.R10, 0)])
                  have htm := tm_mAR_10_empty ((([1] : List (Fin 2)) ^ (dn + 1)) +> encGuardedHalf specL D)
                  refine finish_step_DN .mAR (mkCL ds_out [(.R10, 0)]).mode D (mkCL ds_out [(.R10, 0)]).L
                    [(.R1, dn), (.R10, 0)] (mkCL ds_out [(.R10, 0)]).R (dn + 4) hv2 ?_
                    (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                  · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL_pushD1 [] D (dn + 3) (by omega) [(.R10, 0)]
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
                    have huN : HalfUpdate specR [(.R1, dn), (.R10, 0)] [(.R10, 0)] (dn + 1) 0 false := by
                      refine Or.inl ⟨[(.R1, dn)], [], [(.R10, 0)], rfl, rfl, ?_, rfl, rfl⟩
                      dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                    rw [mkCL_fieldN]
                    refine jblu_DN .mAR (mkCL ds_out [(.R10, 0)]).mode D _ _ [(.R10, 0)] (dn + 4) (by omega)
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
                  have hv2 : evalOneSidedValid guardSpec ⟨.mER, pushD0 1 (pushD1 (dn + 2) D), f3 :: ns3⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hv_d', hv_tail3⟩
                  have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 1 (dn + 2) (Or.inl rfl) (by omega) D
                  have huN : HalfUpdate specR ((.R1, dn) :: (.R10, 0) :: f3 :: ns3) (f3 :: ns3) (dn + 3) 0 false := by
                    refine Or.inl ⟨[(.R1, dn), (.R10, 0)], [], f3 :: ns3, rfl, rfl, ?_, rfl, rfl⟩
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                  obtain ⟨t_f, ht_f⟩ := encN_exists_cons_one (f3 :: ns3) (List.cons_ne_nil _ _)
                  have hsw := sweep_AR_1 (dn + 1) (encGuardedHalf specL D) (encGuardedHalf specR ((.R10, 0) :: f3 :: ns3))
                  have htm := tm_mAR_10_cons ((([1] : List (Fin 2)) ^ (dn + 1)) +> encGuardedHalf specL D) t_f
                  refine finish_step_DN .mAR .mER D (pushD0 1 (pushD1 (dn + 2) D))
                    ((.R1, dn) :: (.R10, 0) :: f3 :: ns3) (f3 :: ns3) (dn + 5) hv2 ?_
                    (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                  · rw [show 1 + (dn + 2) = dn + 3 by omega] at huD
                    refine jblu_DN .mAR .mER _ _ _ _ (dn + 5) (by omega) 0 (dn + 3) (dn + 3) 0 false false huD huN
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
              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD0 2 (pushD1 (dn + 2) D), pushN1 1 (decN10 e' ns2)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 2 (dn + 2) (Or.inr rfl) (by omega) D
              have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN_eq⟩ := huN_N1_N10_succ_tail [(.R1, dn)] e' ns2
              have hbl_pfx : guardedStackBitLen specR [(.R1, dn)] = dn + 1 := blN_N1 dn
              rw [hbl_pfx] at hrdN hpN_eq
              rw [List.singleton_append] at huN hpN_eq
              have hsw := sweep_AR_1 (dn + 1) (encGuardedHalf specL D) (encGuardedHalf specR ((.R10, e' + 1) :: ns2))
              have htm := tm_mAR_10_10 ((([1] : List (Fin 2)) ^ (dn + 1)) +> encGuardedHalf specL D)
                ((([1, 0] : List (Fin 2)) ^ e') +> encGuardedHalf specR ns2)
              refine finish_step_DN .mAR .mFL D (pushD0 2 (pushD1 (dn + 2) D))
                ((.R1, dn) :: (.R10, e' + 1) :: ns2) (pushN1 1 (decN10 e' ns2)) (dn + 7) hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · rw [show 2 + (dn + 2) = dn + 4 by omega] at huD
                refine jblu_DN .mAR .mFL _ _ _ _ (dn + 7) (by omega) 0 (dn + 4) rdN wrN false pN huD huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun hf => nomatch hf) (fun hp => Or.inr ⟨rfl, rfl, by have := hpN_eq hp; dsimp [cushionD]; omega⟩)
              · simp only [evalStackCfg, encN_cons_N1]
                rw [encN_cons_N10, show e' + 1 + 1 = 2 + e' by omega, list_pow_add ([1, 0] : List (Fin 2)) 2 e', append_assoc_lb] at hsw ⊢
                have hd := gsDir_add (by omega) hsw htm.2
                rwa [show dn + 1 + 6 = dn + 7 by omega] at hd
              · simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ dn + 2) hvD, encN_cons_N1, encN_pushN1]
                rw [encN_cons_N10, show e' + 1 + 1 = 2 + e' by omega, list_pow_add ([1, 0] : List (Fin 2)) 2 e', append_assoc_lb] at hsw ⊢
                have heq_n2 : (([1] : List (Fin 2)) ^ 1) +> encGuardedHalf specR (decN10 e' ns2) =
                    (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ e') +> encGuardedHalf specR ns2) := by
                  change (1 : Fin 2) >> encGuardedHalf specR (decN10 e' ns2) = _
                  cases e' with
                  | zero => simp [decN10, list_pow_zero]
                  | succ e'' => simp [decN10, encN_cons_N10]
                have htot := mstep_add hsw htm.1
                rw [heq_n2, show dn + 2 = 1 + (dn + 1) by omega, list_pow_add ([1] : List (Fin 2)) 1 (dn + 1), append_assoc_lb]
                rwa [show dn + 1 + 6 = dn + 7 by omega] at htot
      | R10 =>
          match dn with
          | 0 =>
              cases ns with
              | nil =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  set ds_out := pushD1 2 D
                  have hv_out : validD ds_out = true := validD_pushD1 2 hvD
                  have hv2 : evalOneSidedValid guardSpec (mkCL ds_out [(.R10, 0)]) = true :=
                    (evalValid_iff _).mpr ⟨headD_mkCL hv_out _, validD_mkCL hv_out _, mkCL_fieldN_valid _ rfl⟩
                  have htm := tm_mAR_10_empty (encGuardedHalf specL D)
                  refine finish_step_DN .mAR (mkCL ds_out [(.R10, 0)]).mode D (mkCL ds_out [(.R10, 0)]).L
                    [(.R10, 0)] (mkCL ds_out [(.R10, 0)]).R 3 hv2 ?_
                    (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
                  · have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL_pushD1 [] D 2 (by omega) [(.R10, 0)]
                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
                    rw [mkCL_fieldN]
                    refine jblu_DN .mAR (mkCL ds_out [(.R10, 0)]).mode D _ [(.R10, 0)] [(.R10, 0)] 3 (by omega)
                      rdD wrD 0 0 false false huD (hu_id specR _) (by omega) (by omega)
                      (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => by rw [towardN_mkCL] at hm; nomatch hm)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encN_cons_N10, encN_nil]; exact htm.2
                  · rw [eval_mkCL_eta]; simp only [evalStackCfg, ds_out, encD_pushD1, encN_single_N10_0]
                    have h1 := htm.1; rwa [zero_cons_default] at h1
              | cons f2 ns2 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv_tail2 : validN (f2 :: ns2) = true := validN_tail_cons hvN
                  have hv_d' := validD_pushD0_le2_pushD1 (Or.inl rfl) (by omega : 1 ≤ 1) hvD
                  have hv2 : evalOneSidedValid guardSpec ⟨.mER, pushD0 1 (pushD1 1 D), f2 :: ns2⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hv_d', hv_tail2⟩
                  have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 1 1 (Or.inl rfl) (by omega) D
                  have huN : HalfUpdate specR ((.R10, 0) :: f2 :: ns2) (f2 :: ns2) 2 0 false := by
                    refine Or.inl ⟨[(.R10, 0)], [], f2 :: ns2, rfl, rfl, ?_, rfl, rfl⟩
                    decide
                  obtain ⟨t_f, ht_f⟩ := encN_exists_cons_one (f2 :: ns2) (List.cons_ne_nil _ _)
                  have htm := tm_mAR_10_cons (encGuardedHalf specL D) t_f
                  refine finish_step_DN .mAR .mER D (pushD0 1 (pushD1 1 D))
                    ((.R10, 0) :: f2 :: ns2) (f2 :: ns2) 4 hv2 ?_
                    (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                  · refine jblu_DN .mAR .mER _ _ _ _ 4 (by omega) 0 2 2 0 false false huD huN
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
                      (fun _ => ⟨Or.inr (by dsimp [cushionD]; omega), rfl⟩) (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_pushD0_le2_pushD1 (Or.inl rfl) (by omega : 1 ≤ 1) hvD, encN_cons_N10, ht_f]
                    exact htm
          | 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' := validD_pushD0_le2_pushD1 (Or.inr rfl) (by omega : 1 ≤ 1) hvD
              have hv_n' := validN_pushN1_of_tail 1 (by omega) (validNTail_of_tail hvN)
              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD0 2 (pushD1 1 D), pushN1 1 ns⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨huD, hblD⟩ := huD_pushD0_le2_pushD1 2 1 (Or.inr rfl) (by omega) D
              have ⟨rdN, wrN, huN, hrdN, hwrN⟩ := huN_N10_1_pushN1_1 ns
              have htm := tm_mAR_10_10 (encGuardedHalf specL D) (encGuardedHalf specR ns)
              refine finish_step_DN .mAR .mFL D (pushD0 2 (pushD1 1 D))
                ((.R10, 1) :: ns) (pushN1 1 ns) 6 hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mAR .mFL _ _ _ _ 6 (by omega) 0 3 rdN wrN false false huD huN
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
                      | L0 => exact step_sound_mAR_N10_ge2_fallback dn' ((.L0, dd) :: restD) (f_n :: r_n) s' hvD hvN hs
                      | LW => exact step_sound_mAR_N10_ge2_fallback dn' ((.LW, dd) :: restD) (f_n :: r_n) s' hvD hvN hs
                      | L1 =>
                          cases dd with
                          | succ dd' => exact step_sound_mAR_N10_ge2_fallback dn' ((.L1, dd' + 1) :: restD) (f_n :: r_n) s' hvD hvN hs
                          | zero =>
                              set k := dn' / 2 + 1
                              have hk : 1 ≤ k := by omega
                              change (match consumeZeros (4 * k - 3) restD with
                                | some rem_tail =>
                                    if ((dn' + 3) % 2 == 1) = true then
                                      some ⟨.mAR, mkDAsweepOdd k rem_tail, f_n :: r_n⟩
                                    else
                                      some ⟨.mER, mkDAsweepEven k rem_tail, f_n :: r_n⟩
                                | none =>
                                    some ⟨.mFL, pushD0 2 (pushD1 1 ((.L1, 0) :: restD)), pushN1 1 (decN10 (dn' + 1) (f_n :: r_n))⟩) = some s' at hs
                              cases hcons : consumeZeros (4 * k - 3) restD with
                              | none =>
                                  rw [hcons] at hs
                                  exact step_sound_mAR_N10_ge2_fallback dn' ((.L1, 0) :: restD) (f_n :: r_n) s' hvD hvN hs
                              | some rem_tail =>
                                  rw [hcons] at hs
                                  dsimp only at hs
                                  have hv_rem_and_enc := consumeZeros_spec (4 * k - 3) (validD_tail hvD) hcons
                                  have hv_rem : validD rem_tail = true := hv_rem_and_enc.1
                                  have henc_cz : encGuardedHalf specL restD =
                                      (([0] : List (Fin 2)) ^ (4 * k - 3)) +> encGuardedHalf specL rem_tail := hv_rem_and_enc.2
                                  have hbl_cz := blD_consumeZeros_le (4 * k - 3) hcons
                                  have hlb := asweep_bounds k hk
                                  obtain ⟨t_n, ht_n⟩ := encN_exists_cons_one (f_n :: r_n) (List.cons_ne_nil _ _)
                                  have huN : HalfUpdate specR ((.R10, dn' + 2) :: f_n :: r_n) (f_n :: r_n) (2 * (dn' + 3)) 0 false := by
                                    refine Or.inl ⟨[(.R10, dn' + 2)], [], f_n :: r_n, rfl, rfl, ?_, rfl, rfl⟩
                                    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
                                  by_cases hpar : (dn' + 3) % 2 = 1
                                  · have hbeq : ((dn' + 3) % 2 == 1) = true := beq_iff_eq.mpr hpar
                                    rw [if_pos hbeq] at hs; cases Option.some.inj hs
                                    have hdn_eq : dn' + 3 = 2 * k + 1 := by omega
                                    have ⟨hn_pos, hbd_odd⟩ := asweep_odd_arith k hk
                                    have hv2 : evalOneSidedValid guardSpec ⟨.mAR, mkDAsweepOdd k rem_tail, f_n :: r_n⟩ = true :=
                                      (evalValid_iff _).mpr ⟨rfl, validD_mkDAsweepOdd k hv_rem, hv_tail_n⟩
                                    have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_gt⟩ := huD_asweep_odd k hk hvD hcons
                                    have hbl_ge : guardedStackBitLen specL ((.L1, 0) :: restD) ≤ guardedStackBitLen specL (mkDAsweepOdd k rem_tail) := by
                                      rw [blD_mkDAsweepOdd k rem_tail hv_rem]
                                      change guardedFrameBitLen specL (.L1, 0) + guardedStackBitLen specL restD ≤ _
                                      rw [blD_D1] ; omega
                                    refine finish_step_DN .mAR .mAR ((.L1, 0) :: restD) (mkDAsweepOdd k rem_tail)
                                      ((.R10, dn' + 2) :: f_n :: r_n) (f_n :: r_n) (34 * 2 ^ k - 4 * k - 38) hv2 ?_
                                      (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                                    · refine jblu_DN .mAR .mAR _ _ _ _ (34 * 2 ^ k - 4 * k - 38) hn_pos
                                        rdD wrD (2 * (dn' + 3)) 0 pD false huD huN (by omega) (by omega)
                                        (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                        (fun _ => ⟨Or.inr (by change 0 + _ ≤ 0 + _; omega), rfl⟩)
                                        (fun hp => Or.inl (by have := hpD_gt hp; change 0 + _ < 0 + _; omega))
                                        (fun hf => nomatch hf)
                                    · simp only [evalStackCfg, encD_cons_D1, encN_cons_N10, hdn_eq, ht_n, henc_cz, encD_mkDAsweepOdd k hv_rem]
                                      have hsw := sweep_AR_10_odd k hk (encGuardedHalf specL rem_tail) t_n
                                      rw [append_assoc_lb, append_assoc_lb] at hsw
                                      exact hsw
                                  · have hbeq : ((dn' + 3) % 2 == 1) = false := beq_false_of_ne hpar
                                    rw [if_neg (by rw [hbeq]; decide)] at hs; cases Option.some.inj hs
                                    have hdn_eq : dn' + 3 = 2 * k + 2 := by omega
                                    have ⟨hn_pos, hbd_even⟩ := asweep_even_arith k hk
                                    have hv2 : evalOneSidedValid guardSpec ⟨.mER, mkDAsweepEven k rem_tail, f_n :: r_n⟩ = true :=
                                      (evalValid_iff _).mpr ⟨rfl, validD_mkDAsweepEven k hv_rem, hv_tail_n⟩
                                    have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_gt⟩ := huD_asweep_even k hk hvD hcons
                                    have hbl_ge : guardedStackBitLen specL ((.L1, 0) :: restD) ≤ guardedStackBitLen specL (mkDAsweepEven k rem_tail) := by
                                      rw [blD_mkDAsweepEven k rem_tail hv_rem]
                                      change guardedFrameBitLen specL (.L1, 0) + guardedStackBitLen specL restD ≤ _
                                      rw [blD_D1] ; omega
                                    refine finish_step_DN .mAR .mER ((.L1, 0) :: restD) (mkDAsweepEven k rem_tail)
                                      ((.R10, dn' + 2) :: f_n :: r_n) (f_n :: r_n) (34 * 2 ^ k - 4 * k - 34) hv2 ?_
                                      (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
                                    · refine jblu_DN .mAR .mER _ _ _ _ (34 * 2 ^ k - 4 * k - 34) hn_pos
                                        rdD wrD (2 * (dn' + 3)) 0 pD false huD huN (by omega) (by omega)
                                        (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf)
                                        (fun _ => ⟨Or.inr (by change 0 + _ ≤ 0 + _; omega), rfl⟩)
                                        (fun hp => Or.inl (by have := hpD_gt hp; change 0 + _ < 0 + _; omega))
                                        (fun hf => nomatch hf)
                                    · simp only [evalStackCfg, encD_cons_D1, encN_cons_N10, hdn_eq, ht_n, henc_cz, encD_mkDAsweepEven k hv_rem]
                                      have hsw := sweep_AR_10_even k hk (encGuardedHalf specL rem_tail) t_n
                                      rw [append_assoc_lb, append_assoc_lb] at hsw
                                      exact hsw

private lemma step_sound_mER (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mER, D, N⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mER) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mER) (D)) (gsEffCushionLen specR (modePfxR .mER) (N))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (D) s'.L (N) s'.R n ∧
      (modeIsRight .mER = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mER, D, N⟩) n Dir.left) ∧
      (modeIsRight .mER = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mER, D, N⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mER, D, N⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases N with
  | nil => nomatch hvN
  | cons fN ns =>
      rcases fN with ⟨tN, dn⟩
      cases tN with
      | R1 =>
          obtain ⟨e, ns2, rfl⟩ := validN_cons_N1_head hvN
          have hv_tail : validN ((.R10, e) :: ns2) = true := validN_tail_cons hvN
          cases D with
          | nil =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv2 : evalOneSidedValid guardSpec ⟨.mER, [], (.R10, e) :: ns2⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, rfl, hv_tail⟩
              have huN : HalfUpdate specR ((.R1, dn) :: (.R10, e) :: ns2) ((.R10, e) :: ns2) (dn + 1) 0 false := by
                refine Or.inl ⟨[(.R1, dn)], [], (.R10, e) :: ns2, rfl, rfl, ?_, rfl, rfl⟩
                dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega
              refine finish_step_DN .mER .mER [] [] ((.R1, dn) :: (.R10, e) :: ns2) ((.R10, e) :: ns2) (dn + 1) hv2 ?_
                (fun _ hf => nomatch hf) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mER .mER [] [] _ _ (dn + 1) (by omega) 0 0 (dn + 1) 0 false false (hu_id specL []) huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inl rfl, rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_nil, encN_cons_N1]
                have hsw := sweep_ER_1 (dn + 1) default (encGuardedHalf specR ((.R10, e) :: ns2))
                rwa [pow_0_add_default] at hsw
          | cons fD restD =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' : validD (pushD0 (dn + 2) (fD :: restD)) = true := validD_pushD0 (dn + 2) hvD
              have hv_n' : validN (pushN1 1 (decN10 e ns2)) = true := validN_pushN1_of_tail 1 (by omega) (validN_decN10 e hv_tail)
              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD0 (dn + 2) (fD :: restD), pushN1 1 (decN10 e ns2)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_gt⟩ := huD_pushD0 (dn + 2) hvD
              have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN_eq⟩ := huN_N1_N10_tail [(.R1, dn)] e ns2
              have hbl_pfx : guardedStackBitLen specR [(.R1, dn)] = dn + 1 := blN_N1 dn
              rw [hbl_pfx] at hrdN hpN_eq
              rw [List.singleton_append] at huN hpN_eq
              have hsw := sweep_ER_1 (dn + 1) (encGuardedHalf specL (fD :: restD)) (encGuardedHalf specR ((.R10, e) :: ns2))
              have htm := tm_mER_N1_tail ((([0] : List (Fin 2)) ^ (dn + 1)) +> encGuardedHalf specL (fD :: restD))
                ((([1, 0] : List (Fin 2)) ^ e) +> encGuardedHalf specR ns2)
              refine finish_step_DN .mER .mFL (fD :: restD) (pushD0 (dn + 2) (fD :: restD))
                ((.R1, dn) :: (.R10, e) :: ns2) (pushN1 1 (decN10 e ns2)) (dn + 3) hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mER .mFL _ _ _ _ (dn + 3) (by omega) rdD wrD rdN wrN pD pN huD huN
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
                have heq_n2 : (([1] : List (Fin 2)) ^ 1) +> encGuardedHalf specR (decN10 e ns2) =
                    (1 : Fin 2) >> ((([1, 0] : List (Fin 2)) ^ e) +> encGuardedHalf specR ns2) := by
                  change (1 : Fin 2) >> encGuardedHalf specR (decN10 e ns2) = _
                  cases e with | zero => simp [decN10, list_pow_zero] | succ _ => simp [decN10, encN_cons_N10]
                have htot := mstep_add hsw htm.1
                rw [heq_n2, show dn + 2 = 1 + (dn + 1) by omega, list_pow_add ([0] : List (Fin 2)) 1 (dn + 1), append_assoc_lb]
                rwa [show dn + 1 + 2 = dn + 3 by omega] at htot
      | R10 =>
          have hv_dec := validN_decN10 dn hvN
          cases D with
          | nil =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_n' : validN (pushN1 3 (decN10 dn ns)) = true := validN_pushN1_of_tail 3 (by omega) hv_dec
              have hv2 : evalOneSidedValid guardSpec ⟨.mCL, [], pushN1 3 (decN10 dn ns)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, rfl, hv_n'⟩
              have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN_gt⟩ := huN_N10_pushN1_3 dn ns
              have htm := tm_mER_N10_emptyD (encGuardedHalf specR (decN10 dn ns))
              refine finish_step_DN .mER .mCL [] [] ((.R10, dn) :: ns) (pushN1 3 (decN10 dn ns)) 4 hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mER .mCL [] [] _ _ 4 (by omega) 0 0 rdN wrN false pN (hu_id specL []) huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun hf => nomatch hf) (fun hp => Or.inl (hpN_gt hp))
              · simp only [evalStackCfg, encD_nil, encN_cons_N10_dec]; exact htm.2
              · simp only [evalStackCfg, encD_nil, encN_cons_N10_dec, encN_pushN1]; exact htm.1
          | cons fD restD =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' : validD (pushD0 1 (fD :: restD)) = true := validD_pushD0 1 hvD
              have hv_n' : validN (pushN1 1 (decN10 dn ns)) = true := validN_pushN1_of_tail 1 (by omega) hv_dec
              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, pushD0 1 (fD :: restD), pushN1 1 (decN10 dn ns)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_gt⟩ := huD_pushD0 1 hvD
              have ⟨rdN, wrN, pN, huN, hrdN, hwrN, hpN_eq⟩ := huN_N1_N10_tail [] dn ns
              have hbl_nil : guardedStackBitLen specR ([] : List (TokR × ℕ)) = 0 := rfl
              rw [List.nil_append] at huN; rw [hbl_nil] at hrdN hpN_eq; rw [List.nil_append] at hpN_eq
              have htm := tm_mER_N10_consD (encGuardedHalf specL (fD :: restD)) (encGuardedHalf specR (decN10 dn ns))
              refine finish_step_DN .mER .mFL (fD :: restD) (pushD0 1 (fD :: restD))
                ((.R10, dn) :: ns) (pushN1 1 (decN10 dn ns)) 2 hv2 ?_
                (fun _ _ => ?_) (fun hf _ => nomatch hf) ?_
              · refine jblu_DN .mER .mFL _ _ _ _ 2 (by omega) rdD wrD rdN wrN pD pN huD huN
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

private lemma step_sound_mFL_D0_0_D1_0 (rest2 : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD ((.L0, 0) :: (.L1, 0) :: rest2) = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mFL, (.L0, 0) :: (.L1, 0) :: rest2, N⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mFL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mFL) ((.L0, 0) :: (.L1, 0) :: rest2)) (gsEffCushionLen specR (modePfxR .mFL) (N))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        ((.L0, 0) :: (.L1, 0) :: rest2) s'.L (N) s'.R n ∧
      (modeIsRight .mFL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, (.L0, 0) :: (.L1, 0) :: rest2, N⟩) n Dir.left) ∧
      (modeIsRight .mFL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, (.L0, 0) :: (.L1, 0) :: rest2, N⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mFL, (.L0, 0) :: (.L1, 0) :: rest2, N⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hN_ne : N ≠ [] := validN_ne_nil hvN
  have hvR : validD ((.L1, 0) :: rest2) = true := validD_tail hvD
  have hvR2 : validD rest2 = true := validD_tail hvR
  cases rest2 with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have hv2 : evalOneSidedValid guardSpec ⟨.mFL, [], pushN1 3 N⟩ = true :=
        (evalValid_iff _).mpr ⟨rfl, rfl, validN_pushN1_of_tail 3 (by omega) (validNTail_of_validN hvN)⟩
      have ⟨wrN, huN, hwrN⟩ := huN_pushN1 3 N
      have hblN := blN_pushN1_ge 3 N
      have htm := tm_mFL_D0_0_D1_0_empty (encGuardedHalf specR N)
      refine finish_step_DN .mFL .mFL [(.L0, 0), (.L1, 0)] [] N (pushN1 3 N) 3 hv2 ?_
        (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
      · refine jblu_DN .mFL .mFL _ [] N (pushN1 3 N) 3 (by omega) 2 0 0 wrN false false
          (Or.inl ⟨[(.L0, 0), (.L1, 0)], [], [], rfl, rfl, rfl, rfl, rfl⟩) huN
          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
          (fun hf => nomatch hf) (fun hf => nomatch hf)
      · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_nil, encN_pushN1]
        exact htm
  | cons f3 rest3 =>
      rcases f3 with ⟨t3, d3⟩
      cases t3 with
      | L1 => nomatch hvR
      | L0 =>
          have hvR3 := validD_tail hvR2
          match d3 with
          | 0 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, rest3, pushN1 3 N⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hvR3, validN_pushN1_of_tail 3 (by omega) (validNTail_of_validN hvN)⟩
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 3 N
              have hblN := blN_pushN1_ge 3 N
              have htm := tm_mFL_D0_0_D1_0_D0_0 (encGuardedHalf specL rest3) (encGuardedHalf specR N)
              refine finish_step_DN .mFL .mFL _ rest3 N (pushN1 3 N) 3 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
              · refine jblu_DN .mFL .mFL _ rest3 N (pushN1 3 N) 3 (by omega) 3 0 0 wrN false false
                  (Or.inl ⟨[(.L0, 0), (.L1, 0), (.L0, 0)], [], rest3, rfl, rfl, rfl, rfl, rfl⟩) huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encN_pushN1]; exact htm
          | 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_out := validD_decD0_dec hvR2
              have hv2 : evalOneSidedValid guardSpec ⟨.mFL, (.L0, 0) :: rest3, pushN1 3 N⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_out, validN_pushN1_of_tail 3 (by omega) (validNTail_of_validN hvN)⟩
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 3 N
              have hblN := blN_pushN1_ge 3 N
              have huD : HalfUpdate specL ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest3) ((.L0, 0) :: rest3) 3 0 false := by
                refine Or.inr ⟨[(.L0, 0), (.L1, 0)], [], .L0, 1, 0, rest3, rfl, rfl, by decide,
                  by decide, by decide, rfl⟩
              have htm := tm_mFL_D0_0_D1_0_D0_0 ((0 : Fin 2) >> encGuardedHalf specL rest3) (encGuardedHalf specR N)
              refine finish_step_DN .mFL .mFL _ ((.L0, 0) :: rest3) N (pushN1 3 N) 3 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
              · refine jblu_DN .mFL .mFL _ _ N (pushN1 3 N) 3 (by omega) 3 0 0 wrN false false huD huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encN_pushN1]; exact htm
          | 2 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_n' := validN_pushN1_of_tail 5 (by omega) (validNTail_of_validN hvN)
              have hv2 : evalOneSidedValid guardSpec (mkCL rest3 (pushN1 5 N)) = true :=
                (evalValid_iff _).mpr ⟨headD_mkCL hvR3 _, validD_mkCL hvR3 _, mkCL_fieldN_valid _ hv_n'⟩
              have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL [(.L0, 0), (.L1, 0), (.L0, 2)] rest3 (pushN1 5 N)
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 5 N
              have hblN := blN_pushN1_ge 5 N
              have htm := tm_mFL_D0_0_D1_0_D0_2 (encGuardedHalf specL rest3) (encGuardedHalf specR N)
              refine finish_step_DN .mFL (mkCL rest3 (pushN1 5 N)).mode _
                (mkCL rest3 (pushN1 5 N)).L N (mkCL rest3 (pushN1 5 N)).R 5 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
              · rw [mkCL_fieldN]
                refine jblu_DN .mFL (mkCL rest3 (pushN1 5 N)).mode _ _ _ (pushN1 5 N) 5 (by omega)
                  rdD wrD 0 wrN false false huD huN (by omega) (by omega)
                  (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · rw [eval_mkCL_eta]; simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encN_pushN1]; exact htm
          | d3' + 3 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_out := validD_pushD1 1 (validD_decD0_sub3 hvR2)
              have hv2 : evalOneSidedValid guardSpec ⟨.mAR, pushD1 1 (decD0 d3' rest3), pushN1 5 N⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_out, validN_pushN1_of_tail 5 (by omega) (validNTail_of_validN hvN)⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_1_decD0_sub3 [(.L0, 0), (.L1, 0)] d3' rest3
              have hblp : guardedStackBitLen specL [(.L0, 0), (.L1, 0)] = 2 := by decide
              rw [hblp] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 5 N
              have hblN := blN_pushN1_ge 5 N
              have htm := tm_mFL_D0_0_D1_0_D0_ge3 (encGuardedHalf specL (decD0 d3' rest3)) (encGuardedHalf specR N)
              refine finish_step_DN .mFL .mAR _ (pushD1 1 (decD0 d3' rest3)) N (pushN1 5 N) 6 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · refine jblu_DN .mFL .mAR _ _ _ _ 6 (by omega) rdD wrD 0 wrN pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun _ => Or.inr ⟨rfl, rfl, by
                    have hbl_aft : guardedStackBitLen specL (pushD1 1 (decD0 d3' rest3)) =
                        1 + guardedStackBitLen specL (decD0 d3' rest3) := blD_pushD1 1 _
                    have hbl_dr : guardedStackBitLen specL ((.L0, 0) :: (.L1, 0) :: (.L0, d3' + 3) :: rest3) =
                        6 + guardedStackBitLen specL (decD0 d3' rest3) := by
                      change 1 + (1 + guardedStackBitLen specL ((.L0, d3' + 3) :: rest3)) = _
                      rw [blD_cons_decD0_sub3] ; omega
                    change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0_sub3]; exact htm.2
              · simp only [evalStackCfg, encD_pushD1, encN_pushN1]; rw [encD_cons_D0, encD_cons_D1, encD_cons_D0_sub3]; exact htm.1
      | LW =>
          match d3 with
          | 0 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hvR3 := validD_tail hvR2
              have hv_p1 := validD_pushD1 1 hvR3
              have hv_n' := validN_pushN1_of_tail 5 (by omega) (validNTail_of_validN hvN)
              have hv2 : evalOneSidedValid guardSpec (mkCL (pushD1 1 rest3) (pushN1 5 N)) = true :=
                (evalValid_iff _).mpr ⟨headD_mkCL hv_p1 _, validD_mkCL hv_p1 _, mkCL_fieldN_valid _ hv_n'⟩
              have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL_pushD1 [(.L0, 0), (.L1, 0), (.LW, 0)] rest3 1 (by omega) (pushN1 5 N)
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 5 N
              have hblN := blN_pushN1_ge 5 N
              have htm := tm_mFL_D0_0_D1_0_DW_0 (encGuardedHalf specL rest3) (encGuardedHalf specR N)
              refine finish_step_DN .mFL (mkCL (pushD1 1 rest3) (pushN1 5 N)).mode _
                (mkCL (pushD1 1 rest3) (pushN1 5 N)).L N (mkCL (pushD1 1 rest3) (pushN1 5 N)).R 5 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
              · rw [mkCL_fieldN]
                refine jblu_DN .mFL (mkCL (pushD1 1 rest3) (pushN1 5 N)).mode _ _ _ (pushN1 5 N) 5 (by omega)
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
                  ⟨.mAR, pushD1 2 (decDW d3' rest3), pushN10 1 (pushN1 6 N)⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_out, hv_n'⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_2_decDW_sub1 [(.L0, 0), (.L1, 0)] d3' rest3
              have hblp : guardedStackBitLen specL [(.L0, 0), (.L1, 0)] = 2 := by decide
              rw [hblp] at hrdD
              have huN : HalfUpdate specR N (pushN10 1 (pushN1 6 N)) 0 8 false := by
                have hu := huN_prepend_pushN1 6 (by omega) [(.R10, 0)] N hN_ne
                have hbl : guardedStackBitLen specR [(.R10, 0)] + 6 = 8 := by decide
                rw [pushN10_pushN1_eq 1 6 (by omega) N hN_ne, ← hbl]; exact hu
              have hblN : 8 + guardedStackBitLen specR N ≤ guardedStackBitLen specR (pushN10 1 (pushN1 6 N)) := by
                rw [blN_pushN10, blN_pushN1] ; omega
              have htm := tm_mFL_D0_0_D1_0_DW_ge1 (encGuardedHalf specL (decDW d3' rest3)) (encGuardedHalf specR N)
              refine finish_step_DN .mFL .mAR _ (pushD1 2 (decDW d3' rest3)) N (pushN10 1 (pushN1 6 N)) 9 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · refine jblu_DN .mFL .mAR _ _ _ _ 9 (by omega) rdD wrD 0 8 pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun _ => Or.inr ⟨rfl, rfl, by
                    have hbl_aft : guardedStackBitLen specL (pushD1 2 (decDW d3' rest3)) =
                        2 + guardedStackBitLen specL (decDW d3' rest3) := blD_pushD1 2 _
                    have hbl_dr : guardedStackBitLen specL ((.L0, 0) :: (.L1, 0) :: (.LW, d3' + 1) :: rest3) =
                        10 + guardedStackBitLen specL (decDW d3' rest3) := by
                      change 1 + (1 + guardedStackBitLen specL ((.LW, d3' + 1) :: rest3)) = _
                      rw [blD_cons_decDW_sub1] ; omega
                    change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_cons_DW_succ]; exact htm.2
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1, encD_cons_DW_succ, encD_pushD1, encN_pushN10, encN_pushN1]; exact htm.1

private lemma step_sound_mFL_D0_0 (rest : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD ((.L0, 0) :: rest) = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mFL, (.L0, 0) :: rest, N⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mFL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mFL) ((.L0, 0) :: rest)) (gsEffCushionLen specR (modePfxR .mFL) (N))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        ((.L0, 0) :: rest) s'.L (N) s'.R n ∧
      (modeIsRight .mFL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, (.L0, 0) :: rest, N⟩) n Dir.left) ∧
      (modeIsRight .mFL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, (.L0, 0) :: rest, N⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mFL, (.L0, 0) :: rest, N⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  have hvR := validD_tail hvD
  cases rest with
  | nil => nomatch hvD
  | cons f2 rest2 =>
      rcases f2 with ⟨t2, d2⟩
      cases t2 with
      | L0 => nomatch hvD
      | LW =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hv_p1 := validD_pushD1 1 (validD_decDW d2 hvR)
          obtain ⟨a1, r1, h1⟩ := headD1_pushD1 1 (decDW d2 rest2) (by omega)
          have hv_res : validD ((.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 rest2)) = true := by
            rw [h1] at hv_p1 ⊢; exact hv_p1
          have hv2 : evalOneSidedValid guardSpec
              ⟨.mAR, (.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 rest2), pushN1 2 N⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, hv_res, validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_D1_0_D0_0_pushD1_1_decDW [(.L0, 0)] d2 rest2
          have hblp : guardedStackBitLen specL [(.L0, 0)] = 1 := blD_D0 0
          rw [hblp] at hrdD
          have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
          have hblN := blN_pushN1_ge 2 N
          have htm := tm_mFL_D0_0_DW (encGuardedHalf specL (decDW d2 rest2)) (encGuardedHalf specR N)
          refine finish_step_DN .mFL .mAR ((.L0, 0) :: (.LW, d2) :: rest2)
            ((.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 rest2)) N (pushN1 2 N) 3 hv2 ?_
            (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mFL .mAR _ _ _ _ 3 (by omega) rdD wrD 0 wrN pD false huD huN
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun _ => Or.inr ⟨rfl, rfl, by
                have hbl_aft : guardedStackBitLen specL ((.L1, 0) :: (.L0, 0) :: pushD1 1 (decDW d2 rest2)) =
                    3 + guardedStackBitLen specL (decDW d2 rest2) := by
                  change 1 + (1 + guardedStackBitLen specL (pushD1 1 (decDW d2 rest2))) = _
                  rw [blD_pushD1] ; omega
                have hbl_dr : guardedStackBitLen specL ((.L0, 0) :: (.LW, d2) :: rest2) =
                    5 + guardedStackBitLen specL (decDW d2 rest2) := by
                  change 1 + guardedStackBitLen specL ((.LW, d2) :: rest2) = _
                  rw [blD_cons_decDW] ; omega
                change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              (fun hf => nomatch hf)
          · simp only [evalStackCfg, encD_cons_D0, encD_cons_DW_dec]; exact htm.2
          · simp only [evalStackCfg, encD_cons_D0, encD_cons_DW_dec, encD_cons_D1, encD_pushD1, encN_pushN1]; exact htm.1
      | L1 =>
          match d2 with
          | d2' + 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d1 := validD_D1_any (d2' + 1) d2' hvR
              have hv_out := validD_pushD0 1 (validD_decD1 d2' hv_d1)
              have hv2 : evalOneSidedValid guardSpec ⟨.mER, pushD0 1 (decD1 d2' rest2), pushN1 2 N⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_out, validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, hpD_le⟩ := huD_pushD0_1_decD1 [(.L0, 0)] d2' rest2 hv_d1
              have hblp : guardedStackBitLen specL [(.L0, 0)] = 1 := blD_D0 0
              rw [hblp] at hrdD hpD_le
              rw [List.singleton_append] at huD hpD_le
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
              have hblN := blN_pushN1_ge 2 N
              have htm := tm_mFL_D0_0_D1_ge1 (encGuardedHalf specL (decD1 d2' rest2)) (encGuardedHalf specR N)
              refine finish_step_DN .mFL .mER ((.L0, 0) :: (.L1, d2' + 1) :: rest2)
                (pushD0 1 (decD1 d2' rest2)) N (pushN1 2 N) 3 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · refine jblu_DN .mFL .mER _ _ _ _ 3 (by omega) rdD wrD 0 wrN pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun hp => Or.inr ⟨rfl, rfl, by have := hpD_le hp; change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1_succ]; exact htm.2
              · simp only [evalStackCfg, encD_cons_D0, encD_cons_D1_succ, encD_pushD0 1 (validD_decD1 d2' hv_d1), encN_pushN1]
                exact htm.1
          | 0 => exact step_sound_mFL_D0_0_D1_0 rest2 N s' hvD hvN hs

private lemma step_sound_mFL (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mFL, D, N⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mFL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mFL) (D)) (gsEffCushionLen specR (modePfxR .mFL) (N))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (D) s'.L (N) s'.R n ∧
      (modeIsRight .mFL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, D, N⟩) n Dir.left) ∧
      (modeIsRight .mFL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, D, N⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mFL, D, N⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases D with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have hv_n' : validN (pushN1 2 N) = true := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)
      have hv2 : evalOneSidedValid guardSpec ⟨.mAR, [(.L1, 0)], pushN1 2 N⟩ = true :=
        (evalValid_iff _).mpr ⟨rfl, rfl, hv_n'⟩
      have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
      have htm := tm_mFL_empty (encGuardedHalf specR N)
      refine finish_step_DN .mFL .mAR [] [(.L1, 0)] N (pushN1 2 N) 3 hv2 ?_
        (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
      · refine jblu_DN .mFL .mAR [] [(.L1, 0)] N (pushN1 2 N) 3 (by omega) 0 1 0 wrN false false
          (Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩) huN
          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
          (fun hf => nomatch hf) (fun hf => nomatch hf)
      · simp only [evalStackCfg, encD_nil]; exact htm.2
      · simp only [evalStackCfg, encD_nil, encD_cons_D1, encN_pushN1]; exact htm.1
  | cons fD rest =>
      rcases fD with ⟨tD, d⟩
      cases tD with
      | L1 => simp only [stepStack] at hs; nomatch hs
      | LW =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hv2 : evalOneSidedValid guardSpec ⟨.mAR, pushD1 2 (decDW d rest), pushN1 2 N⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, validD_pushD1 2 (validD_decDW d hvD), validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_2_decDW [] d rest
          rw [List.nil_append] at huD; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
          have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
          have hblN := blN_pushN1_ge 2 N
          have htm := tm_mFL_DW (encGuardedHalf specL (decDW d rest)) (encGuardedHalf specR N)
          refine finish_step_DN .mFL .mAR ((.LW, d) :: rest) (pushD1 2 (decDW d rest)) N (pushN1 2 N) 3 hv2 ?_
            (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mFL .mAR _ _ _ _ 3 (by omega) rdD wrD 0 wrN pD false huD huN
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun _ => Or.inr ⟨rfl, rfl, by
                have hbl_aft : guardedStackBitLen specL (pushD1 2 (decDW d rest)) =
                    2 + guardedStackBitLen specL (decDW d rest) := blD_pushD1 2 _
                have hbl_dr : guardedStackBitLen specL ((.LW, d) :: rest) =
                    4 + guardedStackBitLen specL (decDW d rest) :=
                  blD_cons_decDW d rest
                change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              (fun hf => nomatch hf)
          · simp only [evalStackCfg, encD_cons_DW_dec]; exact htm.2
          · simp only [evalStackCfg, encD_cons_DW_dec, encD_pushD1, encN_pushN1]; exact htm.1
      | L0 =>
          match d with
          | 1 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hvR := validD_tail hvD
              have hv_n' := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)
              have hv2 : evalOneSidedValid guardSpec (mkCL rest (pushN1 2 N)) = true :=
                (evalValid_iff _).mpr ⟨headD_mkCL hvR _, validD_mkCL hvR _, mkCL_fieldN_valid _ hv_n'⟩
              have ⟨rdD, wrD, huD, hrdD, hwrD⟩ := huD_pfx_mkCL [(.L0, 1)] rest (pushN1 2 N)
              dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
              have hblN := blN_pushN1_ge 2 N
              have htm := tm_mFL_D0_1 (encGuardedHalf specL rest) (encGuardedHalf specR N)
              refine finish_step_DN .mFL (mkCL rest (pushN1 2 N)).mode ((.L0, 1) :: rest)
                (mkCL rest (pushN1 2 N)).L N (mkCL rest (pushN1 2 N)).R 2 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ ht => by rw [towardN_mkCL] at ht; nomatch ht) ?_
              · rw [mkCL_fieldN]
                refine jblu_DN .mFL (mkCL rest (pushN1 2 N)).mode _ _ _ (pushN1 2 N) 2 (by omega)
                  rdD wrD 0 wrN false false huD huN (by omega) (by omega)
                  (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · rw [eval_mkCL_eta]; simp only [evalStackCfg, encD_cons_D0, encN_pushN1]; exact htm
          | d' + 2 =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv_d' := validD_pushD1 1 (validD_decD0_sub2 hvD)
              have hv_n' := validN_pushN1_of_tail 2 (by omega) (validNTail_of_validN hvN)
              have hv2 : evalOneSidedValid guardSpec ⟨.mAR, pushD1 1 (decD0 d' rest), pushN1 2 N⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, hv_d', hv_n'⟩
              have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_1_decD0_sub2 [] d' rest
              rw [List.nil_append] at huD; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
              have ⟨wrN, huN, hwrN⟩ := huN_pushN1 2 N
              have hblN := blN_pushN1_ge 2 N
              have htm := tm_mFL_D0_ge2 (encGuardedHalf specL (decD0 d' rest)) (encGuardedHalf specR N)
              refine finish_step_DN .mFL .mAR ((.L0, d' + 2) :: rest) (pushD1 1 (decD0 d' rest)) N (pushN1 2 N) 3 hv2 ?_
                (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
              · refine jblu_DN .mFL .mAR _ _ _ _ 3 (by omega) rdD wrD 0 wrN pD false huD huN
                  (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
                  (fun _ => Or.inr ⟨rfl, rfl, by
                    have hbl_aft : guardedStackBitLen specL (pushD1 1 (decD0 d' rest)) =
                        1 + guardedStackBitLen specL (decD0 d' rest) := blD_pushD1 1 _
                    have hbl_dr : guardedStackBitLen specL ((.L0, d' + 2) :: rest) =
                        3 + guardedStackBitLen specL (decD0 d' rest) :=
                      blD_cons_decD0_sub2 d' rest
                    change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
                  (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_D0_sub2]; exact htm.2
              · simp only [evalStackCfg, encD_cons_D0_sub2, encD_pushD1, encN_pushN1]; exact htm.1
          | 0 => exact step_sound_mFL_D0_0 rest N s' hvD hvN hs

private lemma step_sound_mCL (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mCL, D, N⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mCL) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mCL) (D)) (gsEffCushionLen specR (modePfxR .mCL) (N))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (D) s'.L (N) s'.R n ∧
      (modeIsRight .mCL = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, D, N⟩) n Dir.left) ∧
      (modeIsRight .mCL = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCL, D, N⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mCL, D, N⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases D with
  | nil =>
      simp only [stepStack] at hs; cases Option.some.inj hs
      have hv2 : evalOneSidedValid guardSpec ⟨.mAR, [(.L1, 0)], N⟩ = true :=
        (evalValid_iff _).mpr ⟨rfl, rfl, hvN⟩
      have htm := tm_mCL_empty (encGuardedHalf specR N)
      refine finish_step_DN .mCL .mAR [] [(.L1, 0)] N N 1 hv2 ?_
        (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
      · refine jblu_DN .mCL .mAR [] [(.L1, 0)] N N 1 (by omega) 0 1 0 0 false false
          (Or.inl ⟨[], [(.L1, 0)], [], rfl, rfl, rfl, rfl, rfl⟩) (hu_id specR N)
          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun hm => nomatch hm)
          (fun hf => nomatch hf) (fun hf => nomatch hf)
      · simp only [evalStackCfg, encD_nil]; exact htm.2
      · simp only [evalStackCfg, encD_nil, encD_cons_D1]; exact htm.1
  | cons fD rest =>
      rcases fD with ⟨tD, d⟩
      cases tD with
      | L0 =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hv2 : evalOneSidedValid guardSpec ⟨.mAR, pushD1 1 (decD0 d rest), N⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, validD_pushD1 1 (validD_decD0 d hvD), hvN⟩
          have ⟨rdD, wrD, pD, huD, hrdD, hwrD, _⟩ := huD_pushD1_1_decD0 [] d rest
          rw [List.nil_append] at huD; dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons] at hrdD
          have htm := tm_mCL_D0 (encGuardedHalf specL (decD0 d rest)) (encGuardedHalf specR N)
          refine finish_step_DN .mCL .mAR ((.L0, d) :: rest) (pushD1 1 (decD0 d rest)) N N 1 hv2 ?_
            (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mCL .mAR _ _ _ _ 1 (by omega) rdD wrD 0 0 pD false huD (hu_id specR N)
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun _ => Or.inr ⟨rfl, rfl, by
                have hbl_aft : guardedStackBitLen specL (pushD1 1 (decD0 d rest)) =
                    1 + guardedStackBitLen specL (decD0 d rest) := blD_pushD1 1 _
                have hbl_dr : guardedStackBitLen specL ((.L0, d) :: rest) =
                    1 + guardedStackBitLen specL (decD0 d rest) :=
                  blD_cons_decD0 d rest
                change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              (fun hf => nomatch hf)
          · simp only [evalStackCfg, encD_cons_D0_dec]; exact htm.2
          · simp only [evalStackCfg, encD_cons_D0_dec, encD_pushD1]; exact htm.1
      | LW =>
          simp only [stepStack] at hs; cases Option.some.inj hs
          have hv_p1 := validD_pushD1 1 (validD_decDW d hvD)
          obtain ⟨a1, r1, h1⟩ := headD1_pushD1 1 (decDW d rest) (by omega)
          have hv_out : validD ((.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d rest)) = true := by
            rw [h1] at hv_p1 ⊢; exact hv_p1
          have hv2 : evalOneSidedValid guardSpec
              ⟨.mAR, (.L1, 0) :: (.L0, 1) :: pushD1 1 (decDW d rest), N⟩ = true :=
            (evalValid_iff _).mpr ⟨rfl, hv_out, hvN⟩
          have ⟨wrD, pD, huD, hwrD, hpD_eq⟩ := huD_mCL_DW d rest
          have htm := tm_mCL_DW (encGuardedHalf specL (decDW d rest)) (encGuardedHalf specR N)
          refine finish_step_DN .mCL .mAR ((.LW, d) :: rest) _ N N 1 hv2 ?_
            (fun hf _ => nomatch hf) (fun _ _ => ?_) ?_
          · refine jblu_DN .mCL .mAR _ _ _ _ 1 (by omega) 4 wrD 0 0 pD false huD (hu_id specR N)
              (by omega) (by omega) (fun ⟨_, ⟨hf, _⟩⟩ => nomatch hf) (fun hm => nomatch hm)
              (fun hp => Or.inr ⟨rfl, rfl, by have := hpD_eq hp; change 0 + _ + _ ≤ 0 + _ + _; omega⟩)
              (fun hf => nomatch hf)
          · simp only [evalStackCfg, encD_cons_DW_dec]; exact htm.2
          · simp only [evalStackCfg, encD_cons_DW_dec, encD_cons_D1, encD_cons_D0, encD_pushD1]; exact htm.1
      | L1 =>
          simp only [stepStack] at hs
          exact step_sound_CL_ones .mCL (Or.inl rfl) (d + 1) (by omega) ((.L1, d) :: rest) rest N s'
            hvD (validD_tail hvD) hvN [(.L1, d)] rfl
            (by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega)
            (by change 0 + (guardedFrameBitLen specL (.L1, d) + guardedStackBitLen specL rest) = _; rw [blD_D1] ; omega)
            (encD_cons_D1 d rest) hs

private lemma step_sound_mCL3 (D : List (TokL × ℕ)) (N : List (TokR × ℕ))
    (s' : GuardedStackState StackMode TokL TokR)
    (hvD : validD D = true) (hvN : validN N = true)
    (hs : stepStack ⟨.mCL3, D, N⟩ = some s') :
    evalOneSidedValid guardSpec s' = true ∧ ∃ n,
      UnifiedJBLU specL specR (modeIsRight .mCL3) (modeIsRight s'.mode)
        (gsEffCushionLen specL (modePfxL .mCL3) (D)) (gsEffCushionLen specR (modePfxR .mCL3) (N))
        (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R)
        (D) s'.L (N) s'.R n ∧
      (modeIsRight .mCL3 = true → modeIsRight s'.mode = false →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCL3, D, N⟩) n Dir.left) ∧
      (modeIsRight .mCL3 = false → modeIsRight s'.mode = true →
        GSFinalStepDir target_tm (evalStackCfg ⟨.mCL3, D, N⟩) n Dir.right) ∧
      ((evalStackCfg ⟨.mCL3, D, N⟩) [target_tm]⊢^{n} evalStackCfg s') := by
  cases D with
  | nil =>
      simp only [stepStack] at hs
      exact step_sound_CL_ones .mCL3 (Or.inr rfl) 3 (by omega) [] [] N s' rfl rfl hvN [] rfl
        (by decide) (by change 3 + 0 = 3 + 0; rfl) rfl hs
  | cons fD rest =>
      rcases fD with ⟨tD, d⟩
      cases tD with
      | L0 =>
          simp only [stepStack] at hs
          exact step_sound_CL_ones .mCL3 (Or.inr rfl) 3 (by omega) ((.L0, d) :: rest) ((.L0, d) :: rest) N s'
            hvD hvD hvN [] rfl (by simp [guardedStackBitLen_nil, guardedStackBitLen_cons])
            (by change 3 + _ = 3 + _; rfl) rfl hs
      | L1 =>
          simp only [stepStack] at hs
          exact step_sound_CL_ones .mCL3 (Or.inr rfl) (d + 4) (by omega) ((.L1, d) :: rest) rest N s'
            hvD (validD_tail hvD) hvN [(.L1, d)] rfl
            (by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega)
            (by change 3 + (guardedFrameBitLen specL (.L1, d) + guardedStackBitLen specL rest) = _; rw [blD_D1] ; omega)
            (by rw [encD_cons_D1, show (1 : Fin 2) >> (1 : Fin 2) >> (1 : Fin 2) >> ((([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL rest) = (([1] : List (Fin 2)) ^ 3) +> ((([1] : List (Fin 2)) ^ (d + 1)) +> encGuardedHalf specL rest) from rfl, ← append_assoc_lb, ← list_pow_add, show 3 + (d + 1) = d + 4 by omega]) hs
      | LW =>
          have hvR := validD_tail hvD
          have ⟨wrN, huN, hwrN⟩ := huN_pushN1 (4 * (d + 1)) N
          have hblN := blN_pushN1_ge (4 * (d + 1)) N
          have hv_n' := validN_pushN1_of_tail (4 * (d + 1)) (by omega) (validNTail_of_validN hvN)
          have hsw := sweep_CL3_W (d + 1) (encGuardedHalf specL rest) (encGuardedHalf specR N)
          cases rest with
          | nil =>
              simp only [stepStack] at hs; cases Option.some.inj hs
              have hv2 : evalOneSidedValid guardSpec ⟨.mCL3, [], pushN1 (4 * (d + 1)) N⟩ = true :=
                (evalValid_iff _).mpr ⟨rfl, rfl, hv_n'⟩
              refine finish_step_DN .mCL3 .mCL3 [(.LW, d)] [] N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
              · refine jblu_DN .mCL3 .mCL3 _ [] N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                  (4 * (d + 1)) 0 0 wrN false false
                  (by rw [← blD_DW d]; exact hu_pop_head specL (.LW, d) []) huN
                  (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                  (fun hf => nomatch hf) (fun hf => nomatch hf)
              · simp only [evalStackCfg, encD_cons_DW, encN_pushN1]; exact hsw
          | cons g rest2 =>
              rcases g with ⟨tg, dg⟩
              cases tg with
              | L0 =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv2 : evalOneSidedValid guardSpec ⟨.mCL3, (.L0, dg) :: rest2, pushN1 (4 * (d + 1)) N⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hvR, hv_n'⟩
                  refine finish_step_DN .mCL3 .mCL3 ((.LW, d) :: (.L0, dg) :: rest2) ((.L0, dg) :: rest2)
                    N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                    (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                  · refine jblu_DN .mCL3 .mCL3 _ _ N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                      (4 * (d + 1)) 0 0 wrN false false
                      (by rw [← blD_DW d]; exact hu_pop_head specL (.LW, d) ((.L0, dg) :: rest2)) huN
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_cons_DW, encN_pushN1]; exact hsw
              | LW =>
                  simp only [stepStack] at hs; cases Option.some.inj hs
                  have hv2 : evalOneSidedValid guardSpec ⟨.mCL3, (.LW, dg) :: rest2, pushN1 (4 * (d + 1)) N⟩ = true :=
                    (evalValid_iff _).mpr ⟨rfl, hvR, hv_n'⟩
                  refine finish_step_DN .mCL3 .mCL3 ((.LW, d) :: (.LW, dg) :: rest2) ((.LW, dg) :: rest2)
                    N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                    (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                  · refine jblu_DN .mCL3 .mCL3 _ _ N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                      (4 * (d + 1)) 0 0 wrN false false
                      (by rw [← blD_DW d]; exact hu_pop_head specL (.LW, d) ((.LW, dg) :: rest2)) huN
                      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                      (fun hf => nomatch hf) (fun hf => nomatch hf)
                  · simp only [evalStackCfg, encD_cons_DW, encN_pushN1]
                    rw [encD_cons_DW] at hsw
                    exact hsw
              | L1 =>
                  cases dg with
                  | zero =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have hv2 : evalOneSidedValid guardSpec ⟨.mCL3, (.L1, 0) :: rest2, pushN1 (4 * (d + 1)) N⟩ = true :=
                        (evalValid_iff _).mpr ⟨rfl, hvR, hv_n'⟩
                      refine finish_step_DN .mCL3 .mCL3 ((.LW, d) :: (.L1, 0) :: rest2) ((.L1, 0) :: rest2)
                        N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                        (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                      · refine jblu_DN .mCL3 .mCL3 _ _ N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
                          (4 * (d + 1)) 0 0 wrN false false
                          (by rw [← blD_DW d]; exact hu_pop_head specL (.LW, d) ((.L1, 0) :: rest2)) huN
                          (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf) (fun _ => ⟨Or.inr (by omega), rfl⟩)
                          (fun hf => nomatch hf) (fun hf => nomatch hf)
                      · simp only [evalStackCfg, encD_cons_DW, encN_pushN1]; exact hsw
                  | succ d1 =>
                      simp only [stepStack] at hs; cases Option.some.inj hs
                      have hv_d1 := validD_D1_any (d1 + 1) (d1 + 4) hvR
                      have hv2 : evalOneSidedValid guardSpec
                          ⟨.mCL, (.L1, d1 + 4) :: rest2, pushN1 (4 * (d + 1)) N⟩ = true :=
                        (evalValid_iff _).mpr ⟨by simp only [headD]; exact decide_eq_true (by omega), hv_d1, hv_n'⟩
                      have huD : HalfUpdate specL ((.LW, d) :: (.L1, d1 + 1) :: rest2) ((.L1, d1 + 4) :: rest2)
                          (4 * (d + 1)) 3 false := by
                        refine Or.inr ⟨[(.LW, d)], [], .L1, d1 + 1, d1 + 4, rest2, rfl, rfl, by decide,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specL] ; omega,
                          by dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, specL] ; omega,
                          (decide_eq_false (by omega)).symm⟩
                      refine finish_step_DN .mCL3 .mCL _ ((.L1, d1 + 4) :: rest2)
                        N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) hv2 ?_
                        (fun hf _ => nomatch hf) (fun _ hf => nomatch hf) ?_
                      · refine jblu_DN .mCL3 .mCL _ _ N (pushN1 (4 * (d + 1)) N) (14 * (d + 1)) (by omega)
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
  rcases s with ⟨m, D, N⟩
  have ⟨_, hvD, hvN⟩ := (evalValid_iff _).mp hv
  dsimp only at hvD hvN
  cases m with
  | mAR => exact step_sound_mAR D N s' hvD hvN hs
  | mER => exact step_sound_mER D N s' hvD hvN hs
  | mFL => exact step_sound_mFL D N s' hvD hvN hs
  | mCL => exact step_sound_mCL D N s' hvD hvN hs
  | mCL3 => exact step_sound_mCL3 D N s' hvD hvN hs

private lemma stepCLOnes_none_absurd (n_ones : ℕ) (_hn_pos : 1 ≤ n_ones)
    (Ds : List (TokL × ℕ)) (Ns : List (TokR × ℕ))
    (hvR : validD Ds = true) (hno1 : ∀ d' r', Ds ≠ (.L1, d') :: r')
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
        | LW =>
            have h_is : (stepCLOnes n_ones ((.LW, d) :: ds2) Ns).isSome = true := by
              simp only [stepCLOnes, hbeq, ↓reduceIte]; rfl
            rw [hs_raw] at h_is; exact absurd h_is (by decide)
        | L1 => exact hno1 d ds2 rfl
        | L0 =>
            match d with
            | 1 | _ + 2 => nomatch hs
            | 0 =>
                have hv2 := validD_tail hvR
                cases ds2 with
                | nil => nomatch hvR
                | cons f2 ds3 =>
                    rcases f2 with ⟨t2, d2⟩
                    cases t2 with
                    | L0 => nomatch hvR
                    | LW => nomatch hs
                    | L1 =>
                        match d2 with
                        | _ + 1 => nomatch hs
                        | 0 =>
                            have hv3 := validD_tail hv2
                            cases ds3 with
                            | nil => nomatch hs
                            | cons f3 ds4 =>
                                rcases f3 with ⟨t3, d3⟩
                                cases t3 with
                                | L1 => nomatch hv2
                                | L0 => match d3 with | 0 | 1 | 2 | _ + 3 => nomatch hs
                                | LW => match d3 with | 0 | _ + 1 => nomatch hs
  · have hbeq : (n_ones % 2 == 1) = false := beq_false_of_ne hpar
    simp only [stepCLOnes, hbeq, Bool.false_eq_true, ↓reduceIte] at hs
    cases Ds with
    | nil => nomatch hs
    | cons f ds2 =>
        rcases f with ⟨t, d⟩
        cases t with
        | LW =>
            have h_is : (stepCLOnes n_ones ((.LW, d) :: ds2) Ns).isSome = true := by
              simp only [stepCLOnes, hbeq, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [hs_raw] at h_is; exact absurd h_is (by decide)
        | L1 => exact hno1 d ds2 rfl
        | L0 => match d with | 0 | _ + 1 => simp only at hs; nomatch hs

theorem one_sided_word_stack_halt_sound :
    ∀ s, evalOneSidedValid guardSpec s = true →
      stepStack s = none →
      ∃ n_h c_h, n_h ≤ 64 ∧
        ((evalStackCfg s) [target_tm]⊢^{n_h} c_h) ∧
        (step target_tm c_h).isNone = true := by
  intro s hv hs
  rcases s with ⟨m, D, N⟩
  have ⟨_, hvD, hvN⟩ := (evalValid_iff _).mp hv
  dsimp only at hvD hvN
  cases m with
  | mAR =>
      cases N with
      | nil => nomatch hvN
      | cons fN ns =>
          rcases fN with ⟨tN, dn⟩
          cases tN with
          | R1 =>
              obtain ⟨e, ns2, rfl⟩ := validN_cons_N1_head hvN
              cases e with
              | zero => cases ns2 <;> (simp only [stepStack] at hs; nomatch hs)
              | succ _ => simp only [stepStack] at hs; nomatch hs
          | R10 =>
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
                          | L0 | LW => nomatch hs
                          | L1 =>
                              cases dd with
                              | succ _ => nomatch hs
                              | zero =>
                                  change (match consumeZeros (4 * (dn' / 2 + 1) - 3) restD with
                                    | some rem_tail =>
                                        if ((dn' + 3) % 2 == 1) = true then
                                          some (⟨.mAR, mkDAsweepOdd (dn' / 2 + 1) rem_tail, f_n :: r_n⟩ : GuardedStackState StackMode TokL TokR)
                                        else
                                          some (⟨.mER, mkDAsweepEven (dn' / 2 + 1) rem_tail, f_n :: r_n⟩ : GuardedStackState StackMode TokL TokR)
                                    | none =>
                                        some (⟨.mFL, pushD0 2 (pushD1 1 ((.L1, 0) :: restD)), pushN1 1 (decN10 (dn' + 1) (f_n :: r_n))⟩ : GuardedStackState StackMode TokL TokR)) = none at hs
                                  cases hcons : consumeZeros (4 * (dn' / 2 + 1) - 3) restD with
                                  | none => rw [hcons] at hs; nomatch hs
                                  | some rem =>
                                      rw [hcons] at hs
                                      dsimp only at hs
                                      by_cases hpar : (dn' + 3) % 2 = 1
                                      · simp [beq_iff_eq.mpr hpar] at hs
                                      · simp [beq_false_of_ne hpar] at hs
  | mER =>
      cases N with
      | nil => nomatch hvN
      | cons fN ns =>
          rcases fN with ⟨tN, dn⟩
          cases tN with
          | R1 =>
              obtain ⟨e, ns2, rfl⟩ := validN_cons_N1_head hvN
              cases D <;> (simp only [stepStack] at hs; nomatch hs)
          | R10 => cases D <;> (simp only [stepStack] at hs; nomatch hs)
  | mCL =>
      cases D with
      | nil => simp only [stepStack] at hs; nomatch hs
      | cons fD rest =>
          rcases fD with ⟨tD, d⟩
          cases tD with
          | L0 | LW => simp only [stepStack] at hs; nomatch hs
          | L1 =>
              simp only [stepStack] at hs
              exact False.elim (stepCLOnes_none_absurd (d + 1) (by omega) rest N (validD_tail hvD) (fun d' r' h => by rw [h] at hvD; nomatch hvD) hs)
  | mCL3 =>
      cases D with
      | nil => simp only [stepStack] at hs; nomatch hs
      | cons fD rest =>
          rcases fD with ⟨tD, d⟩
          cases tD with
          | L0 =>
              simp only [stepStack] at hs
              exact False.elim (stepCLOnes_none_absurd 3 (by omega) ((.L0, d) :: rest) N hvD (fun _ _ h => nomatch h) hs)
          | L1 =>
              simp only [stepStack] at hs
              exact False.elim (stepCLOnes_none_absurd (d + 4) (by omega) rest N (validD_tail hvD) (fun d' r' h => by rw [h] at hvD; nomatch hvD) hs)
          | LW =>
              cases rest with
              | nil => simp only [stepStack] at hs; nomatch hs
              | cons g rest2 =>
                  rcases g with ⟨tg, dg⟩
                  cases tg with
                  | L0 | LW => simp only [stepStack] at hs; nomatch hs
                  | L1 => cases dg <;> (simp only [stepStack] at hs; nomatch hs)
  | mFL =>
      cases D with
      | nil => simp only [stepStack] at hs; nomatch hs
      | cons fD rest =>
          rcases fD with ⟨tD, d⟩
          cases tD with
          | LW => simp only [stepStack] at hs; nomatch hs
          | L0 =>
              match d with
              | 1 | _ + 2 => simp only [stepStack] at hs; nomatch hs
              | 0 =>
                  have hvR := validD_tail hvD
                  cases rest with
                  | nil => nomatch hvD
                  | cons f2 rest2 =>
                      rcases f2 with ⟨t2, d2⟩
                      cases t2 with
                      | L0 => nomatch hvD
                      | LW => simp only [stepStack] at hs; nomatch hs
                      | L1 =>
                          match d2 with
                          | _ + 1 => simp only [stepStack] at hs; nomatch hs
                          | 0 =>
                              have hvR2 := validD_tail hvR
                              cases rest2 with
                              | nil => simp only [stepStack] at hs; nomatch hs
                              | cons f3 rest3 =>
                                  rcases f3 with ⟨t3, d3⟩
                                  cases t3 with
                                  | L1 => nomatch hvR
                                  | L0 => match d3 with | 0 | 1 | 2 | _ + 3 => simp only [stepStack] at hs; nomatch hs
                                  | LW => match d3 with | 0 | _ + 1 => simp only [stepStack] at hs; nomatch hs
          | L1 =>
              refine ⟨0, evalStackCfg ⟨.mFL, (.L1, d) :: rest, N⟩, by decide, mstep_0 _, ?_⟩
              simp only [evalStackCfg, encD_cons_D1_dec]
              rw [headLeft_cons, raw_F1]; rfl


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
  refine ⟨[.mAR, .mCL, .mCL3, .mER, .mFL], by decide, by decide, by decide, ?_⟩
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
  refine ⟨[.L0, .L1, .LW], [.R1, .R10],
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
    | R1 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun h => absurd h (by decide)⟩
    | R10 =>
        refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          fun _ => rfl, fun _ => by decide, fun _ => ⟨1, by decide, 0, by decide, by decide⟩⟩

private lemma audit_modes_valid :
    IsValidGuardedStackModes specL specR modeIsRight modePfxL modePfxR evalStackCfg := by
  intro m
  cases m with
  | mAR => exact ⟨0, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mCL => exact ⟨2, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mCL3 => exact ⟨2, [(1 : Fin 2), 1, 1], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | mER => exact ⟨4, [], [], by decide, by decide, Or.inr (Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)⟩
  | mFL => exact ⟨5, [], [], by decide, by decide, Or.inl ⟨rfl, rfl, rfl, fun _ _ => rfl⟩⟩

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
  exact ⟨merged_D hvD, merged_N hvN, noAdjStride0_D s.L, noAdjStride0_N s.R,
    noTripleCommute_D hvD, noTripleCommute_N hvN, noAdjNonPrim_D hvD, noAdjNonPrim_N hvN,
    no3Distinct_D s.L, no3Distinct_N s.R, anchored_D hvD, anchored_N hvN⟩

private lemma audit_state_eliminated :
    ∃ q_elim : Fin 6, ∀ s, evalOneSidedValid guardSpec s = true →
      (evalStackCfg s).q ≠ some q_elim := by
  refine ⟨3, fun s _ => ?_⟩
  rcases s with ⟨m, _, _⟩
  cases m with
  | mAR => change some (0 : Fin 6) ≠ some 3; decide
  | mCL => change some (2 : Fin 6) ≠ some 3; decide
  | mCL3 => change some (2 : Fin 6) ≠ some 3; decide
  | mER => change some (4 : Fin 6) ≠ some 3; decide
  | mFL => change some (5 : Fin 6) ≠ some 3; decide

private def depthDPair : ℕ → List (TokL × ℕ)
  | 0 => []
  | k + 1 => (.L1, 0) :: (.LW, 0) :: depthDPair k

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
  refine ⟨fun D => ⟨.mFL, depthDPair D, [(.R10, 0)]⟩, fun D => ?_⟩
  refine ⟨(evalValid_iff _).mpr ⟨rfl, validD_depthDPair D, rfl⟩, ?_⟩
  change D ≤ (depthDPair D).length + 1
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
  refine ⟨fun D => ⟨.mER, [], [(.R1, D), (.R10, 0)]⟩, fun D => ?_⟩
  dsimp only
  have hv0 : evalOneSidedValid guardSpec ⟨.mER, [], [(.R1, D), (.R10, 0)]⟩ = true :=
    (evalValid_iff _).mpr ⟨rfl, rfl, rfl⟩
  have hsw := sweep_ER_1 (D + 1) default (encGuardedHalf specR [(.R10, 0)])
  refine ⟨hv0, ⟨.mER, [], [(.R10, 0)]⟩, D + 1, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · refine jblu_DN .mER .mER [] [] [(.R1, D), (.R10, 0)] [(.R10, 0)] (D + 1) (by omega)
      0 0 (D + 1) 0 false false (hu_id specL [])
      (by rw [← blN_N1 D]; exact hu_pop_head specR (.R1, D) [(.R10, 0)])
      (by omega) (by omega) (fun ⟨⟨hf, _⟩, _⟩ => nomatch hf)
      (fun _ => ⟨Or.inl rfl, rfl⟩) (fun hf => nomatch hf) (fun hf => nomatch hf)
  · intro _ hf; nomatch hf
  · intro hf _; nomatch hf
  · simp only [evalStackCfg, encD_nil, encN_cons_N1]
    rwa [pow_0_add_default] at hsw
  · right
    refine ⟨[(.R1, D)], [], [(.R10, 0)], rfl, rfl, ?_⟩
    dsimp [guardedStackBitLen_nil, guardedStackBitLen_cons, guardedFrameBitLen, specR] ; omega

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
  ⟨.mCL, [(.L1, 0)], [(.R10, 0)]⟩
private def s_2 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0)], [(.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_3 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 1)], [(.R1, 0), (.R10, 0)]⟩
private def s_4 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.LW, 0), (.L1, 0)], [(.R10, 0)]⟩
private def s_8 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0)], [(.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_14 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 0), (.L0, 1), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_15 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 0), (.L0, 1), (.L1, 0)], [(.R1, 2), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_21 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 2)], [(.R1, 6), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_26 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 8), (.L0, 3), (.LW, 0)], [(.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0)]⟩
private def s_32 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 10), (.L0, 3), (.LW, 0)], [(.R1, 2), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_38 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.LW, 1)], [(.R1, 2), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_43 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.LW, 0)], [(.R1, 2), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_44 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [], [(.R1, 6), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_50 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 10), (.LW, 0)], [(.R1, 4), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_56 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.LW, 0), (.L1, 3), (.LW, 0), (.L1, 7), (.L0, 7), (.LW, 0)], [(.R10, 0)]⟩
private def s_62 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 8), (.L0, 7), (.LW, 0)], [(.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_68 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 4), (.LW, 0), (.L1, 8), (.L0, 3), (.LW, 1)], [(.R1, 1), (.R10, 0)]⟩
private def s_74 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 0), (.L0, 2), (.LW, 1)], [(.R1, 0), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_80 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 4), (.LW, 0), (.L1, 0), (.LW, 1)], [(.R1, 0), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_86 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 0), (.L0, 1), (.L1, 0), (.LW, 0)], [(.R1, 4), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_92 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 3)], [(.R1, 10), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_98 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 0), (.LW, 0), (.L1, 7), (.LW, 0), (.L1, 14)], [(.R1, 1), (.R10, 0)]⟩
private def s_104 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 11), (.LW, 0), (.L1, 14)], [(.R1, 0), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_110 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0)], [(.R10, 6), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_116 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 4), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_122 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_128 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 1)], [(.R1, 7), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_134 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_140 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 1), (.L1, 0)], [(.R1, 6), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_146 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 0)], [(.R1, 8), (.R10, 0), (.R1, 7), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_152 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 10), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_158 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.L0, 6), (.LW, 0), (.L1, 0)], [(.R10, 9), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_164 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.LW, 0), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 7), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_170 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.L0, 2), (.LW, 0), (.L1, 0)], [(.R10, 0), (.R1, 3), (.R10, 0), (.R1, 3), (.R10, 5), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_176 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 5), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_182 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 3), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_188 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 2), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_194 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1)], [(.R10, 0), (.R1, 11), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_200 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 3), (.LW, 0), (.L1, 16)], [(.R1, 2), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_206 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 0), (.L1, 7), (.LW, 1), (.L1, 16)], [(.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 0), (.R10, 0)]⟩
private def s_212 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.LW, 0), (.L1, 3), (.LW, 0), (.L1, 3), (.LW, 0), (.L1, 7), (.LW, 1), (.L1, 16)], [(.R10, 0)]⟩
private def s_218 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 0), (.L1, 7), (.LW, 1), (.L1, 16)], [(.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_224 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.LW, 0), (.L1, 16)], [(.R1, 2), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_230 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0)], [(.R10, 0), (.R1, 3), (.R10, 7), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_236 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 2)], [(.R10, 2), (.R1, 3), (.R10, 4), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_242 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [], [(.R10, 0), (.R1, 7), (.R10, 0), (.R1, 3), (.R10, 4), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_248 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 8), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 2), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_254 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.LW, 1), (.L1, 0)], [(.R1, 2), (.R10, 1), (.R1, 3), (.R10, 2), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_260 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.L1, 0)], [(.R1, 6), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_266 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 1)], [(.R1, 11), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_272 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 4), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 4), (.R1, 3), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_278 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_284 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1), (.L0, 0), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_290 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 0), (.LW, 1), (.L1, 0)], [(.R10, 4), (.R1, 7), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_296 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 4), (.LW, 2), (.L1, 0)], [(.R1, 8), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_302 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0)], [(.R10, 0), (.R1, 11), (.R10, 0), (.R1, 11), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_308 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 14), (.LW, 0), (.L1, 0)], [(.R1, 12), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_314 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.L0, 3), (.LW, 0), (.L1, 15), (.L0, 11), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_320 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 5), (.LW, 0), (.L1, 7), (.LW, 1), (.L1, 15), (.L0, 11), (.LW, 0), (.L1, 0)], [(.R1, 3), (.R10, 2), (.R1, 0), (.R10, 0)]⟩
private def s_326 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 7), (.LW, 0), (.L1, 7), (.LW, 1), (.L1, 15), (.L0, 11), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_332 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 1), (.LW, 0), (.L1, 15), (.L0, 11), (.LW, 0), (.L1, 0)], [(.R10, 4), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_338 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1), (.L0, 8), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 7), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_344 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 1), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R10, 2), (.R1, 3), (.R10, 4), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_350 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 7), (.R10, 0), (.R1, 3), (.R10, 4), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_356 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 3), (.R10, 2), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_362 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 1), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 2), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_368 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 0), (.L1, 0)], [(.R1, 8), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_374 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 12), (.L0, 7), (.LW, 1), (.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_380 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.LW, 0), (.L0, 3), (.LW, 1), (.L1, 0)], [(.R1, 2), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_386 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 0), (.LW, 1), (.L1, 0)], [(.R10, 1), (.R1, 3), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_392 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 8), (.L0, 3), (.LW, 2), (.L1, 0)], [(.R1, 4), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_398 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 3), (.L1, 0)], [(.R1, 0), (.R10, 1), (.R1, 7), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_404 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.LW, 2), (.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 11), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_410 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0)], [(.R10, 0), (.R1, 19), (.R10, 0), (.R1, 11), (.R10, 0), (.R1, 7), (.R10, 2), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_416 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 3), (.LW, 0), (.L1, 15), (.L0, 15), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 1), (.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_422 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 0), (.L1, 8), (.LW, 1), (.L1, 15), (.L0, 15), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 0), (.R1, 3), (.R10, 0), (.R1, 4), (.R10, 0)]⟩
private def s_428 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 5), (.LW, 0), (.L1, 8), (.LW, 1), (.L1, 15), (.L0, 15), (.LW, 0), (.L1, 0)], [(.R10, 5), (.R1, 0), (.R10, 0)]⟩
private def s_434 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.L0, 1), (.L1, 0), (.LW, 0), (.L1, 15), (.L0, 15), (.LW, 0), (.L1, 0)], [(.R10, 4), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_440 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.LW, 0), (.L1, 17), (.L0, 15), (.LW, 0), (.L1, 0)], [(.R1, 4), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_446 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 0), (.L0, 14), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 11), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_452 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 0), (.L1, 0), (.L0, 11), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 8), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_458 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 0), (.L0, 10), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 0), (.R1, 3), (.R10, 8), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_464 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 8), (.L0, 3), (.LW, 0), (.L1, 0), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 6), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_470 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.LW, 1), (.L1, 0), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 1), (.R1, 3), (.R10, 6), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_476 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.L1, 0), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 0), (.R1, 7), (.R10, 6), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_482 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 10), (.LW, 0), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 8), (.R10, 6), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_488 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1), (.L0, 4), (.LW, 0), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 4), (.R1, 3), (.R10, 4), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_494 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 1), (.L0, 3), (.LW, 0), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 4), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_500 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 7), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 4), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_506 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 1), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 7), (.R10, 4), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_512 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 2), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 10), (.R10, 4), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_518 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 0), (.L0, 2), (.LW, 0), (.L1, 0)], [(.R1, 12), (.R10, 0), (.R1, 11), (.R10, 4), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_524 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 16), (.L0, 11), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_530 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 0), (.L0, 7), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 5), (.R1, 3), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_536 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.L0, 7), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_542 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 3), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 3), (.R1, 3), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_548 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 3), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_554 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 2), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 0), (.R1, 7), (.R10, 1), (.R1, 3), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_560 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 11), (.R10, 0), (.R1, 7), (.R10, 1), (.R1, 3), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_566 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 4), (.LW, 1), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 4), (.R1, 7), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_572 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 0), (.L0, 3), (.LW, 1), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 1), (.R1, 7), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_578 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1), (.L0, 0), (.LW, 1), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 7), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_584 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 0), (.LW, 2), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R10, 4), (.R1, 11), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_590 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 4), (.LW, 3), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 12), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_596 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.L0, 1), (.L1, 1)], [(.R10, 0), (.R1, 15), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_602 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 1)], [(.R1, 22), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_608 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 8), (.LW, 0), (.L1, 24)], [(.R10, 2), (.R1, 7), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_614 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.L0, 7), (.LW, 0), (.L1, 24)], [(.R1, 2), (.R10, 4), (.R1, 7), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_620 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 3), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 24)], [(.R1, 2), (.R10, 3), (.R1, 7), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_626 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 8), (.LW, 1), (.L0, 3), (.LW, 0), (.L1, 24)], [(.R1, 10), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_632 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 0), (.L1, 24)], [(.R1, 8), (.R10, 2), (.R1, 11), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_638 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.L0, 7), (.LW, 1), (.L1, 24)], [(.R1, 14), (.R10, 1), (.R1, 3), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_644 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 2), (.L0, 3), (.LW, 1), (.L1, 24)], [(.R1, 0), (.R10, 8), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_650 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 6), (.LW, 2), (.L1, 24)], [(.R1, 0), (.R10, 7), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_656 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 8), (.LW, 3), (.L1, 24)], [(.R1, 0), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_662 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0)], [(.R10, 12), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_668 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 10), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_674 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 3), (.R10, 8), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_680 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 1)], [(.R1, 7), (.R10, 0), (.R1, 3), (.R10, 8), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_686 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 3), (.R10, 6), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_692 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 1), (.L1, 0)], [(.R1, 6), (.R10, 6), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_698 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 0)], [(.R1, 8), (.R10, 0), (.R1, 7), (.R10, 6), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_704 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 10), (.R10, 6), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_710 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 3), (.R10, 4), (.R1, 3), (.R10, 4), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_716 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 2), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 4), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_722 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 6), (.LW, 1), (.L1, 0)], [(.R1, 4), (.R10, 1), (.R1, 3), (.R10, 4), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_728 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1), (.L0, 0), (.LW, 1), (.L1, 0)], [(.R1, 2), (.R10, 2), (.R1, 7), (.R10, 4), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_734 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 1), (.LW, 1), (.L1, 0)], [(.R10, 2), (.R1, 11), (.R10, 4), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_740 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 0)], [(.R1, 14), (.R10, 0), (.R1, 11), (.R10, 4), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_746 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 16), (.L0, 11), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_752 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 0), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 5), (.R1, 3), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_758 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_764 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 3), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 3), (.R1, 3), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_770 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 3), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_776 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 2), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 0), (.R1, 7), (.R10, 1), (.R1, 3), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_782 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.LW, 0), (.L1, 0)], [(.R1, 11), (.R10, 0), (.R1, 7), (.R10, 1), (.R1, 3), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_788 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 4), (.LW, 1), (.L1, 0)], [(.R1, 0), (.R10, 4), (.R1, 7), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_794 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 0), (.L0, 3), (.LW, 1), (.L1, 0)], [(.R1, 2), (.R10, 1), (.R1, 7), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_800 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1), (.L0, 0), (.LW, 1), (.L1, 0)], [(.R1, 6), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 7), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_806 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 0), (.LW, 2), (.L1, 0)], [(.R10, 4), (.R1, 11), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_812 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 4), (.LW, 3), (.L1, 0)], [(.R1, 12), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_818 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0)], [(.R10, 0), (.R1, 15), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_824 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 18), (.LW, 0), (.L1, 0)], [(.R1, 16), (.R10, 2), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_830 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1), (.L0, 12), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 8), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_836 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 1), (.L0, 11), (.LW, 0), (.L1, 0)], [(.R10, 2), (.R1, 3), (.R10, 5), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_842 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 7), (.R10, 0), (.R1, 3), (.R10, 5), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_848 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 0), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_854 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 1), (.L0, 7), (.LW, 0), (.L1, 0)], [(.R1, 6), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_860 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 4), (.LW, 0), (.L1, 0)], [(.R1, 8), (.R10, 0), (.R1, 7), (.R10, 3), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_866 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 12), (.L0, 7), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_872 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.LW, 0), (.L0, 3), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 3), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_878 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 0), (.LW, 0), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R10, 1), (.R1, 3), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_884 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 8), (.L0, 3), (.LW, 1), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 4), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_890 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 2), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 0), (.R10, 1), (.R1, 7), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_896 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.LW, 1), (.L0, 3), (.LW, 0), (.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 11), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_902 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 14), (.LW, 1), (.L1, 0)], [(.R1, 12), (.R10, 1), (.R1, 3), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_908 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 1), (.L0, 8), (.LW, 1), (.L1, 0)], [(.R1, 2), (.R10, 6), (.R1, 7), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_914 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 1), (.L0, 7), (.LW, 1), (.L1, 0)], [(.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_920 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 0), (.L0, 3), (.LW, 1), (.L1, 0)], [(.R1, 7), (.R10, 0), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_926 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 0), (.L0, 3), (.LW, 1), (.L1, 0)], [(.R1, 0), (.R10, 2), (.R1, 3), (.R10, 1), (.R1, 7), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_932 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 4), (.LW, 1), (.L0, 3), (.LW, 1), (.L1, 0)], [(.R1, 6), (.R10, 1), (.R1, 7), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_938 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 1), (.L0, 0), (.LW, 1), (.L1, 0)], [(.R1, 8), (.R10, 0), (.R1, 7), (.R10, 1), (.R1, 7), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_944 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [(.L1, 12), (.L0, 7), (.LW, 2), (.L1, 0)], [(.R1, 10), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_950 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.LW, 0), (.L0, 3), (.LW, 2), (.L1, 0)], [(.R1, 2), (.R10, 3), (.R1, 11), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_956 : GuardedStackState StackMode TokL TokR :=
  ⟨.mAR, [(.L1, 0), (.L0, 0), (.LW, 2), (.L1, 0)], [(.R10, 1), (.R1, 3), (.R10, 0), (.R1, 3), (.R10, 1), (.R1, 11), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_962 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 1), (.L1, 8), (.L0, 3), (.LW, 3), (.L1, 0)], [(.R1, 12), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_968 : GuardedStackState StackMode TokL TokR :=
  ⟨.mFL, [(.L0, 2), (.LW, 4), (.L1, 0)], [(.R1, 0), (.R10, 1), (.R1, 15), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_974 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.LW, 3), (.L1, 0)], [(.R1, 2), (.R10, 0), (.R1, 19), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_975 : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL3, [(.L1, 0)], [(.R1, 18), (.R10, 0), (.R1, 19), (.R10, 0), (.R1, 15), (.R10, 2), (.R1, 3), (.R10, 3), (.R1, 7), (.R10, 3), (.R1, 0), (.R10, 0)]⟩
private def s_9 : GuardedStackState StackMode TokL TokR :=
  ⟨.mER, [(.L0, 0), (.L1, 4), (.LW, 0)], [(.R1, 0), (.R10, 0)]⟩

private theorem init_reaches_one_sided_word_stack_system :
    (init []) [target_tm]⊢⁺ evalStackCfg s₀ := by
  refine ⟨2, by decide, ?_⟩
  rw [evalStackCfg, s₀, encD_cons_D1, encD_nil, encN_single_N10_0]
  have hi : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : ListBlank (Fin 2)) {{0}}> (default : ListBlank (Fin 2))) := rfl
  rw [hi]; exact tm_init_blank

private lemma hop_0_2 : iterGuardedStack stepStack 2 s₀ = some s_2 := rfl
private lemma hop_2_3 : iterGuardedStack stepStack 1 s_2 = some s_3 := rfl
private lemma hop_3_4 : iterGuardedStack stepStack 1 s_3 = some s_4 := rfl
private lemma hop_4_8 : iterGuardedStack stepStack 4 s_4 = some s_8 := rfl
private lemma hop_8_14 : iterGuardedStack stepStack 6 s_8 = some s_14 := rfl
private lemma hop_14_15 : iterGuardedStack stepStack 1 s_14 = some s_15 := rfl
private lemma hop_15_21 : iterGuardedStack stepStack 6 s_15 = some s_21 := rfl
private lemma hop_21_26 : iterGuardedStack stepStack 5 s_21 = some s_26 := rfl
private lemma hop_26_32 : iterGuardedStack stepStack 6 s_26 = some s_32 := rfl
private lemma hop_32_38 : iterGuardedStack stepStack 6 s_32 = some s_38 := rfl
private lemma hop_38_43 : iterGuardedStack stepStack 5 s_38 = some s_43 := rfl
private lemma hop_43_44 : iterGuardedStack stepStack 1 s_43 = some s_44 := rfl
private lemma hop_44_50 : iterGuardedStack stepStack 6 s_44 = some s_50 := rfl
private lemma hop_50_56 : iterGuardedStack stepStack 6 s_50 = some s_56 := rfl
private lemma hop_56_62 : iterGuardedStack stepStack 6 s_56 = some s_62 := rfl
private lemma hop_62_68 : iterGuardedStack stepStack 6 s_62 = some s_68 := rfl
private lemma hop_68_74 : iterGuardedStack stepStack 6 s_68 = some s_74 := rfl
private lemma hop_74_80 : iterGuardedStack stepStack 6 s_74 = some s_80 := rfl
private lemma hop_80_86 : iterGuardedStack stepStack 6 s_80 = some s_86 := rfl
private lemma hop_86_92 : iterGuardedStack stepStack 6 s_86 = some s_92 := rfl
private lemma hop_92_98 : iterGuardedStack stepStack 6 s_92 = some s_98 := rfl
private lemma hop_98_104 : iterGuardedStack stepStack 6 s_98 = some s_104 := rfl
private lemma hop_104_110 : iterGuardedStack stepStack 6 s_104 = some s_110 := rfl
private lemma hop_110_116 : iterGuardedStack stepStack 6 s_110 = some s_116 := rfl
private lemma hop_116_122 : iterGuardedStack stepStack 6 s_116 = some s_122 := rfl
private lemma hop_122_128 : iterGuardedStack stepStack 6 s_122 = some s_128 := rfl
private lemma hop_128_134 : iterGuardedStack stepStack 6 s_128 = some s_134 := rfl
private lemma hop_134_140 : iterGuardedStack stepStack 6 s_134 = some s_140 := rfl
private lemma hop_140_146 : iterGuardedStack stepStack 6 s_140 = some s_146 := rfl
private lemma hop_146_152 : iterGuardedStack stepStack 6 s_146 = some s_152 := rfl
private lemma hop_152_158 : iterGuardedStack stepStack 6 s_152 = some s_158 := rfl
private lemma hop_158_164 : iterGuardedStack stepStack 6 s_158 = some s_164 := rfl
private lemma hop_164_170 : iterGuardedStack stepStack 6 s_164 = some s_170 := rfl
private lemma hop_170_176 : iterGuardedStack stepStack 6 s_170 = some s_176 := rfl
private lemma hop_176_182 : iterGuardedStack stepStack 6 s_176 = some s_182 := rfl
private lemma hop_182_188 : iterGuardedStack stepStack 6 s_182 = some s_188 := rfl
private lemma hop_188_194 : iterGuardedStack stepStack 6 s_188 = some s_194 := rfl
private lemma hop_194_200 : iterGuardedStack stepStack 6 s_194 = some s_200 := rfl
private lemma hop_200_206 : iterGuardedStack stepStack 6 s_200 = some s_206 := rfl
private lemma hop_206_212 : iterGuardedStack stepStack 6 s_206 = some s_212 := rfl
private lemma hop_212_218 : iterGuardedStack stepStack 6 s_212 = some s_218 := rfl
private lemma hop_218_224 : iterGuardedStack stepStack 6 s_218 = some s_224 := rfl
private lemma hop_224_230 : iterGuardedStack stepStack 6 s_224 = some s_230 := rfl
private lemma hop_230_236 : iterGuardedStack stepStack 6 s_230 = some s_236 := rfl
private lemma hop_236_242 : iterGuardedStack stepStack 6 s_236 = some s_242 := rfl
private lemma hop_242_248 : iterGuardedStack stepStack 6 s_242 = some s_248 := rfl
private lemma hop_248_254 : iterGuardedStack stepStack 6 s_248 = some s_254 := rfl
private lemma hop_254_260 : iterGuardedStack stepStack 6 s_254 = some s_260 := rfl
private lemma hop_260_266 : iterGuardedStack stepStack 6 s_260 = some s_266 := rfl
private lemma hop_266_272 : iterGuardedStack stepStack 6 s_266 = some s_272 := rfl
private lemma hop_272_278 : iterGuardedStack stepStack 6 s_272 = some s_278 := rfl
private lemma hop_278_284 : iterGuardedStack stepStack 6 s_278 = some s_284 := rfl
private lemma hop_284_290 : iterGuardedStack stepStack 6 s_284 = some s_290 := rfl
private lemma hop_290_296 : iterGuardedStack stepStack 6 s_290 = some s_296 := rfl
private lemma hop_296_302 : iterGuardedStack stepStack 6 s_296 = some s_302 := rfl
private lemma hop_302_308 : iterGuardedStack stepStack 6 s_302 = some s_308 := rfl
private lemma hop_308_314 : iterGuardedStack stepStack 6 s_308 = some s_314 := rfl
private lemma hop_314_320 : iterGuardedStack stepStack 6 s_314 = some s_320 := rfl
private lemma hop_320_326 : iterGuardedStack stepStack 6 s_320 = some s_326 := rfl
private lemma hop_326_332 : iterGuardedStack stepStack 6 s_326 = some s_332 := rfl
private lemma hop_332_338 : iterGuardedStack stepStack 6 s_332 = some s_338 := rfl
private lemma hop_338_344 : iterGuardedStack stepStack 6 s_338 = some s_344 := rfl
private lemma hop_344_350 : iterGuardedStack stepStack 6 s_344 = some s_350 := rfl
private lemma hop_350_356 : iterGuardedStack stepStack 6 s_350 = some s_356 := rfl
private lemma hop_356_362 : iterGuardedStack stepStack 6 s_356 = some s_362 := rfl
private lemma hop_362_368 : iterGuardedStack stepStack 6 s_362 = some s_368 := rfl
private lemma hop_368_374 : iterGuardedStack stepStack 6 s_368 = some s_374 := rfl
private lemma hop_374_380 : iterGuardedStack stepStack 6 s_374 = some s_380 := rfl
private lemma hop_380_386 : iterGuardedStack stepStack 6 s_380 = some s_386 := rfl
private lemma hop_386_392 : iterGuardedStack stepStack 6 s_386 = some s_392 := rfl
private lemma hop_392_398 : iterGuardedStack stepStack 6 s_392 = some s_398 := rfl
private lemma hop_398_404 : iterGuardedStack stepStack 6 s_398 = some s_404 := rfl
private lemma hop_404_410 : iterGuardedStack stepStack 6 s_404 = some s_410 := rfl
private lemma hop_410_416 : iterGuardedStack stepStack 6 s_410 = some s_416 := rfl
private lemma hop_416_422 : iterGuardedStack stepStack 6 s_416 = some s_422 := rfl
private lemma hop_422_428 : iterGuardedStack stepStack 6 s_422 = some s_428 := rfl
private lemma hop_428_434 : iterGuardedStack stepStack 6 s_428 = some s_434 := rfl
private lemma hop_434_440 : iterGuardedStack stepStack 6 s_434 = some s_440 := rfl
private lemma hop_440_446 : iterGuardedStack stepStack 6 s_440 = some s_446 := rfl
private lemma hop_446_452 : iterGuardedStack stepStack 6 s_446 = some s_452 := rfl
private lemma hop_452_458 : iterGuardedStack stepStack 6 s_452 = some s_458 := rfl
private lemma hop_458_464 : iterGuardedStack stepStack 6 s_458 = some s_464 := rfl
private lemma hop_464_470 : iterGuardedStack stepStack 6 s_464 = some s_470 := rfl
private lemma hop_470_476 : iterGuardedStack stepStack 6 s_470 = some s_476 := rfl
private lemma hop_476_482 : iterGuardedStack stepStack 6 s_476 = some s_482 := rfl
private lemma hop_482_488 : iterGuardedStack stepStack 6 s_482 = some s_488 := rfl
private lemma hop_488_494 : iterGuardedStack stepStack 6 s_488 = some s_494 := rfl
private lemma hop_494_500 : iterGuardedStack stepStack 6 s_494 = some s_500 := rfl
private lemma hop_500_506 : iterGuardedStack stepStack 6 s_500 = some s_506 := rfl
private lemma hop_506_512 : iterGuardedStack stepStack 6 s_506 = some s_512 := rfl
private lemma hop_512_518 : iterGuardedStack stepStack 6 s_512 = some s_518 := rfl
private lemma hop_518_524 : iterGuardedStack stepStack 6 s_518 = some s_524 := rfl
private lemma hop_524_530 : iterGuardedStack stepStack 6 s_524 = some s_530 := rfl
private lemma hop_530_536 : iterGuardedStack stepStack 6 s_530 = some s_536 := rfl
private lemma hop_536_542 : iterGuardedStack stepStack 6 s_536 = some s_542 := rfl
private lemma hop_542_548 : iterGuardedStack stepStack 6 s_542 = some s_548 := rfl
private lemma hop_548_554 : iterGuardedStack stepStack 6 s_548 = some s_554 := rfl
private lemma hop_554_560 : iterGuardedStack stepStack 6 s_554 = some s_560 := rfl
private lemma hop_560_566 : iterGuardedStack stepStack 6 s_560 = some s_566 := rfl
private lemma hop_566_572 : iterGuardedStack stepStack 6 s_566 = some s_572 := rfl
private lemma hop_572_578 : iterGuardedStack stepStack 6 s_572 = some s_578 := rfl
private lemma hop_578_584 : iterGuardedStack stepStack 6 s_578 = some s_584 := rfl
private lemma hop_584_590 : iterGuardedStack stepStack 6 s_584 = some s_590 := rfl
private lemma hop_590_596 : iterGuardedStack stepStack 6 s_590 = some s_596 := rfl
private lemma hop_596_602 : iterGuardedStack stepStack 6 s_596 = some s_602 := rfl
private lemma hop_602_608 : iterGuardedStack stepStack 6 s_602 = some s_608 := rfl
private lemma hop_608_614 : iterGuardedStack stepStack 6 s_608 = some s_614 := rfl
private lemma hop_614_620 : iterGuardedStack stepStack 6 s_614 = some s_620 := rfl
private lemma hop_620_626 : iterGuardedStack stepStack 6 s_620 = some s_626 := rfl
private lemma hop_626_632 : iterGuardedStack stepStack 6 s_626 = some s_632 := rfl
private lemma hop_632_638 : iterGuardedStack stepStack 6 s_632 = some s_638 := rfl
private lemma hop_638_644 : iterGuardedStack stepStack 6 s_638 = some s_644 := rfl
private lemma hop_644_650 : iterGuardedStack stepStack 6 s_644 = some s_650 := rfl
private lemma hop_650_656 : iterGuardedStack stepStack 6 s_650 = some s_656 := rfl
private lemma hop_656_662 : iterGuardedStack stepStack 6 s_656 = some s_662 := rfl
private lemma hop_662_668 : iterGuardedStack stepStack 6 s_662 = some s_668 := rfl
private lemma hop_668_674 : iterGuardedStack stepStack 6 s_668 = some s_674 := rfl
private lemma hop_674_680 : iterGuardedStack stepStack 6 s_674 = some s_680 := rfl
private lemma hop_680_686 : iterGuardedStack stepStack 6 s_680 = some s_686 := rfl
private lemma hop_686_692 : iterGuardedStack stepStack 6 s_686 = some s_692 := rfl
private lemma hop_692_698 : iterGuardedStack stepStack 6 s_692 = some s_698 := rfl
private lemma hop_698_704 : iterGuardedStack stepStack 6 s_698 = some s_704 := rfl
private lemma hop_704_710 : iterGuardedStack stepStack 6 s_704 = some s_710 := rfl
private lemma hop_710_716 : iterGuardedStack stepStack 6 s_710 = some s_716 := rfl
private lemma hop_716_722 : iterGuardedStack stepStack 6 s_716 = some s_722 := rfl
private lemma hop_722_728 : iterGuardedStack stepStack 6 s_722 = some s_728 := rfl
private lemma hop_728_734 : iterGuardedStack stepStack 6 s_728 = some s_734 := rfl
private lemma hop_734_740 : iterGuardedStack stepStack 6 s_734 = some s_740 := rfl
private lemma hop_740_746 : iterGuardedStack stepStack 6 s_740 = some s_746 := rfl
private lemma hop_746_752 : iterGuardedStack stepStack 6 s_746 = some s_752 := rfl
private lemma hop_752_758 : iterGuardedStack stepStack 6 s_752 = some s_758 := rfl
private lemma hop_758_764 : iterGuardedStack stepStack 6 s_758 = some s_764 := rfl
private lemma hop_764_770 : iterGuardedStack stepStack 6 s_764 = some s_770 := rfl
private lemma hop_770_776 : iterGuardedStack stepStack 6 s_770 = some s_776 := rfl
private lemma hop_776_782 : iterGuardedStack stepStack 6 s_776 = some s_782 := rfl
private lemma hop_782_788 : iterGuardedStack stepStack 6 s_782 = some s_788 := rfl
private lemma hop_788_794 : iterGuardedStack stepStack 6 s_788 = some s_794 := rfl
private lemma hop_794_800 : iterGuardedStack stepStack 6 s_794 = some s_800 := rfl
private lemma hop_800_806 : iterGuardedStack stepStack 6 s_800 = some s_806 := rfl
private lemma hop_806_812 : iterGuardedStack stepStack 6 s_806 = some s_812 := rfl
private lemma hop_812_818 : iterGuardedStack stepStack 6 s_812 = some s_818 := rfl
private lemma hop_818_824 : iterGuardedStack stepStack 6 s_818 = some s_824 := rfl
private lemma hop_824_830 : iterGuardedStack stepStack 6 s_824 = some s_830 := rfl
private lemma hop_830_836 : iterGuardedStack stepStack 6 s_830 = some s_836 := rfl
private lemma hop_836_842 : iterGuardedStack stepStack 6 s_836 = some s_842 := rfl
private lemma hop_842_848 : iterGuardedStack stepStack 6 s_842 = some s_848 := rfl
private lemma hop_848_854 : iterGuardedStack stepStack 6 s_848 = some s_854 := rfl
private lemma hop_854_860 : iterGuardedStack stepStack 6 s_854 = some s_860 := rfl
private lemma hop_860_866 : iterGuardedStack stepStack 6 s_860 = some s_866 := rfl
private lemma hop_866_872 : iterGuardedStack stepStack 6 s_866 = some s_872 := rfl
private lemma hop_872_878 : iterGuardedStack stepStack 6 s_872 = some s_878 := rfl
private lemma hop_878_884 : iterGuardedStack stepStack 6 s_878 = some s_884 := rfl
private lemma hop_884_890 : iterGuardedStack stepStack 6 s_884 = some s_890 := rfl
private lemma hop_890_896 : iterGuardedStack stepStack 6 s_890 = some s_896 := rfl
private lemma hop_896_902 : iterGuardedStack stepStack 6 s_896 = some s_902 := rfl
private lemma hop_902_908 : iterGuardedStack stepStack 6 s_902 = some s_908 := rfl
private lemma hop_908_914 : iterGuardedStack stepStack 6 s_908 = some s_914 := rfl
private lemma hop_914_920 : iterGuardedStack stepStack 6 s_914 = some s_920 := rfl
private lemma hop_920_926 : iterGuardedStack stepStack 6 s_920 = some s_926 := rfl
private lemma hop_926_932 : iterGuardedStack stepStack 6 s_926 = some s_932 := rfl
private lemma hop_932_938 : iterGuardedStack stepStack 6 s_932 = some s_938 := rfl
private lemma hop_938_944 : iterGuardedStack stepStack 6 s_938 = some s_944 := rfl
private lemma hop_944_950 : iterGuardedStack stepStack 6 s_944 = some s_950 := rfl
private lemma hop_950_956 : iterGuardedStack stepStack 6 s_950 = some s_956 := rfl
private lemma hop_956_962 : iterGuardedStack stepStack 6 s_956 = some s_962 := rfl
private lemma hop_962_968 : iterGuardedStack stepStack 6 s_962 = some s_968 := rfl
private lemma hop_968_974 : iterGuardedStack stepStack 6 s_968 = some s_974 := rfl

private lemma orb_2 : iterGuardedStack stepStack 2 s₀ = some s_2 := hop_0_2
private lemma orb_3 : iterGuardedStack stepStack 3 s₀ = some s_3 :=
  iterStack_trans_eq 2 1 3 s₀ s_2 s_3 rfl orb_2 hop_2_3
private lemma orb_4 : iterGuardedStack stepStack 4 s₀ = some s_4 :=
  iterStack_trans_eq 3 1 4 s₀ s_3 s_4 rfl orb_3 hop_3_4
private lemma orb_8 : iterGuardedStack stepStack 8 s₀ = some s_8 :=
  iterStack_trans_eq 4 4 8 s₀ s_4 s_8 rfl orb_4 hop_4_8
private lemma orb_14 : iterGuardedStack stepStack 14 s₀ = some s_14 :=
  iterStack_trans_eq 8 6 14 s₀ s_8 s_14 rfl orb_8 hop_8_14
private lemma orb_15 : iterGuardedStack stepStack 15 s₀ = some s_15 :=
  iterStack_trans_eq 14 1 15 s₀ s_14 s_15 rfl orb_14 hop_14_15
private lemma orb_21 : iterGuardedStack stepStack 21 s₀ = some s_21 :=
  iterStack_trans_eq 15 6 21 s₀ s_15 s_21 rfl orb_15 hop_15_21
private lemma orb_26 : iterGuardedStack stepStack 26 s₀ = some s_26 :=
  iterStack_trans_eq 21 5 26 s₀ s_21 s_26 rfl orb_21 hop_21_26
private lemma orb_32 : iterGuardedStack stepStack 32 s₀ = some s_32 :=
  iterStack_trans_eq 26 6 32 s₀ s_26 s_32 rfl orb_26 hop_26_32
private lemma orb_38 : iterGuardedStack stepStack 38 s₀ = some s_38 :=
  iterStack_trans_eq 32 6 38 s₀ s_32 s_38 rfl orb_32 hop_32_38
private lemma orb_43 : iterGuardedStack stepStack 43 s₀ = some s_43 :=
  iterStack_trans_eq 38 5 43 s₀ s_38 s_43 rfl orb_38 hop_38_43
private lemma orb_44 : iterGuardedStack stepStack 44 s₀ = some s_44 :=
  iterStack_trans_eq 43 1 44 s₀ s_43 s_44 rfl orb_43 hop_43_44
private lemma orb_50 : iterGuardedStack stepStack 50 s₀ = some s_50 :=
  iterStack_trans_eq 44 6 50 s₀ s_44 s_50 rfl orb_44 hop_44_50
private lemma orb_56 : iterGuardedStack stepStack 56 s₀ = some s_56 :=
  iterStack_trans_eq 50 6 56 s₀ s_50 s_56 rfl orb_50 hop_50_56
private lemma orb_62 : iterGuardedStack stepStack 62 s₀ = some s_62 :=
  iterStack_trans_eq 56 6 62 s₀ s_56 s_62 rfl orb_56 hop_56_62
private lemma orb_68 : iterGuardedStack stepStack 68 s₀ = some s_68 :=
  iterStack_trans_eq 62 6 68 s₀ s_62 s_68 rfl orb_62 hop_62_68
private lemma orb_74 : iterGuardedStack stepStack 74 s₀ = some s_74 :=
  iterStack_trans_eq 68 6 74 s₀ s_68 s_74 rfl orb_68 hop_68_74
private lemma orb_80 : iterGuardedStack stepStack 80 s₀ = some s_80 :=
  iterStack_trans_eq 74 6 80 s₀ s_74 s_80 rfl orb_74 hop_74_80
private lemma orb_86 : iterGuardedStack stepStack 86 s₀ = some s_86 :=
  iterStack_trans_eq 80 6 86 s₀ s_80 s_86 rfl orb_80 hop_80_86
private lemma orb_92 : iterGuardedStack stepStack 92 s₀ = some s_92 :=
  iterStack_trans_eq 86 6 92 s₀ s_86 s_92 rfl orb_86 hop_86_92
private lemma orb_98 : iterGuardedStack stepStack 98 s₀ = some s_98 :=
  iterStack_trans_eq 92 6 98 s₀ s_92 s_98 rfl orb_92 hop_92_98
private lemma orb_104 : iterGuardedStack stepStack 104 s₀ = some s_104 :=
  iterStack_trans_eq 98 6 104 s₀ s_98 s_104 rfl orb_98 hop_98_104
private lemma orb_110 : iterGuardedStack stepStack 110 s₀ = some s_110 :=
  iterStack_trans_eq 104 6 110 s₀ s_104 s_110 rfl orb_104 hop_104_110
private lemma orb_116 : iterGuardedStack stepStack 116 s₀ = some s_116 :=
  iterStack_trans_eq 110 6 116 s₀ s_110 s_116 rfl orb_110 hop_110_116
private lemma orb_122 : iterGuardedStack stepStack 122 s₀ = some s_122 :=
  iterStack_trans_eq 116 6 122 s₀ s_116 s_122 rfl orb_116 hop_116_122
private lemma orb_128 : iterGuardedStack stepStack 128 s₀ = some s_128 :=
  iterStack_trans_eq 122 6 128 s₀ s_122 s_128 rfl orb_122 hop_122_128
private lemma orb_134 : iterGuardedStack stepStack 134 s₀ = some s_134 :=
  iterStack_trans_eq 128 6 134 s₀ s_128 s_134 rfl orb_128 hop_128_134
private lemma orb_140 : iterGuardedStack stepStack 140 s₀ = some s_140 :=
  iterStack_trans_eq 134 6 140 s₀ s_134 s_140 rfl orb_134 hop_134_140
private lemma orb_146 : iterGuardedStack stepStack 146 s₀ = some s_146 :=
  iterStack_trans_eq 140 6 146 s₀ s_140 s_146 rfl orb_140 hop_140_146
private lemma orb_152 : iterGuardedStack stepStack 152 s₀ = some s_152 :=
  iterStack_trans_eq 146 6 152 s₀ s_146 s_152 rfl orb_146 hop_146_152
private lemma orb_158 : iterGuardedStack stepStack 158 s₀ = some s_158 :=
  iterStack_trans_eq 152 6 158 s₀ s_152 s_158 rfl orb_152 hop_152_158
private lemma orb_164 : iterGuardedStack stepStack 164 s₀ = some s_164 :=
  iterStack_trans_eq 158 6 164 s₀ s_158 s_164 rfl orb_158 hop_158_164
private lemma orb_170 : iterGuardedStack stepStack 170 s₀ = some s_170 :=
  iterStack_trans_eq 164 6 170 s₀ s_164 s_170 rfl orb_164 hop_164_170
private lemma orb_176 : iterGuardedStack stepStack 176 s₀ = some s_176 :=
  iterStack_trans_eq 170 6 176 s₀ s_170 s_176 rfl orb_170 hop_170_176
private lemma orb_182 : iterGuardedStack stepStack 182 s₀ = some s_182 :=
  iterStack_trans_eq 176 6 182 s₀ s_176 s_182 rfl orb_176 hop_176_182
private lemma orb_188 : iterGuardedStack stepStack 188 s₀ = some s_188 :=
  iterStack_trans_eq 182 6 188 s₀ s_182 s_188 rfl orb_182 hop_182_188
private lemma orb_194 : iterGuardedStack stepStack 194 s₀ = some s_194 :=
  iterStack_trans_eq 188 6 194 s₀ s_188 s_194 rfl orb_188 hop_188_194
private lemma orb_200 : iterGuardedStack stepStack 200 s₀ = some s_200 :=
  iterStack_trans_eq 194 6 200 s₀ s_194 s_200 rfl orb_194 hop_194_200
private lemma orb_206 : iterGuardedStack stepStack 206 s₀ = some s_206 :=
  iterStack_trans_eq 200 6 206 s₀ s_200 s_206 rfl orb_200 hop_200_206
private lemma orb_212 : iterGuardedStack stepStack 212 s₀ = some s_212 :=
  iterStack_trans_eq 206 6 212 s₀ s_206 s_212 rfl orb_206 hop_206_212
private lemma orb_218 : iterGuardedStack stepStack 218 s₀ = some s_218 :=
  iterStack_trans_eq 212 6 218 s₀ s_212 s_218 rfl orb_212 hop_212_218
private lemma orb_224 : iterGuardedStack stepStack 224 s₀ = some s_224 :=
  iterStack_trans_eq 218 6 224 s₀ s_218 s_224 rfl orb_218 hop_218_224
private lemma orb_230 : iterGuardedStack stepStack 230 s₀ = some s_230 :=
  iterStack_trans_eq 224 6 230 s₀ s_224 s_230 rfl orb_224 hop_224_230
private lemma orb_236 : iterGuardedStack stepStack 236 s₀ = some s_236 :=
  iterStack_trans_eq 230 6 236 s₀ s_230 s_236 rfl orb_230 hop_230_236
private lemma orb_242 : iterGuardedStack stepStack 242 s₀ = some s_242 :=
  iterStack_trans_eq 236 6 242 s₀ s_236 s_242 rfl orb_236 hop_236_242
private lemma orb_248 : iterGuardedStack stepStack 248 s₀ = some s_248 :=
  iterStack_trans_eq 242 6 248 s₀ s_242 s_248 rfl orb_242 hop_242_248
private lemma orb_254 : iterGuardedStack stepStack 254 s₀ = some s_254 :=
  iterStack_trans_eq 248 6 254 s₀ s_248 s_254 rfl orb_248 hop_248_254
private lemma orb_260 : iterGuardedStack stepStack 260 s₀ = some s_260 :=
  iterStack_trans_eq 254 6 260 s₀ s_254 s_260 rfl orb_254 hop_254_260
private lemma orb_266 : iterGuardedStack stepStack 266 s₀ = some s_266 :=
  iterStack_trans_eq 260 6 266 s₀ s_260 s_266 rfl orb_260 hop_260_266
private lemma orb_272 : iterGuardedStack stepStack 272 s₀ = some s_272 :=
  iterStack_trans_eq 266 6 272 s₀ s_266 s_272 rfl orb_266 hop_266_272
private lemma orb_278 : iterGuardedStack stepStack 278 s₀ = some s_278 :=
  iterStack_trans_eq 272 6 278 s₀ s_272 s_278 rfl orb_272 hop_272_278
private lemma orb_284 : iterGuardedStack stepStack 284 s₀ = some s_284 :=
  iterStack_trans_eq 278 6 284 s₀ s_278 s_284 rfl orb_278 hop_278_284
private lemma orb_290 : iterGuardedStack stepStack 290 s₀ = some s_290 :=
  iterStack_trans_eq 284 6 290 s₀ s_284 s_290 rfl orb_284 hop_284_290
private lemma orb_296 : iterGuardedStack stepStack 296 s₀ = some s_296 :=
  iterStack_trans_eq 290 6 296 s₀ s_290 s_296 rfl orb_290 hop_290_296
private lemma orb_302 : iterGuardedStack stepStack 302 s₀ = some s_302 :=
  iterStack_trans_eq 296 6 302 s₀ s_296 s_302 rfl orb_296 hop_296_302
private lemma orb_308 : iterGuardedStack stepStack 308 s₀ = some s_308 :=
  iterStack_trans_eq 302 6 308 s₀ s_302 s_308 rfl orb_302 hop_302_308
private lemma orb_314 : iterGuardedStack stepStack 314 s₀ = some s_314 :=
  iterStack_trans_eq 308 6 314 s₀ s_308 s_314 rfl orb_308 hop_308_314
private lemma orb_320 : iterGuardedStack stepStack 320 s₀ = some s_320 :=
  iterStack_trans_eq 314 6 320 s₀ s_314 s_320 rfl orb_314 hop_314_320
private lemma orb_326 : iterGuardedStack stepStack 326 s₀ = some s_326 :=
  iterStack_trans_eq 320 6 326 s₀ s_320 s_326 rfl orb_320 hop_320_326
private lemma orb_332 : iterGuardedStack stepStack 332 s₀ = some s_332 :=
  iterStack_trans_eq 326 6 332 s₀ s_326 s_332 rfl orb_326 hop_326_332
private lemma orb_338 : iterGuardedStack stepStack 338 s₀ = some s_338 :=
  iterStack_trans_eq 332 6 338 s₀ s_332 s_338 rfl orb_332 hop_332_338
private lemma orb_344 : iterGuardedStack stepStack 344 s₀ = some s_344 :=
  iterStack_trans_eq 338 6 344 s₀ s_338 s_344 rfl orb_338 hop_338_344
private lemma orb_350 : iterGuardedStack stepStack 350 s₀ = some s_350 :=
  iterStack_trans_eq 344 6 350 s₀ s_344 s_350 rfl orb_344 hop_344_350
private lemma orb_356 : iterGuardedStack stepStack 356 s₀ = some s_356 :=
  iterStack_trans_eq 350 6 356 s₀ s_350 s_356 rfl orb_350 hop_350_356
private lemma orb_362 : iterGuardedStack stepStack 362 s₀ = some s_362 :=
  iterStack_trans_eq 356 6 362 s₀ s_356 s_362 rfl orb_356 hop_356_362
private lemma orb_368 : iterGuardedStack stepStack 368 s₀ = some s_368 :=
  iterStack_trans_eq 362 6 368 s₀ s_362 s_368 rfl orb_362 hop_362_368
private lemma orb_374 : iterGuardedStack stepStack 374 s₀ = some s_374 :=
  iterStack_trans_eq 368 6 374 s₀ s_368 s_374 rfl orb_368 hop_368_374
private lemma orb_380 : iterGuardedStack stepStack 380 s₀ = some s_380 :=
  iterStack_trans_eq 374 6 380 s₀ s_374 s_380 rfl orb_374 hop_374_380
private lemma orb_386 : iterGuardedStack stepStack 386 s₀ = some s_386 :=
  iterStack_trans_eq 380 6 386 s₀ s_380 s_386 rfl orb_380 hop_380_386
private lemma orb_392 : iterGuardedStack stepStack 392 s₀ = some s_392 :=
  iterStack_trans_eq 386 6 392 s₀ s_386 s_392 rfl orb_386 hop_386_392
private lemma orb_398 : iterGuardedStack stepStack 398 s₀ = some s_398 :=
  iterStack_trans_eq 392 6 398 s₀ s_392 s_398 rfl orb_392 hop_392_398
private lemma orb_404 : iterGuardedStack stepStack 404 s₀ = some s_404 :=
  iterStack_trans_eq 398 6 404 s₀ s_398 s_404 rfl orb_398 hop_398_404
private lemma orb_410 : iterGuardedStack stepStack 410 s₀ = some s_410 :=
  iterStack_trans_eq 404 6 410 s₀ s_404 s_410 rfl orb_404 hop_404_410
private lemma orb_416 : iterGuardedStack stepStack 416 s₀ = some s_416 :=
  iterStack_trans_eq 410 6 416 s₀ s_410 s_416 rfl orb_410 hop_410_416
private lemma orb_422 : iterGuardedStack stepStack 422 s₀ = some s_422 :=
  iterStack_trans_eq 416 6 422 s₀ s_416 s_422 rfl orb_416 hop_416_422
private lemma orb_428 : iterGuardedStack stepStack 428 s₀ = some s_428 :=
  iterStack_trans_eq 422 6 428 s₀ s_422 s_428 rfl orb_422 hop_422_428
private lemma orb_434 : iterGuardedStack stepStack 434 s₀ = some s_434 :=
  iterStack_trans_eq 428 6 434 s₀ s_428 s_434 rfl orb_428 hop_428_434
private lemma orb_440 : iterGuardedStack stepStack 440 s₀ = some s_440 :=
  iterStack_trans_eq 434 6 440 s₀ s_434 s_440 rfl orb_434 hop_434_440
private lemma orb_446 : iterGuardedStack stepStack 446 s₀ = some s_446 :=
  iterStack_trans_eq 440 6 446 s₀ s_440 s_446 rfl orb_440 hop_440_446
private lemma orb_452 : iterGuardedStack stepStack 452 s₀ = some s_452 :=
  iterStack_trans_eq 446 6 452 s₀ s_446 s_452 rfl orb_446 hop_446_452
private lemma orb_458 : iterGuardedStack stepStack 458 s₀ = some s_458 :=
  iterStack_trans_eq 452 6 458 s₀ s_452 s_458 rfl orb_452 hop_452_458
private lemma orb_464 : iterGuardedStack stepStack 464 s₀ = some s_464 :=
  iterStack_trans_eq 458 6 464 s₀ s_458 s_464 rfl orb_458 hop_458_464
private lemma orb_470 : iterGuardedStack stepStack 470 s₀ = some s_470 :=
  iterStack_trans_eq 464 6 470 s₀ s_464 s_470 rfl orb_464 hop_464_470
private lemma orb_476 : iterGuardedStack stepStack 476 s₀ = some s_476 :=
  iterStack_trans_eq 470 6 476 s₀ s_470 s_476 rfl orb_470 hop_470_476
private lemma orb_482 : iterGuardedStack stepStack 482 s₀ = some s_482 :=
  iterStack_trans_eq 476 6 482 s₀ s_476 s_482 rfl orb_476 hop_476_482
private lemma orb_488 : iterGuardedStack stepStack 488 s₀ = some s_488 :=
  iterStack_trans_eq 482 6 488 s₀ s_482 s_488 rfl orb_482 hop_482_488
private lemma orb_494 : iterGuardedStack stepStack 494 s₀ = some s_494 :=
  iterStack_trans_eq 488 6 494 s₀ s_488 s_494 rfl orb_488 hop_488_494
private lemma orb_500 : iterGuardedStack stepStack 500 s₀ = some s_500 :=
  iterStack_trans_eq 494 6 500 s₀ s_494 s_500 rfl orb_494 hop_494_500
private lemma orb_506 : iterGuardedStack stepStack 506 s₀ = some s_506 :=
  iterStack_trans_eq 500 6 506 s₀ s_500 s_506 rfl orb_500 hop_500_506
private lemma orb_512 : iterGuardedStack stepStack 512 s₀ = some s_512 :=
  iterStack_trans_eq 506 6 512 s₀ s_506 s_512 rfl orb_506 hop_506_512
private lemma orb_518 : iterGuardedStack stepStack 518 s₀ = some s_518 :=
  iterStack_trans_eq 512 6 518 s₀ s_512 s_518 rfl orb_512 hop_512_518
private lemma orb_524 : iterGuardedStack stepStack 524 s₀ = some s_524 :=
  iterStack_trans_eq 518 6 524 s₀ s_518 s_524 rfl orb_518 hop_518_524
private lemma orb_530 : iterGuardedStack stepStack 530 s₀ = some s_530 :=
  iterStack_trans_eq 524 6 530 s₀ s_524 s_530 rfl orb_524 hop_524_530
private lemma orb_536 : iterGuardedStack stepStack 536 s₀ = some s_536 :=
  iterStack_trans_eq 530 6 536 s₀ s_530 s_536 rfl orb_530 hop_530_536
private lemma orb_542 : iterGuardedStack stepStack 542 s₀ = some s_542 :=
  iterStack_trans_eq 536 6 542 s₀ s_536 s_542 rfl orb_536 hop_536_542
private lemma orb_548 : iterGuardedStack stepStack 548 s₀ = some s_548 :=
  iterStack_trans_eq 542 6 548 s₀ s_542 s_548 rfl orb_542 hop_542_548
private lemma orb_554 : iterGuardedStack stepStack 554 s₀ = some s_554 :=
  iterStack_trans_eq 548 6 554 s₀ s_548 s_554 rfl orb_548 hop_548_554
private lemma orb_560 : iterGuardedStack stepStack 560 s₀ = some s_560 :=
  iterStack_trans_eq 554 6 560 s₀ s_554 s_560 rfl orb_554 hop_554_560
private lemma orb_566 : iterGuardedStack stepStack 566 s₀ = some s_566 :=
  iterStack_trans_eq 560 6 566 s₀ s_560 s_566 rfl orb_560 hop_560_566
private lemma orb_572 : iterGuardedStack stepStack 572 s₀ = some s_572 :=
  iterStack_trans_eq 566 6 572 s₀ s_566 s_572 rfl orb_566 hop_566_572
private lemma orb_578 : iterGuardedStack stepStack 578 s₀ = some s_578 :=
  iterStack_trans_eq 572 6 578 s₀ s_572 s_578 rfl orb_572 hop_572_578
private lemma orb_584 : iterGuardedStack stepStack 584 s₀ = some s_584 :=
  iterStack_trans_eq 578 6 584 s₀ s_578 s_584 rfl orb_578 hop_578_584
private lemma orb_590 : iterGuardedStack stepStack 590 s₀ = some s_590 :=
  iterStack_trans_eq 584 6 590 s₀ s_584 s_590 rfl orb_584 hop_584_590
private lemma orb_596 : iterGuardedStack stepStack 596 s₀ = some s_596 :=
  iterStack_trans_eq 590 6 596 s₀ s_590 s_596 rfl orb_590 hop_590_596
private lemma orb_602 : iterGuardedStack stepStack 602 s₀ = some s_602 :=
  iterStack_trans_eq 596 6 602 s₀ s_596 s_602 rfl orb_596 hop_596_602
private lemma orb_608 : iterGuardedStack stepStack 608 s₀ = some s_608 :=
  iterStack_trans_eq 602 6 608 s₀ s_602 s_608 rfl orb_602 hop_602_608
private lemma orb_614 : iterGuardedStack stepStack 614 s₀ = some s_614 :=
  iterStack_trans_eq 608 6 614 s₀ s_608 s_614 rfl orb_608 hop_608_614
private lemma orb_620 : iterGuardedStack stepStack 620 s₀ = some s_620 :=
  iterStack_trans_eq 614 6 620 s₀ s_614 s_620 rfl orb_614 hop_614_620
private lemma orb_626 : iterGuardedStack stepStack 626 s₀ = some s_626 :=
  iterStack_trans_eq 620 6 626 s₀ s_620 s_626 rfl orb_620 hop_620_626
private lemma orb_632 : iterGuardedStack stepStack 632 s₀ = some s_632 :=
  iterStack_trans_eq 626 6 632 s₀ s_626 s_632 rfl orb_626 hop_626_632
private lemma orb_638 : iterGuardedStack stepStack 638 s₀ = some s_638 :=
  iterStack_trans_eq 632 6 638 s₀ s_632 s_638 rfl orb_632 hop_632_638
private lemma orb_644 : iterGuardedStack stepStack 644 s₀ = some s_644 :=
  iterStack_trans_eq 638 6 644 s₀ s_638 s_644 rfl orb_638 hop_638_644
private lemma orb_650 : iterGuardedStack stepStack 650 s₀ = some s_650 :=
  iterStack_trans_eq 644 6 650 s₀ s_644 s_650 rfl orb_644 hop_644_650
private lemma orb_656 : iterGuardedStack stepStack 656 s₀ = some s_656 :=
  iterStack_trans_eq 650 6 656 s₀ s_650 s_656 rfl orb_650 hop_650_656
private lemma orb_662 : iterGuardedStack stepStack 662 s₀ = some s_662 :=
  iterStack_trans_eq 656 6 662 s₀ s_656 s_662 rfl orb_656 hop_656_662
private lemma orb_668 : iterGuardedStack stepStack 668 s₀ = some s_668 :=
  iterStack_trans_eq 662 6 668 s₀ s_662 s_668 rfl orb_662 hop_662_668
private lemma orb_674 : iterGuardedStack stepStack 674 s₀ = some s_674 :=
  iterStack_trans_eq 668 6 674 s₀ s_668 s_674 rfl orb_668 hop_668_674
private lemma orb_680 : iterGuardedStack stepStack 680 s₀ = some s_680 :=
  iterStack_trans_eq 674 6 680 s₀ s_674 s_680 rfl orb_674 hop_674_680
private lemma orb_686 : iterGuardedStack stepStack 686 s₀ = some s_686 :=
  iterStack_trans_eq 680 6 686 s₀ s_680 s_686 rfl orb_680 hop_680_686
private lemma orb_692 : iterGuardedStack stepStack 692 s₀ = some s_692 :=
  iterStack_trans_eq 686 6 692 s₀ s_686 s_692 rfl orb_686 hop_686_692
private lemma orb_698 : iterGuardedStack stepStack 698 s₀ = some s_698 :=
  iterStack_trans_eq 692 6 698 s₀ s_692 s_698 rfl orb_692 hop_692_698
private lemma orb_704 : iterGuardedStack stepStack 704 s₀ = some s_704 :=
  iterStack_trans_eq 698 6 704 s₀ s_698 s_704 rfl orb_698 hop_698_704
private lemma orb_710 : iterGuardedStack stepStack 710 s₀ = some s_710 :=
  iterStack_trans_eq 704 6 710 s₀ s_704 s_710 rfl orb_704 hop_704_710
private lemma orb_716 : iterGuardedStack stepStack 716 s₀ = some s_716 :=
  iterStack_trans_eq 710 6 716 s₀ s_710 s_716 rfl orb_710 hop_710_716
private lemma orb_722 : iterGuardedStack stepStack 722 s₀ = some s_722 :=
  iterStack_trans_eq 716 6 722 s₀ s_716 s_722 rfl orb_716 hop_716_722
private lemma orb_728 : iterGuardedStack stepStack 728 s₀ = some s_728 :=
  iterStack_trans_eq 722 6 728 s₀ s_722 s_728 rfl orb_722 hop_722_728
private lemma orb_734 : iterGuardedStack stepStack 734 s₀ = some s_734 :=
  iterStack_trans_eq 728 6 734 s₀ s_728 s_734 rfl orb_728 hop_728_734
private lemma orb_740 : iterGuardedStack stepStack 740 s₀ = some s_740 :=
  iterStack_trans_eq 734 6 740 s₀ s_734 s_740 rfl orb_734 hop_734_740
private lemma orb_746 : iterGuardedStack stepStack 746 s₀ = some s_746 :=
  iterStack_trans_eq 740 6 746 s₀ s_740 s_746 rfl orb_740 hop_740_746
private lemma orb_752 : iterGuardedStack stepStack 752 s₀ = some s_752 :=
  iterStack_trans_eq 746 6 752 s₀ s_746 s_752 rfl orb_746 hop_746_752
private lemma orb_758 : iterGuardedStack stepStack 758 s₀ = some s_758 :=
  iterStack_trans_eq 752 6 758 s₀ s_752 s_758 rfl orb_752 hop_752_758
private lemma orb_764 : iterGuardedStack stepStack 764 s₀ = some s_764 :=
  iterStack_trans_eq 758 6 764 s₀ s_758 s_764 rfl orb_758 hop_758_764
private lemma orb_770 : iterGuardedStack stepStack 770 s₀ = some s_770 :=
  iterStack_trans_eq 764 6 770 s₀ s_764 s_770 rfl orb_764 hop_764_770
private lemma orb_776 : iterGuardedStack stepStack 776 s₀ = some s_776 :=
  iterStack_trans_eq 770 6 776 s₀ s_770 s_776 rfl orb_770 hop_770_776
private lemma orb_782 : iterGuardedStack stepStack 782 s₀ = some s_782 :=
  iterStack_trans_eq 776 6 782 s₀ s_776 s_782 rfl orb_776 hop_776_782
private lemma orb_788 : iterGuardedStack stepStack 788 s₀ = some s_788 :=
  iterStack_trans_eq 782 6 788 s₀ s_782 s_788 rfl orb_782 hop_782_788
private lemma orb_794 : iterGuardedStack stepStack 794 s₀ = some s_794 :=
  iterStack_trans_eq 788 6 794 s₀ s_788 s_794 rfl orb_788 hop_788_794
private lemma orb_800 : iterGuardedStack stepStack 800 s₀ = some s_800 :=
  iterStack_trans_eq 794 6 800 s₀ s_794 s_800 rfl orb_794 hop_794_800
private lemma orb_806 : iterGuardedStack stepStack 806 s₀ = some s_806 :=
  iterStack_trans_eq 800 6 806 s₀ s_800 s_806 rfl orb_800 hop_800_806
private lemma orb_812 : iterGuardedStack stepStack 812 s₀ = some s_812 :=
  iterStack_trans_eq 806 6 812 s₀ s_806 s_812 rfl orb_806 hop_806_812
private lemma orb_818 : iterGuardedStack stepStack 818 s₀ = some s_818 :=
  iterStack_trans_eq 812 6 818 s₀ s_812 s_818 rfl orb_812 hop_812_818
private lemma orb_824 : iterGuardedStack stepStack 824 s₀ = some s_824 :=
  iterStack_trans_eq 818 6 824 s₀ s_818 s_824 rfl orb_818 hop_818_824
private lemma orb_830 : iterGuardedStack stepStack 830 s₀ = some s_830 :=
  iterStack_trans_eq 824 6 830 s₀ s_824 s_830 rfl orb_824 hop_824_830
private lemma orb_836 : iterGuardedStack stepStack 836 s₀ = some s_836 :=
  iterStack_trans_eq 830 6 836 s₀ s_830 s_836 rfl orb_830 hop_830_836
private lemma orb_842 : iterGuardedStack stepStack 842 s₀ = some s_842 :=
  iterStack_trans_eq 836 6 842 s₀ s_836 s_842 rfl orb_836 hop_836_842
private lemma orb_848 : iterGuardedStack stepStack 848 s₀ = some s_848 :=
  iterStack_trans_eq 842 6 848 s₀ s_842 s_848 rfl orb_842 hop_842_848
private lemma orb_854 : iterGuardedStack stepStack 854 s₀ = some s_854 :=
  iterStack_trans_eq 848 6 854 s₀ s_848 s_854 rfl orb_848 hop_848_854
private lemma orb_860 : iterGuardedStack stepStack 860 s₀ = some s_860 :=
  iterStack_trans_eq 854 6 860 s₀ s_854 s_860 rfl orb_854 hop_854_860
private lemma orb_866 : iterGuardedStack stepStack 866 s₀ = some s_866 :=
  iterStack_trans_eq 860 6 866 s₀ s_860 s_866 rfl orb_860 hop_860_866
private lemma orb_872 : iterGuardedStack stepStack 872 s₀ = some s_872 :=
  iterStack_trans_eq 866 6 872 s₀ s_866 s_872 rfl orb_866 hop_866_872
private lemma orb_878 : iterGuardedStack stepStack 878 s₀ = some s_878 :=
  iterStack_trans_eq 872 6 878 s₀ s_872 s_878 rfl orb_872 hop_872_878
private lemma orb_884 : iterGuardedStack stepStack 884 s₀ = some s_884 :=
  iterStack_trans_eq 878 6 884 s₀ s_878 s_884 rfl orb_878 hop_878_884
private lemma orb_890 : iterGuardedStack stepStack 890 s₀ = some s_890 :=
  iterStack_trans_eq 884 6 890 s₀ s_884 s_890 rfl orb_884 hop_884_890
private lemma orb_896 : iterGuardedStack stepStack 896 s₀ = some s_896 :=
  iterStack_trans_eq 890 6 896 s₀ s_890 s_896 rfl orb_890 hop_890_896
private lemma orb_902 : iterGuardedStack stepStack 902 s₀ = some s_902 :=
  iterStack_trans_eq 896 6 902 s₀ s_896 s_902 rfl orb_896 hop_896_902
private lemma orb_908 : iterGuardedStack stepStack 908 s₀ = some s_908 :=
  iterStack_trans_eq 902 6 908 s₀ s_902 s_908 rfl orb_902 hop_902_908
private lemma orb_914 : iterGuardedStack stepStack 914 s₀ = some s_914 :=
  iterStack_trans_eq 908 6 914 s₀ s_908 s_914 rfl orb_908 hop_908_914
private lemma orb_920 : iterGuardedStack stepStack 920 s₀ = some s_920 :=
  iterStack_trans_eq 914 6 920 s₀ s_914 s_920 rfl orb_914 hop_914_920
private lemma orb_926 : iterGuardedStack stepStack 926 s₀ = some s_926 :=
  iterStack_trans_eq 920 6 926 s₀ s_920 s_926 rfl orb_920 hop_920_926
private lemma orb_932 : iterGuardedStack stepStack 932 s₀ = some s_932 :=
  iterStack_trans_eq 926 6 932 s₀ s_926 s_932 rfl orb_926 hop_926_932
private lemma orb_938 : iterGuardedStack stepStack 938 s₀ = some s_938 :=
  iterStack_trans_eq 932 6 938 s₀ s_932 s_938 rfl orb_932 hop_932_938
private lemma orb_944 : iterGuardedStack stepStack 944 s₀ = some s_944 :=
  iterStack_trans_eq 938 6 944 s₀ s_938 s_944 rfl orb_938 hop_938_944
private lemma orb_950 : iterGuardedStack stepStack 950 s₀ = some s_950 :=
  iterStack_trans_eq 944 6 950 s₀ s_944 s_950 rfl orb_944 hop_944_950
private lemma orb_956 : iterGuardedStack stepStack 956 s₀ = some s_956 :=
  iterStack_trans_eq 950 6 956 s₀ s_950 s_956 rfl orb_950 hop_950_956
private lemma orb_962 : iterGuardedStack stepStack 962 s₀ = some s_962 :=
  iterStack_trans_eq 956 6 962 s₀ s_956 s_962 rfl orb_956 hop_956_962
private lemma orb_968 : iterGuardedStack stepStack 968 s₀ = some s_968 :=
  iterStack_trans_eq 962 6 968 s₀ s_962 s_968 rfl orb_962 hop_962_968
private lemma orb_974 : iterGuardedStack stepStack 974 s₀ = some s_974 :=
  iterStack_trans_eq 968 6 974 s₀ s_968 s_974 rfl orb_968 hop_968_974

private lemma orbit_growth_witness :
    ∃ (n_grow1 n_grow2 : ℕ) (s_g1 s_g2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_grow1 ∧ n_grow1 < n_grow2 ∧ n_grow2 ≤ 16384 ∧
      iterGuardedStack stepStack n_grow1 s₀ = some s_g1 ∧
      iterGuardedStack stepStack n_grow2 s₀ = some s_g2 ∧
      12 ≤ guardedTotalBitLen specL specR s_g1 ∧
      guardedTotalBitLen specL specR s_g1 + 12 ≤ guardedTotalBitLen specL specR s_g2 ∧
      2 ≤ s_g1.L.length + s_g1.R.length :=
  ⟨8, 26, s_8, s_26, by decide, by decide, by decide, orb_8, orb_26,
    by decide, by decide, by decide⟩

private lemma orbit_nd_growth_witness :
    ∃ (n_nd1 n_nd2 : ℕ) (s_nd1 s_nd2 : GuardedStackState StackMode TokL TokR),
      8 ≤ n_nd1 ∧ n_nd1 < n_nd2 ∧ n_nd2 ≤ 16384 ∧
      iterGuardedStack stepStack n_nd1 s₀ = some s_nd1 ∧
      iterGuardedStack stepStack n_nd2 s₀ = some s_nd2 ∧
      (2 ≤ s_nd1.R.length ∧
       12 ≤ guardedStackBitLen specR s_nd1.R ∧
       guardedStackBitLen specR s_nd1.R + 12 ≤ guardedStackBitLen specR s_nd2.R) :=
  ⟨15, 44, s_15, s_44, by decide, by decide, by decide, orb_15, orb_44,
    by decide, by decide, by decide⟩

private lemma orbit_word_sweep_L_witness :
    ∃ (k_orbL : ℕ) (s_orbL s_orbL' : GuardedStackState StackMode TokL TokR),
      k_orbL ≤ 16384 ∧
      iterGuardedStack stepStack k_orbL s₀ = some s_orbL ∧
      stepStack s_orbL = some s_orbL' ∧
      ∃ d rest, s_orbL.L = (.LW, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbL.L s_orbL'.L :=
  ⟨974, s_974, s_975, by decide, orb_974, rfl,
    3, [(.L1, 0)], rfl, by decide, ⟨(.LW, 3), rfl⟩⟩

private lemma orbit_word_sweep_R_witness :
    ∃ (k_orbR : ℕ) (s_orbR s_orbR' : GuardedStackState StackMode TokL TokR),
      k_orbR ≤ 16384 ∧
      iterGuardedStack stepStack k_orbR s₀ = some s_orbR ∧
      stepStack s_orbR = some s_orbR' ∧
      ∃ d rest, s_orbR.R = (.R10, d) :: rest ∧ 3 ≤ d ∧ PopsTop s_orbR.R s_orbR'.R :=
  ⟨8, s_8, s_9, by decide, orb_8, rfl,
    3, [(.R1, 0), (.R10, 0)], rfl, by decide, ⟨(.R10, 3), rfl⟩⟩

private lemma orbit_modes_visited :
    ∀ m : StackMode, ∃ (n_m : ℕ) (s_m : GuardedStackState StackMode TokL TokR),
      n_m ≤ 2048 ∧ iterGuardedStack stepStack n_m s₀ = some s_m ∧ s_m.mode = m := by
  intro m
  cases m with
  | mAR => exact ⟨2, s_2, by decide, orb_2, rfl⟩
  | mCL => exact ⟨0, s₀, by decide, rfl, rfl⟩
  | mCL3 => exact ⟨43, s_43, by decide, orb_43, rfl⟩
  | mER => exact ⟨3, s_3, by decide, orb_3, rfl⟩
  | mFL => exact ⟨4, s_4, by decide, orb_4, rfl⟩

-- END EXPLORATORY DEFINITIONS AND LEMMAS

-- BEGIN GOAL STATEMENT (DO NOT MODIFY SIGNATURE)

private theorem has_one_sided_word_stack_reduction_tm : HasOneSidedWordStackReduction target_tm := by
  refine ⟨StackMode, TokL, TokR, 0, specL, specR, guardSpec, evalStackCfg, stepStack,
    IsInOneSidedWordStackSystem, modeIsRight, modePfxL, modePfxR, .LW, .R10,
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


/-- The `(6, 2)` Turing machine in `ConjectureMachines.Machine` form. -/
def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---"

/-- The `(6, 2)` Turing machine in `BusyBeaver.Machine` form. -/
abbrev target : Machine (Fin 2) (Fin 6) :=
  machine.toBB

private theorem target_eq_target_tm : target = target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` admits a verified `HasOneSidedWordStackReduction`. -/
theorem has_one_sided_word_stack_reduction : HasOneSidedWordStackReduction target :=
  target_eq_target_tm ▸ has_one_sided_word_stack_reduction_tm

end BusyBeaver.M_1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LBHHH
